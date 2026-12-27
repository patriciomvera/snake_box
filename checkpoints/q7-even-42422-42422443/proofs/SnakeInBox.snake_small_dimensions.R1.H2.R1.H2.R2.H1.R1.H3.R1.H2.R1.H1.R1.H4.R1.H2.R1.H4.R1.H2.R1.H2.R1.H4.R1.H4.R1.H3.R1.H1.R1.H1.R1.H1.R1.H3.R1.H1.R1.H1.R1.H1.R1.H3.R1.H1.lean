import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949681804935196) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 8707493781512778776584) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 8781496943784004911136) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114405)) (node (node (lf 900812293645844612) (lf 117658213859356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8855301943827497320616) (lf 1146892) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 122059079008326) (lf 1810525) (lf 1810525)) (lf 17114833089)) (node (node (lf 33537051025421) (lf 138554572243056) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 87971265249306) (lf 68723839311925) (lf 68723839311925)) (lf 8634112179769926238370) (lf 3309873)) (node (node (lf 123708011454621) (lf 1117002670025932840) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 122059079008326) (lf 1630403) (lf 1630403)) (lf 139104396091627) (lf 3211631))) (node (node (node (lf 1204359) (lf 1080971124496269356) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 6936669400828223897608) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820741) (lf 129753378816036) (lf 6241820741) (lf 6241820741)) (lf 17114833147)) (node (node (lf 148437157003270) (lf 105564391079976) (lf 148437157003270) (lf 148437157003270)) (node (lf 1564857) (lf 7674539165976971395084) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 8707746005082144538672) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1144052860462039232)) (node (node (lf 121508719763613) (lf 900812294920142876) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971885) (lf 108862389141536) (lf 139100905971885) (lf 139100905971885)) (lf 1099008066820260004) (lf 3408193)) (node (node (lf 55528894308389) (lf 1080973873409556526) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 6493992588950267789338) (lf 1630279) (lf 1630279)) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1008923977362178134) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 8707601867903835865096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 8191237164420267802660) (lf 122609976533143) (lf 122609976533143)) (lf 16980599021)) (node (node (lf 14429642899) (lf 116559910174766) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 8191093036038052151308) (lf 12416622761) (lf 12416622761)) (node (lf 1008928926708973726) (lf 7674737355146901635140) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244301)) (node (node (lf 6375858207) (lf 900822190524940316) (lf 6375858207) (lf 6375858207)) (node (lf 17114341567) (lf 1441840) (lf 17114341567) (lf 17114341567)) (lf 6913040425) (lf 3195211)) (node (node (lf 125905692565637) (lf 1080973874617516096) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699792580) (lf 8191147086930162090010) (lf 114362699792580) (lf 114362699792580)) (lf 62129856716849) (lf 13087752250))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 7305757404690416893960) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272664) (lf 108863462883376) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9335178535360133824700)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 8707655913298387664908) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101321437) (lf 8781650087062056714310) (lf 15101321437) (lf 15101321437)) (lf 3490079)) (node (node (lf 35736342749209) (lf 8264898036627138740254) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575601) (lf 130853695766576) (lf 12953575601) (lf 12953575601)) (lf 16846282987) (lf 3277149)) (node (node (lf 8486285992611741450374) (lf 1117024662405972080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128657491771530) (lf 8707601881097975398432) (lf 128657491771530) (lf 128657491771530)) (lf 1007733) (lf 16913031292)))) (node (node (node (node (lf 155655) (lf 878296496611885096) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 1114120) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15034097864) (lf 8707745996286051516448) (lf 15034097864) (lf 15034097864)) (lf 16980549845)) (node (node (lf 1155211) (lf 136349911810076) (lf 1155211) (lf 1155211)) (node (lf 1080969475564863656) (lf 108861046964236) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492374438441861204) (lf 122060555403356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114734817)) (node (node (lf 51129505521677) (lf 8264843990133075312664) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661785629) (lf 103364428267546) (lf 33538661785629) (lf 33538661785629)) (lf 7315693605) (lf 3424565)) (node (node (lf 8265006124671624773784) (lf 9150611973642008690728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459221260487139394) (lf 129756331606096) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 1335435) (lf 1026927929504596020) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 8191047997842755108872) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 7305703376888051138596) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114816747)) (node (node (lf 1216014783430770694) (lf 131952670539816) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1564823) (lf 87970325725196) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 8707755012281399296048) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 990895282853224602) (lf 9150341751067296202780) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697948) (lf 129753110380576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1099008066820014244) (lf 3195205)) (node (node (lf 88255274414894044227608580) (lf 9297996781644673400884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 8117306067439661121562) (lf 127008023060679) (lf 127008023060679)) (lf 131407411994799) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 1035953271707844708) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 108860778528776) (lf 3288719399) (lf 3288719399)) (node (lf 122060220711062) (lf 8117459195324550135844) (lf 122060220711062) (lf 122060220711062)) (lf 139105067180221)) (node (node (lf 7895918115861830975622) (lf 131953073193006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 103363488743436) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 8191345268403510935620) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 122606352326811) (lf 8265006121918684200988) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819226783) (lf 1704016) (lf 12819226783) (lf 12819226783)) (lf 8121098341) (lf 3342667)) (node (node (lf 8412490009117514285188) (lf 1080980472224153684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362699792520) (lf 8117450182627737239578) (lf 114362699792520) (lf 114362699792520)) (lf 7583965233) (lf 1638595))) (node (node (node (lf 9740061028098481635332) (lf 123155503644696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 8707745983091911983112) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 129754184122416) (lf 6241869851) (lf 6241869851)) (lf 1720444884831944766)) (node (node (lf 120407060603027) (lf 15436677222) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026805) (lf 7674728317161321299980) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321377) (lf 8781650099156684619868) (lf 15101321377) (lf 15101321377)) (lf 3326241)) (node (node (lf 53328528777241) (lf 8412724190796216795166) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559217) (lf 120958896275516) (lf 12953559217) (lf 12953559217)) (lf 68727060930667) (lf 3277151)) (node (node (lf 26940786647049) (lf 8855464092651374805076) (lf 26940786647049) (lf 26940786647049)) (node (lf 663631) (lf 108862389141536) (lf 663631) (lf 663631)) (lf 2007251) (lf 963877532842246168)))) (node (node (node (node (lf 548899) (lf 1026927928699289640) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 108860778528776) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8707863089876363362336) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 147337511018500) (lf 116558836432926) (lf 147337511018500) (lf 147337511018500)) (node (lf 134702859460773) (lf 129751768203276) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 130856782774366) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980582625)) (node (node (lf 88521223397517) (lf 963880281621315608) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557187757) (lf 122056126218266) (lf 106115557187757) (lf 106115557187757)) (lf 130307497681093) (lf 3473719)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 129757271130206) (lf 125908377215173) (lf 125908377215173)) (lf 1135039063399415980) (lf 3187075))) (node (node (node (lf 1597603) (lf 1080971125838446656) (lf 1597603) (lf 1597603)) (node (lf 130304812916909) (lf 8191075019440519381000) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283844) (lf 8707655926492527198244) (lf 134155184283844) (lf 134155184283844)) (lf 16846119099)) (node (node (lf 115459056910483) (lf 98967589650476) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825639465) (lf 8117288045344570212364) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 8707863098672456384560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178761)) (node (node (lf 1302559) (lf 900814493943431196) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 103365099356196) (lf 4362592303) (lf 4362592303)) (lf 131407143526599) (lf 3342661)) (node (node (lf 125905692565667) (lf 1008916279774150708) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 108861986488346) (lf 963880284776317062) (lf 963880284776317062)) (lf 1144046262788341934) (lf 13087604776))) (node (node (node (lf 73735) (lf 1144040762276560998) (lf 73735) (lf 73735)) (node (lf 11142328850567662002214) (lf 129751499767816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 8191291207615796346916) (lf 8120967255) (lf 8120967255)) (lf 16980549821)) (node (node (lf 101715631349897) (lf 131953475846196) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 120955675049996) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 8781650085962545086532) (lf 6510338129) (lf 6510338129)) (lf 3293455)) (node (node (lf 999887088878043286) (lf 8265096193911231774748) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738221944865) (lf 1949806) (lf 35738221944865) (lf 35738221944865)) (lf 1621357445350457384) (lf 3293521)) (node (node (lf 3154452519) (lf 1035945575461994582) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 8191345245313766752282) (lf 876611) (lf 876611)) (lf 16175194321) (lf 15033983072))) (node (node (node (lf 1188972293469052934) (lf 86871887822876) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 62126769446953) (lf 8707800026287440527368) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846135515) (lf 130854501072956) (lf 16846135515) (lf 16846135515)) (lf 17114718399)) (node (node (lf 8043492070650799079562) (lf 125358553464916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 8191246158425383026700) (lf 33539064504365) (lf 33539064504365)) (lf 15101206689) (lf 3326245)) (node (node (lf 10625756967207516225560) (lf 7822257249148155150376) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953526433) (lf 108864805060676) (lf 12953526433) (lf 12953526433)) (lf 68727060930605) (lf 3309929)) (node (node (lf 3825606697) (lf 9150666050922397696102) (lf 3825606697) (lf 3825606697)) (node (lf 7449862223) (lf 130852622024736) (lf 7449862223) (lf 7449862223)) (lf 137455329886418) (lf 756690508633669660)))) (node (node (node (node (lf 1204357) (lf 878300894926897196) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 129751499767816) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 108862657576996) (lf 14430134419) (lf 14430134419)) (lf 2056315)) (node (node (lf 85771370446980) (lf 136350046027806) (lf 85771370446980) (lf 85771370446980)) (node (lf 134152768102564) (lf 6493947545257412608012) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103322218709) (lf 7305793455477668479024) (lf 139103322218709) (lf 139103322218709)) (lf 16712081633)) (node (node (lf 121506572230797) (lf 7084261378811794538524) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 1310752) (lf 106115557138589) (lf 106115557138589)) (lf 134706081079461) (lf 3359035)) (node (node (lf 1351717) (lf 9298023798844391161900) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 7231844337501482516506) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 2483101701) (lf 123158725222496) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 7305649318299359805448) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839052823) (lf 8781496945983028166692) (lf 5839052823) (lf 5839052823)) (lf 68727329366109)) (node (node (lf 10671562903) (lf 131952938975276) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 6493992581253686394892) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 8117450201319434911804) (lf 123710025195735) (lf 123710025195735)) (lf 3293449)) (node (node (lf 4228128799) (lf 7084360458003596869660) (lf 4228128799) (lf 4228128799)) (node (lf 4228243487) (lf 120957285662756) (lf 4228243487) (lf 4228243487)) (lf 127008761233574) (lf 3260743)) (node (node (lf 125905692598437) (lf 9150539925943575281722) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 7231916395095520575514) (lf 114912455614661) (lf 114912455614661)) (lf 62129856946257) (lf 13087653934))) (node (node (node (lf 581639) (lf 86871619387416) (lf 581639) (lf 581639)) (node (lf 130853696299174) (lf 8117360100739585015816) (lf 130853696299174) (lf 130853696299174)) (node (lf 6510256153) (lf 8707863092075386617892) (lf 6510256153) (lf 6510256153)) (lf 139104664527069)) (node (node (lf 828750302635278472) (lf 131953878499386) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 7231916387398939181068) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321697) (lf 8191345269503022563398) (lf 6510321697) (lf 6510321697)) (lf 3195163)) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 114361021104176) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16040960235) (lf 3277145)) (node (node (lf 11745419427) (lf 1080989268317175908) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 6936714450018637217824) (lf 1925315) (lf 1925315)) (lf 16175177905) (lf 16107724912))) (node (node (node (lf 110512261111941) (lf 102265050841116) (lf 110512261111941) (lf 110512261111941)) (node (lf 11216124835161333661736) (lf 8781713103371979554824) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967070875) (lf 122058944790596) (lf 14967070875) (lf 14967070875)) (lf 140203773386943)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 8191345237617185357836) (lf 68723570860077) (lf 68723570860077)) (lf 15369789603) (lf 3457327)) (node (node (lf 106113677910169) (lf 1008916278968844328) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 129755526299716) (lf 581699) (lf 581699)) (lf 13429788193594314407980) (lf 3260781)) (node (node (lf 92919941079177) (lf 6936606350433440595976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 8191147090228696973344) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566549) (lf 864776899690758172))))) (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 84671522357256) (lf 101716705222793) (lf 101716705222793)) (node (lf 184725470445649) (lf 7674728328156437577760) (lf 184725470445649) (lf 184725470445649)) (lf 16712114389)) (node (node (lf 7379454317793297612932) (lf 123155772080156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080961229026328744) (lf 96766418878476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057755) (lf 129755660517446) (lf 68725987057755) (lf 68725987057755)) (lf 17114800369)) (node (node (lf 51129237069837) (lf 138555109113976) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 90170288537626) (lf 35738221912093) (lf 35738221912093)) (lf 1876069) (lf 3326257)) (node (node (lf 123708011454617) (lf 1135017068535447592) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 129755660517446) (lf 1728707) (lf 1728707)) (lf 132507057873069) (lf 3285391))) (node (node (node (lf 1335431) (lf 1116999921515298860) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7231817306008113594376) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 130852890460196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599019)) (node (node (lf 148439304486918) (lf 13423149096) (lf 148439304486918) (lf 148439304486918)) (node (lf 1515687) (lf 8117261023746805940236) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 8781532981377116962864) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1144052859925168320)) (node (node (lf 121508719730829) (lf 8412471988117571960860) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971869) (lf 114359947362336) (lf 139100905971869) (lf 139100905971869)) (lf 1062975421309026468) (lf 3440961)) (node (node (lf 55528894341157) (lf 8265096203806836424750) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511682) (lf 6936714446720102334490) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1117010368419266646) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877965025420) (lf 96766150443016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122060220809414) (lf 8707745998485074772004) (lf 122060220809414) (lf 122060220809414)) (lf 16980599005)) (node (node (lf 10671546503) (lf 123156980039726) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 8707601870102859120652) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479582) (lf 8117459212916736180292) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260685)) (node (node (lf 86441664369572614550798358) (lf 8264979100320919928860) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 1540156) (lf 12819325103) (lf 12819325103)) (lf 8121098343) (lf 3244363)) (node (node (lf 125906229436549) (lf 9298167925027583557696) (lf 125906229436549) (lf 125906229436549)) (node (lf 936859236700815496) (lf 7231970438291049119770) (lf 936859236700815496) (lf 936859236700815496)) (lf 7584194641) (lf 12886040640))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 8117414143935113560072) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956256280) (lf 114361021104176) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2089087)) (node (node (lf 10404368998033204142098) (lf 14228717652) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451571470490) (lf 7231970430594467725324) (lf 137451571470490) (lf 137451571470490)) (node (lf 123710025212065) (lf 8781713137456840015942) (lf 123710025212065) (lf 123710025212065)) (lf 3178785)) (node (node (lf 53328528793625) (lf 8265006123018195828766) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575585) (lf 107764756545596) (lf 12953575585) (lf 12953575585)) (lf 1126030764565946594) (lf 3293533)) (node (node (lf 1384489) (lf 8412679184486756958292) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 96767761055776) (lf 5436465223) (lf 5436465223)) (lf 1666398940121808978) (lf 17047249022)))) (node (node (node (node (lf 286727) (lf 878300894658461736) (lf 286727) (lf 286727)) (node (lf 828755251310133384) (lf 96766150443016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16107839688) (lf 8707755003485306273824) (lf 16107839688) (lf 16107839688)) (lf 16980549813)) (node (node (lf 1269899) (lf 138548935098396) (lf 1269899) (lf 1269899)) (node (lf 11363716799950966136868) (lf 114358605185036) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839366271999406669852) (lf 129757136912476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114734785)) (node (node (lf 51131384602653) (lf 8264852997332330070040) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 108861986488346) (lf 68723570810925) (lf 68723570810925)) (lf 7852564517) (lf 3506485)) (node (node (lf 1008911880453079196) (lf 8855473075661373751336) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1459212463387459588) (lf 122060555403356) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104127590573) (lf 3539315))) (node (node (node (lf 1597579) (lf 1080971125033140276) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 8707556831907562078216) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963908) (lf 7674638258362913259556) (lf 120960574963908) (lf 120960574963908)) (lf 17114816731)) (node (node (lf 1234031379621265427) (lf 136350717116456) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1368215) (lf 6936696424625011425292) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 8191345257408394657840) (lf 53332690001951) (lf 53332690001951)) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 6641602571436743295004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401632412) (lf 130852622024736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1892455) (lf 3227973)) (node (node (lf 95119098552483) (lf 8265006135112823734324) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007083520135) (lf 8191093043734633545754) (lf 127007083520135) (lf 127007083520135)) (lf 1144046262788374758) (lf 10604339230))) (node (node (node (lf 13221601413) (lf 1080989267981631588) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 114358336749576) (lf 7449485359) (lf 7449485359)) (node (lf 6510272597) (lf 8707755005684329529380) (lf 6510272597) (lf 6510272597)) (lf 139105067049149)) (node (node (lf 1253401) (lf 136351119769646) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 107761535320076) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 8707854102468317904964) (lf 6510338141) (lf 6510338141)) (lf 3211535)) (node (node (lf 122606352326807) (lf 9298023790048298139676) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 1802332) (lf 17114325167) (lf 17114325167)) (lf 7584129065) (lf 3178833)) (node (node (lf 8412526037914533249156) (lf 1117009269243183188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114362699776136) (lf 8191237158922709663770) (lf 114362699776136) (lf 114362699776136)) (lf 16175194349) (lf 14228676692))) (node (node (node (lf 1188963496369373188) (lf 125354526933016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416605737) (lf 8117459179931387346952) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 107764756545596) (lf 6376087579) (lf 6376087579)) (lf 17114816751)) (node (node (lf 120409073885339) (lf 16107765872) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026797) (lf 8117450174931155845132) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305041) (lf 8781713149551467921500) (lf 15101305041) (lf 15101305041)) (lf 3195173)) (node (node (lf 53330676293657) (lf 7822203205952626606120) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559201) (lf 122058407919676) (lf 12953559201) (lf 12953559201)) (lf 68726792478821) (lf 3318163)) (node (node (lf 3288670245) (lf 8855473108646722584676) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 114359947362336) (lf 6375989319) (lf 6375989319)) (lf 2056419) (lf 1008913529116033048)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035935127954047016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538393350181) (lf 114358336749576) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 96768029491236) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 147337511141389) (lf 123155906297886) (lf 147337511141389) (lf 147337511141389)) (node (lf 103366442524836) (lf 130851279847436) (lf 103366442524836) (lf 103366442524836)) (node (lf 123709890978005) (lf 130857722298476) (lf 123709890978005) (lf 123709890978005)) (lf 16980582593)) (node (node (lf 103914654638235) (lf 1008916277895102488) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 129752707727386) (lf 103916399665309) (lf 103916399665309)) (lf 130307497681061) (lf 3522871)) (node (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 130856782774366) (lf 125907571875973) (lf 125907571875973)) (lf 1135037413930598572) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1144019866924638272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 90169080578056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 7231970443788607258660) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 2080579607) (lf 102266124582956) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 8191075021639542636556) (lf 8120639541) (lf 8120639541)) (node (lf 105784551419033653416149022) (lf 8781650074967428808752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211529)) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 107763145932836) (lf 4362592287) (lf 4362592287)) (lf 131407143297191) (lf 3162439)) (node (node (lf 125906229436579) (lf 9298167918430513791028) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 114359544709146) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1144045712696983726) (lf 11543863340))) (node (node (node (lf 4764803079) (lf 1135039060579942512) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 130851011411976) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272537) (lf 8191345250811324891172) (lf 6510272537) (lf 6510272537)) (lf 16980484317)) (node (node (lf 87971199107208) (lf 138550545711156) (lf 87971199107208) (lf 87971199107208)) (node (lf 1414197357364871227) (lf 122055186694156) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6510338081) (lf 8781713136357328388164) (lf 6510338081) (lf 6510338081)) (lf 3326223)) (node (node (lf 999903581619609754) (lf 9150593952646429409308) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 11806208975238779568176) (lf 103365904662576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1621361844068057128) (lf 3342673)) (node (node (lf 6912598055) (lf 1117010368754810966) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 8707863086577828479002) (lf 876635) (lf 876635)) (lf 16175194289) (lf 15302418532))) (node (node (node (lf 1188972293469052932) (lf 92369446043676) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11216124826914795126824) (lf 8191345235418162102280) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853147) (lf 108864805060676) (lf 14832853147) (lf 14832853147)) (lf 17114587327)) (node (node (lf 8043618172539944263818) (lf 131955623329876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 8781541968785162420236) (lf 33539064504349) (lf 33539064504349)) (lf 1013431976714698912) (lf 3375405)) (node (node (lf 10625756967207516209176) (lf 900825489865179176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953460897) (lf 114362363281476) (lf 12953460897) (lf 12953460897)) (lf 68726792429613) (lf 3178861)) (node (node (lf 3288670217) (lf 76974940848136) (lf 3288670217) (lf 3288670217)) (node (lf 778319) (lf 7231916398394055458848) (lf 778319) (lf 778319)) (lf 2007157) (lf 774704907143184412)))) (node (node (node (node (lf 1335429) (lf 878304193461829676) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 130851011411976) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 114360215797796) (lf 14698569875) (lf 14698569875)) (lf 8523849851)) (node (node (lf 94567463469188) (lf 95668786282536) (lf 94567463469188) (lf 94567463469188)) (node (lf 134153036538020) (lf 6936669403027247153164) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709890928797) (lf 7674728336952530599984) (lf 123709890928797) (lf 123709890928797)) (lf 16711950529)) (node (node (lf 121508719730843) (lf 7822131141761518780444) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 96767761055776) (lf 139101174472885) (lf 139101174472885)) (lf 130307497435301) (lf 3522875)) (node (node (lf 29140078338083) (lf 954873083708735532) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 7674566195271317061658) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 4630585349) (lf 963886881576763476) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 7674584199774221926408) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631495) (lf 7305793448880598712356) (lf 122609976631495) (lf 122609976631495)) (lf 68726792364093)) (node (node (lf 10268893319) (lf 138550008840236) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 7231862344203410636812) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 8781532987974186729532) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 6375612447) (lf 8264952078723155656732) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 122056797306916) (lf 12953575611) (lf 12953575611)) (lf 130857387475110) (lf 3293511)) (node (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 7305703371390492999706) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946225) (lf 12080734260))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (node (lf 130854635831471) (lf 8191147077034557440008) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120868889) (lf 8781713118765142343716) (lf 8120868889) (lf 8120868889)) (lf 139104664527037)) (node (node (lf 101165808427144) (lf 136351925076026) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001528610971) (lf 7305703363693911605260) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555735073) (lf 8707854103567829532742) (lf 53332555735073) (lf 53332555735073)) (lf 3277083)) (node (node (lf 18144022470681) (lf 9150620974244193681436) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208974138999439392) (lf 120958090969136) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15906726115) (lf 3178845)) (node (node (lf 15503515811) (lf 1117018065336205412) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 7231862355198526914592) (lf 1925339) (lf 1925339)) (lf 132507057660081) (lf 16644137080))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 84671790792716) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 129755526299716) (lf 14698569883) (lf 14698569883)) (lf 1148555359906676926)) (node (node (lf 18143888236557) (lf 131956697071716) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 8707854071681992327180) (lf 68723570860061) (lf 68723570860061)) (lf 15772475619) (lf 3506479)) (node (node (lf 123708011454623) (lf 1026930677478359080) (lf 123708011454623) (lf 123708011454623)) (node (lf 680003) (lf 130855037943876) (lf 680003) (lf 680003)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 97318121824393) (lf 7231754255613330292744) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 7231970441589584003104) (lf 184724396580942) (lf 184724396580942)) (lf 8389566517) (lf 109961632899100))))) (node (node (node (node (node (lf 286725) (lf 1134992877333479452) (lf 286725) (lf 286725)) (node (lf 6789194545579406164104) (lf 87970057289736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132506252353737) (lf 8117450185926272122912) (lf 132506252353737) (lf 132506252353737)) (lf 16712114357)) (node (node (lf 900812294652502150) (lf 125354795368476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080969475564880044) (lf 103363488743436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725987057693) (lf 120960238452816) (lf 68725987057693) (lf 68725987057693)) (lf 17114800353)) (node (node (lf 51131384569883) (lf 5829873772398985314328) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 1261594) (lf 68723839311917) (lf 68723839311917)) (lf 7852630117) (lf 3375413)) (node (node (lf 864779649745649816) (lf 8486529186987256873000) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 130855172161606) (lf 1859779) (lf 1859779)) (lf 139104127639781) (lf 3309935))) (node (node (node (lf 1597575) (lf 1135014320024813612) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 7305604282303086018568) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785989) (lf 6936768495413189017636) (lf 121510330785989) (lf 121510330785989)) (lf 16980599003)) (node (node (lf 148439304617990) (lf 125355600674856) (lf 148439304617990) (lf 148439304617990)) (node (lf 1515671) (lf 8191048000041778364428) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 8117459201921619902512) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1144050660901912768)) (node (node (lf 846764701413228684) (lf 8486258964412544385052) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100905906333) (lf 120957017227296) (lf 139100905906333) (lf 139100905906333)) (lf 1099004218327990436) (lf 3547567)) (node (node (lf 88255274414894044227608610) (lf 7084387492795500675124) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027664488512300269574) (lf 7231862351899992031258) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203907735783) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 1026943873429831776) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 103363220307976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122060220809366) (lf 8781532974780047196196) (lf 122060220809366) (lf 122060220809366)) (lf 16980598973)) (node (node (lf 14429708439) (lf 125356003328046) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 8781388846397831544844) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621446814) (lf 8707755023276515573828) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293453)) (node (node (lf 88521357615255) (lf 9297996768450533867548) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 1605700) (lf 12819325087) (lf 12819325087)) (lf 7584145449) (lf 3260747)) (node (node (lf 6641602578041397330052) (lf 1008922878186094676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 936859236700815496) (lf 8117414153830718210074) (lf 936859236700815496) (lf 936859236700815496)) (lf 7584194609) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 13423018008) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 8117450172732132589576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 120958090969136) (lf 1794139) (lf 1794139)) (lf 69827243663455)) (node (node (lf 10404369013426366930962) (lf 14362935382) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 137451705688218) (lf 8117414146134136815628) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101321425) (lf 8781650092559614853200) (lf 15101321425) (lf 15101321425)) (lf 3211553)) (node (node (lf 53330676293663) (lf 954873082769211422) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 108864268189756) (lf 106115557171377) (lf 106115557171377)) (lf 1941613) (lf 3342685)) (node (node (lf 22542605918217) (lf 8412724220483030745172) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 103364830920736) (lf 6376005711) (lf 6376005711)) (lf 2056437) (lf 109961364463640)))) (node (node (node (node (lf 548871) (lf 109962437615656) (lf 548871) (lf 548871)) (node (lf 828759099802173576) (lf 103363220307976) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16107962577) (lf 8117504229121800667168) (lf 16107962577) (lf 16107962577)) (lf 16443547861)) (node (node (lf 1155085) (lf 92369580261406) (lf 1155085) (lf 1155085)) (node (lf 1387172460931514421) (lf 120955675049996) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12839492374438441861148) (lf 130856648556636) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114603713)) (node (node (lf 51131384569869) (lf 8855148807692109463576) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 114359544709146) (lf 68723570810909) (lf 68723570810909)) (lf 6778560549) (lf 3359031)) (node (node (lf 1008911880453079192) (lf 9150620980841263448104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221259480481796) (lf 129757136912476) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1135039063399416036) (lf 3252619))) (node (node (node (lf 1335443) (lf 1116999922052169780) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 6936696422425988169736) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 8117360116132747804708) (lf 134155184283858) (lf 134155184283858)) (lf 17114816699)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (node (lf 104465954029718) (lf 7231844329804901122060) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701855) (lf 8707854091473201627184) (lf 69825498701855) (lf 69825498701855)) (lf 3318163)) (node (node (lf 990895282651873420) (lf 6862963500321660567580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 1343524) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7449927751) (lf 3260741)) (node (node (lf 125905424130211) (lf 9298023803242437673012) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 8707601877799440515098) (lf 127008023044231) (lf 127008023044231)) (lf 1080995317913796782) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 1135032463510175844) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 120955406614536) (lf 7449468967) (lf 7449468967)) (node (lf 8120885333) (lf 8781541981979301953572) (lf 8120885333) (lf 8120885333)) (lf 16980549869)) (node (node (lf 2214797321) (lf 102266661453876) (lf 2214797321) (lf 2214797321)) (node (lf 12416524441) (lf 108861046964236) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 8781641078763290329156) (lf 53332690051153) (lf 53332690051153)) (lf 3244303)) (node (node (lf 122608365609119) (lf 1080973872201596956) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1818718) (lf 17114325151) (lf 17114325151)) (lf 8120999977) (lf 3211601)) (node (node (lf 8412526040113556504708) (lf 1144030867007455316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 8707745992987516633114) (lf 745551) (lf 745551)) (lf 132507192107217) (lf 14362894422))) (node (node (node (lf 1188972292462395396) (lf 131951596797976) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695672361) (lf 8191246156226359771144) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967087323) (lf 120958896275516) (lf 14967087323) (lf 14967087323)) (lf 17114816735)) (node (node (lf 102815008776339) (lf 16644636792) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026781) (lf 8191237151226128269324) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890896033) (lf 8781713150650979549278) (lf 123709890896033) (lf 123709890896033)) (lf 3227941)) (node (node (lf 10625756950164884652056) (lf 900818892795314216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288670369) (lf 129754989428796) (lf 106115288670369) (lf 106115288670369)) (lf 68727060930661) (lf 3342687)) (node (node (lf 3825541157) (lf 9150621013826612281444) (lf 3825541157) (lf 3825541157)) (node (lf 7449731143) (lf 120957017227296) (lf 7449731143) (lf 7449731143)) (lf 2056403) (lf 1116999920173121560)))) (node (node (node (node (lf 1106053) (lf 1080971124227833896) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 120955406614536) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 103365099356196) (lf 14295916691) (lf 14295916691)) (lf 991289)) (node (node (lf 1206988891270258692) (lf 125354929586206) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1098981675520925860) (lf 5903651734897633214476) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709890977949) (lf 7231970450385677025328) (lf 123709890977949) (lf 123709890977949)) (lf 16980517089)) (node (node (lf 121506840682651) (lf 1117002668952191000) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399599773) (lf 130852219371546) (lf 103916399599773) (lf 103916399599773)) (lf 125909316706469) (lf 3309881)) (node (node (lf 15235080355) (lf 9297969755648862617644) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 130857722298476) (lf 125908377182341) (lf 125908377182341)) (lf 1135039063399366828) (lf 3375485))) (node (node (node (lf 1089541) (lf 116561655914580) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 6493992579054663139336) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151175) (lf 8117414159328276348964) (lf 5839151175) (lf 5839151175)) (lf 2072701)) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 8781370831999322030092) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 8781713125362212110384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227913)) (node (node (lf 52229017165851) (lf 9297933718055750565916) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 108862657576996) (lf 8523358271) (lf 8523358271)) (lf 130857387704518) (lf 3211591)) (node (node (lf 99517413531813) (lf 8265006138411358617658) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 122056126218266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974385) (lf 13087637548))) (node (node (node (lf 188423) (lf 1144046259834699888) (lf 188423) (lf 188423)) (node (lf 131404458762415) (lf 7231916385199915925512) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 8707854084876131860516) (lf 8120885273) (lf 8120885273)) (lf 16980484285)) (node (node (lf 101165808427158) (lf 105565599039546) (lf 101165808427158) (lf 101165808427158)) (node (lf 11585104751533025091610) (lf 129751768203276) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332689952801) (lf 8191291226307494019142) (lf 53332689952801) (lf 53332689952801)) (lf 3424531)) (node (node (lf 999903581619609750) (lf 8486529180390187106332) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11806208975238779568160) (lf 107763951239216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1925227) (lf 3424597)) (node (node (lf 11745435815) (lf 1080987069293920352) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 90170691190816) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507191877809) (lf 15436636262))) (node (node (node (lf 92919001325703) (lf 94568469331996) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124835161333678124) (lf 8707854069482969071624) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070931) (lf 114362363281476) (lf 14967070931) (lf 14967070931)) (lf 140204578824415)) (node (node (lf 8043618171440365453450) (lf 138552693194836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 8117504218126684389388) (lf 68723570860085) (lf 68723570860085)) (lf 15504023779) (lf 3359023)) (node (node (lf 88521357631641) (lf 8412580081105698816040) (lf 88521357631641) (lf 88521357631641)) (node (lf 7121298999747529801888) (lf 120959433146436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13429788193594314408036) (lf 3195245)) (node (node (lf 3825541129) (lf 6051162634893771505672) (lf 3825541129) (lf 3825541129)) (node (lf 909391) (lf 7674638256163890004000) (lf 909391) (lf 909391)) (lf 8389599349) (lf 810733704162213916)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 84671522357256) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 120957285662756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 94568470126730) (lf 98967321215016) (lf 94568470126730) (lf 94568470126730)) (node (lf 516153) (lf 7231817308207136849932) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 8117450194722365145136) (lf 139103053717661) (lf 139103053717661)) (lf 1144052860462170336)) (node (node (lf 103914654638221) (lf 8264852999531353325596) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557073053) (lf 103364830920736) (lf 106115557073053) (lf 106115557073053)) (lf 134705543946405) (lf 3350935)) (node (node (lf 29140078370853) (lf 1008916279237279788) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 8117288053041151606810) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438324271) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 8117306057544056471560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976631447) (lf 7674728330355460833316) (lf 122609976631447) (lf 122609976631447)) (lf 14020088513050675347516)) (node (node (lf 14429659287) (lf 105564793733166) (lf 14429659287) (lf 14429659287)) (node (lf 94300641436780481642561560) (lf 7305649320498383061004) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025162911) (lf 8117459208518689669180) (lf 123710025162911) (lf 123710025162911)) (lf 3178765)) (node (node (lf 6375596059) (lf 9297969746852769595420) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 129753378816036) (lf 12953575599) (lf 12953575599)) (lf 7584145509) (lf 3342663)) (node (node (lf 125905424130181) (lf 954873085050912832) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 7674638252865355120666) (lf 114912455614601) (lf 114912455614601)) (lf 7584211025) (lf 13087703092))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 8707655911099364409352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967193) (lf 103365904662576) (lf 8120967193) (lf 8120967193)) (lf 139104664395965)) (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 7674638245168773726220) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510223393) (lf 8781641079862801956934) (lf 6510223393) (lf 6510223393)) (lf 3490077)) (node (node (lf 35736342749213) (lf 9150666010240467468316) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421873) (lf 122057602613296) (lf 106115691421873) (lf 106115691421873)) (lf 16846266603) (lf 3195229)) (node (node (lf 15503581351) (lf 1080990367828803686) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 8117306070738196004896) (lf 1794187) (lf 1794187)) (lf 16174948529) (lf 16644595832))) (node (node (node (lf 756688309476966532) (lf 13423050780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132504104607913) (lf 87970325725196) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846119067) (lf 130855037943876) (lf 16846119067) (lf 16846119067)) (lf 17114833145)) (node (node (lf 33537319477275) (lf 136354743648356) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 8781641047976964751372) (lf 35738221977645) (lf 35738221977645)) (lf 15504007331) (lf 3178801)) (node (node (lf 106113677893785) (lf 1035937876733116456) (lf 106113677893785) (lf 106113677893785)) (node (lf 811075) (lf 114362497499206) (lf 811075) (lf 811075)) (lf 13429788193594314358828) (lf 3342701)) (node (node (lf 101716705222821) (lf 7305541231908302716936) (lf 101716705222821) (lf 101716705222821)) (node (lf 184725470322766) (lf 7305757417884556427296) (lf 184725470322766) (lf 184725470322766)) (lf 7852564533) (lf 954848892238331932))))) (node (node (node (node (node (lf 548869) (lf 109961767116830) (lf 548869) (lf 548869)) (node (lf 828759099802173604) (lf 90169080578056) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 131956429430984) (lf 8191237162221244547104) (lf 131956429430984) (lf 131956429430984)) (lf 16980549861)) (node (node (lf 900812294652502148) (lf 131951865233436) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1080969475564880040) (lf 107761535320076) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725718556701) (lf 122059750096976) (lf 68725718556701) (lf 68725718556701)) (lf 17114800321)) (node (node (lf 33537319477261) (lf 7084252369413516525592) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 96767358402586) (lf 68723839311901) (lf 68723839311901)) (lf 7315693637) (lf 3391797)) (node (node (lf 1008894837821505688) (lf 8855464068462118993960) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 120960238452816) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 1204363) (lf 954858784151855150) (lf 1204363) (lf 1204363)) (node (lf 11068532865974057410596) (lf 8117261021547782684680) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 134705007206597) (lf 7231916400593078714404) (lf 134705007206597) (lf 134705007206597)) (lf 16980598971)) (node (node (lf 148439304618014) (lf 126455112319016) (lf 148439304618014) (lf 148439304618014)) (node (lf 1564839) (lf 6051252709085342334988) (lf 1564839) (lf 1564839)) (node (lf 1135030266232471708) (lf 8191246178216592326704) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1135043461647171776)) (node (node (lf 990879889489084556) (lf 8855193845887406506012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697964) (lf 122056528871456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9003074083391570215076) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 8264979113515059462196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 7674584209669826576410) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203773485287) (lf 10470121500))) (node (node (node (lf 13221568645) (lf 1117015865977405536) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 107761266884616) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 7674737337554715590692) (lf 118211594469526) (lf 118211594469526)) (lf 139105067180253)) (node (node (lf 14429642887) (lf 126455514972206) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 96766418878476) (lf 12953526441) (lf 12953526441)) (node (lf 1144036915530088606) (lf 8191291225207982391364) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326221)) (node (node (lf 105014166282395) (lf 900825489059872796) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 1622086) (lf 17114325179) (lf 17114325179)) (lf 8121016361) (lf 3293515)) (node (node (lf 8412526040113757855906) (lf 1026937276695609428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514207752328) (lf 7674728324857902694426) (lf 110514207752328) (lf 110514207752328)) (lf 62129722499121) (lf 1638539))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 8191237149027105013768) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376104027) (lf 122057602613296) (lf 6376104027) (lf 6376104027)) (lf 1720444884832075838)) (node (node (lf 120407194837147) (lf 15034024032) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 7305793435686459179020) (lf 1548349) (lf 1548349)) (node (lf 123710025113761) (lf 8707863122861712195676) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 35736342732825) (lf 9150539910550412492830) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 114361826410556) (lf 106115557105825) (lf 106115557105825)) (lf 62129722712165) (lf 3162463)) (node (node (lf 2751782921) (lf 8855446078252865290324) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 107762877497376) (lf 7449747535) (lf 7449747535)) (lf 2007267) (lf 954870333587488792)))) (node (node (node (node (lf 548883) (lf 1008913530189774888) (lf 548883) (lf 548883)) (node (lf 828759099802157192) (lf 107761266884616) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131956429430984) (lf 8191345248612301635616) (lf 131956429430984) (lf 131956429430984)) (lf 16443547829)) (node (node (lf 147336437276676) (lf 13423067166) (lf 147336437276676) (lf 147336437276676)) (node (lf 103916265447589) (lf 122055186694156) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492372788973043740) (lf 129757271130206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980582641)) (node (node (lf 10478164998020239958042) (lf 8265006119719660945432) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570745373) (lf 120956614574106) (lf 68723570745373) (lf 68723570745373)) (lf 59930162274341) (lf 3424567)) (node (node (lf 1008911880453062808) (lf 9150666016837537234984) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910645915652) (lf 130856648556636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1080994218402152620) (lf 3449251))) (node (node (node (lf 1597587) (lf 1035935129564659776) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 8117288043145546956808) (lf 103915728511117) (lf 103915728511117)) (node (lf 134154714497220) (lf 8191147092427720228900) (lf 134154714497220) (lf 134154714497220)) (lf 16846250171)) (node (node (lf 14161240211) (lf 95669054717996) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 7674566187574735667212) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 8781641067768174051376) (lf 69825364451359) (lf 69825364451359)) (lf 3383707)) (node (node (lf 990895282853224588) (lf 7084324429206577840156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362592315) (lf 96768029491236) (lf 4362592315) (lf 4362592315)) (lf 6912794663) (lf 3293509)) (node (node (lf 99517413499043) (lf 954873084245606452) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789314) (lf 107762474844186) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1144046262788374702) (lf 11275427880))) (node (node (node (lf 1105927) (lf 1144039662764933220) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 122054918258696) (lf 7449600047) (lf 7449600047)) (node (lf 5839167513) (lf 8117504231320823922724) (lf 5839167513) (lf 5839167513)) (lf 16980549853)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 114358605185036) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 8707863109667572662340) (lf 53332690051105) (lf 53332690051105)) (lf 3260687)) (node (node (lf 855771900802187414) (lf 1117002669220626460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1581121) (lf 1933420) (lf 1581121) (lf 1581121)) (lf 8121098281) (lf 3244369)) (node (node (lf 8412526040113757855876) (lf 1008923977697722454) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 8117504225823265783834) (lf 876623) (lf 876623)) (lf 132507192107185) (lf 15033524320))) (node (node (node (lf 9740061028098481635332) (lf 138548666662936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446957) (lf 8707754990291166740488) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853203) (lf 129754989428796) (lf 14832853203) (lf 14832853203)) (lf 17114718431)) (node (node (lf 6862900449933387776138) (lf 123159530176596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 8117459182130410602508) (lf 68723839311931) (lf 68723839311931)) (lf 15101304993) (lf 3309861)) (node (node (lf 10625756967207516225564) (lf 900822191330246696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526449) (lf 130854501072956) (lf 12953526449) (lf 12953526449)) (lf 62129722662957) (lf 3514795)) (node (node (lf 2751766537) (lf 9150666049822886068324) (lf 2751766537) (lf 2751766537)) (node (lf 647239) (lf 129753110380576) (lf 647239) (lf 647239)) (lf 1859795) (lf 711654512359882780)))) (node (node (node (node (lf 1138821) (lf 783720902490964012) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 122054918258696) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 107763145932836) (lf 14698602707) (lf 14698602707)) (lf 16712106168)) (node (node (lf 774704907278172292) (lf 131951999451166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134153036562613) (lf 84671790792716) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510733455517) (lf 8707709976285125509168) (lf 121510733455517) (lf 121510733455517)) (lf 16980385985)) (node (node (lf 103914386186381) (lf 8412670144302153367576) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 90170691190816) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079493) (lf 3326265)) (node (node (lf 124255955353763) (lf 7084387488397454164012) (lf 124255955353763) (lf 124255955353763)) (node (lf 1026937276696404162) (lf 6936696432321592819738) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1957999) (lf 3391869))) (node (node (node (lf 872488965) (lf 117661167542358) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 7231862342004387381256) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 8707709969688055742500) (lf 6376054855) (lf 6376054855)) (lf 68727732019293)) (node (node (lf 10268893331) (lf 125355869110316) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 90169349013516) (lf 4362543129) (lf 4362543129)) (node (lf 105785658223678075989245982) (lf 7305793462074738245692) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260681)) (node (node (lf 2214846487) (lf 6862999529118679597084) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 114360215797796) (lf 4228341791) (lf 4228341791)) (lf 130857387704486) (lf 3227975)) (node (node (lf 95119098552453) (lf 8412670162993851039802) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 129752707727386) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211053) (lf 11678081070))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (node (lf 104465417232550) (lf 7305703361494888349704) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120967253) (lf 8781641061171104284708) (lf 8120967253) (lf 8120967253)) (lf 16980353213)) (node (node (lf 101165338640520) (lf 123157785346106) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 130851279847436) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 8781587036667273412678) (lf 6510321745) (lf 6510321745)) (lf 3162395)) (node (node (lf 999903581552459926) (lf 8855464061865049227292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779502624) (lf 108863462883376) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7449976939) (lf 3227993)) (node (node (lf 15503532199) (lf 1117015866312949856) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 6493992592248802672672) (lf 1794243) (lf 1794243)) (lf 16175177937) (lf 16107266160))) (node (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (node (lf 11216124835161333678120) (lf 8707863076682223829000) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16846151899) (lf 120959433146436) (lf 16846151899) (lf 16846151899)) (lf 140204578824383)) (node (node (lf 8043618172539877081226) (lf 131956428636256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 8191291194421656813580) (lf 33539064438813) (lf 33539064438813)) (lf 15772459235) (lf 3440943)) (node (node (lf 106113677910173) (lf 954873083440300072) (lf 106113677910173) (lf 106113677910173)) (node (lf 565315) (lf 122058944790596) (lf 565315) (lf 565315)) (lf 13429734148749317144620) (lf 3244397)) (node (node (lf 97318121824421) (lf 6493884492663606050824) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 8117360113933724549152) (lf 1712209) (lf 1712209)) (lf 8121131061) (lf 837755301926486044)))) (node (node (node (node (lf 1138823) (lf 1035922481624170540) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 6493947543058389352456) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 122056797306916) (lf 1744981) (lf 1744981)) (lf 8523833435)) (node (node (lf 774704907278172292) (lf 102265856147496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1396149973103722518) (lf 7305604284502109274124) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135030266232520916) (lf 8191237171017337569328) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1144052860462170304)) (node (node (lf 121506840682637) (lf 9150296715071022415900) (lf 121506840682637) (lf 121506840682637)) (node (lf 103915996946589) (lf 107762877497376) (lf 103915996946589) (lf 103915996946589)) (lf 1099008066820260036) (lf 3375425)) (node (node (lf 55528357437477) (lf 8855446056262632734764) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 90170288537626) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1117009268907638868) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025444) (lf 8191093033839028895752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 118211661586583) (lf 8117450188125295378468) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675216444)) (node (node (lf 10671546515) (lf 13423198254) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 7674584201973245181964) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479638) (lf 8781641074365243818044) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195149)) (node (node (lf 6375596055) (lf 7084387479601361141788) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 130852890460196) (lf 12953575583) (lf 12953575583)) (lf 8121016421) (lf 3162443)) (node (node (lf 125906229502117) (lf 1008916280579457088) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 8117360110635189665818) (lf 114912455598217) (lf 114912455598217)) (lf 7584210993) (lf 12483387450))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (node (lf 130854635823270) (lf 7231970428395444469768) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549304248956272724) (lf 107763951239216) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139104127525053)) (node (node (lf 17044376608787) (lf 131954281152576) (lf 17044376608787) (lf 17044376608787)) (node (lf 137451705696443) (lf 8191147079233580695564) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025212113) (lf 8707863110767084290118) (lf 123710025212113) (lf 123710025212113)) (lf 3440927)) (node (node (lf 53328528793629) (lf 7822176178857304195102) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 129754184122416) (lf 106115691323553) (lf 106115691323553)) (lf 16040943843) (lf 3244381)) (node (node (lf 15503515783) (lf 1117019164847833190) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 8191093047033168429088) (lf 1925259) (lf 1925259)) (lf 1085498367919390896) (lf 16912572540))) (node (node (node (lf 900803497552822404) (lf 116558702215196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864788446912544936) (lf 90169349013516) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9224371956933029675162) (lf 120959567364166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833121)) (node (node (lf 51129505521691) (lf 136355548954736) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 8781650055176219508748) (lf 35738221977629) (lf 35738221977629)) (lf 15772442787) (lf 3211569)) (node (node (lf 123705863938201) (lf 1080973873006903336) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 120959567364166) (lf 1614019) (lf 1614019)) (lf 132507057873125) (lf 3162479)) (node (node (lf 97318121808009) (lf 8190984947447971807240) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513271053890756686) (lf 8117414157129253093408) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980582645) (lf 1008892087766876188))))))
set_option maxRecDepth 524288 in
private def p26573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14021cbc37f072d0e7e1bf839e873b0dfc1ce439b86fe0e6a04cc089013138b61bf8e2c9a7f0dfc69f4e31883e12823b4c7830ed138be39486b29c5b0134213851d073d33562388cd48f0b1dac3c24e2b86fe0f241cd4e2986da388a355c03f0446143c3554e278d661b2c03580a3019604c40c34e2380ba388a712c35f04aa0a1a711c05f0559371e0448dc69c4311b427184c09c3f0e3470ec7770aed376e044811f1bb51b1e01b86c68d771c7435d4d4581123512363c08f010f1b1c38e875307f902160428015010d386e275840c9c33014c6e04dfb819a13640b941cf80a62a8a0e3c1cf0036071a672c6070cc1335623785f0981b00fc3554bcf99aa0fac1f68ce4973704ac43a4aaf955e041c6fd4aaf955e04045cd4713853e1c9438946d98f261b625e2cbc5020a042c5cd4bc5981a03f45e7439986fe0e6254dcb9715562a6c07f8ae4972f2e5c07d810917892e5e5ff8103172d385e10e8ac89c2b07cc0384e138d661afe3c986be9c2306e41044e0f819a034c4364e0d86fe01341cd4dff806e37fa3b0c7610f061cb2705c46d0941382631d85789a6334c413a4e0789ce10325cec6bf0f261acc551c0cd00d52a5654a810701fa042c5514a95973a04340828a94973b2ac40808b9c99af335c6e54da789ca369a702c35104e9380e545810d170d1c0e38e87029c0310442f84dff83e6344a6fec02303911b863b786e09bf703f45504df9807e141c3554df789b2122a6fac48b0eeb1d743a640738eea1e4c3a6407180e600040384df3884235fa6f8c2a906e937b61bf8ded093d37be21384251bd137b621384251bd5335e3378cd69b4711b46d146e98e3a1ba26f5c3e11bd315842af85f09b0b0d440b74cd79b0a12fa66acce119ae0fc466a4ce187ce0f946704de789da1022328c4e90ca1379633c84c29bc701140688201010d378633785ae9bbf189c16f4ddd870a17c26edc0430131376616483749baf13c46d34dd589e210326e9c4e50819374638e86c68dcf1e0c373475d8f261d72387c70f053d373e26e84029b9711b43378dca9b9b11b46e5c4e109853726085848c9b8f047c04c4dc5806e02426e1c40304f21c043a847718ee20e326e0c03700d91b6e3c186da9b7f174c2d74dbd89ba2ab2328c66f0985191632286510be136ee03083bb076534d60f58d349b7308a413f4db786c60dc41564db583e6228a6d9c4d709ba303a380c76b0e01027e0138019013d36c667a83b29b5f020403f82cd01a936b626d84028ef71dac3bd40d9859a03626d5c0c1088936a616182969b4f174420646c98d921e443584da5854a0a840ab4da389c6128a6d0c0511b3f024435f87930d6601aa3a4c74907a93676394874c9b3700fc6ccc0911b2f0fec6cac6c70e3a1d4a35ac78d0d69364e20f849e9b231e4c3ba47078e0e0a326c7c0e105a9363615282a1029d362e38f879f8f421e7a6c4c46b027a038a394c7930e51361e39987729aff0ddc01f8d7f011d36160628d838822111a6c0c377012235fe1c58d7d8d8e1c743984d7b8e6e1e3436647098f1e1c2238cc7a10e3135e61a482569567022c0448ab3027a2a520ebc1d70a7134f60ea825e86970d2c2d646df82860a7c69e86de8637022c0a88089152a2a9409d87aa857f0c6c15f8d778c160a5a6bac13d160135ce5548ad101fe2a5a6b4c08b1ad135c615f82969adf03ec584415382022c720a8c1510552054a6b6c6bf0f261b926b5cb0902062da26b4c33b05b91c3627a85388e0f1c843cc87068d5f1abc386829e9acf04245804d658c1e0a626b1c10301f62c926b0cc6904462b1a679c22518b90b4e30e82d284b718b4679425984b20a9c12d4d5f832207826aec47301e1356e0a381450559356631382e29aaf02f46aac4110889354e3008d389aa3181c3308d4f8bd614826a6c6090cc10d6619883591a130a7c684871e8a53076c27e85368a4717942f6842c81b7148c2f3852881a7036c15280d29a970b3c6a4c6030c2d351e15082a70415351608f804b0131350e0248d2c9a8303640a682ac8ee31cbc2a886ad8d5a1dc204dc0890472012404d47778eee1cae3c6872a9a7f012c1cd4d3d8f1e1c3a1d9c381076510c6044804b013510ae21585e9086134ee2f285ed08511e26115809a8df31e2437c420f83ae14ea104c2090546083a69cc2cf0c2d0b4616886169a6f13d429b4d35807a08540488d3384e634c635f87930dfd34be2e28d289a5b022404d4d2b86ee141c01d838c8d57024436086ab0e560e32694c5070aed349e3c187609a4b0ddc28780410719348e01c81ef00d934862ac83e09a3f176c20646ef8ed61bba68ec4750be1346e02c8d198496029268bc47907c11bb601e86ed012134560f48d1380a601b2688c04103d614340d34d0f859a081a399c7910e6534362dd85769a170a7c3828d098f421c32683c2470b6a0a0a682c1ff0101340e02c80a49a0317342054cff8d7a33f63c886c899f7033c15646d78f221b5a67cc77b0ed61b12376c1a70d821e343764cf78a1215da67ac1d7055933ce1a382e485c30d1c31682e099e306b40de803293e30b3405e844701ae018403d83b2931f0b240be80d483a7166c0e98250931b263c4f8854b1319263e29e8541131d278e0eb8536922f115c22e8451122e278c677c0bd088906de15782e906a506ae0d581b70065) (q (ReplayFast.packedGroup 6 0x1df27adc5c31eb53d7e6fc85571e493d763a583f89eb700e476887591eab1aec3a94f459e8a0e92363c3e31eaa1b1a7a9c653093d3bc628d8ef09c57146c7154f4d9bbe03da75ac3e3006e3d3475a8f529eb31cdc3a74f579b2a023a7a9c0530d661cd47a94f5580a6023c35e86c10e661ad47a9c3a50a8a38627a8c77b0ea20ff27a7c03719f315dc67c80909e9b00dc7a5c7591e9336540484f4788d21c527a2c5411a253d0e0ae82749e8309cc05386fd99fa1bf279fc4f507653cf627084a29bd70e046f54f3b8586035270fc3770a0e171470f4e478076391a79cc5590b5d3cde36987488ddf0e3439787310dde1aec0d3800b00d90f261e48d3e9e6b0104799c4211bee1d841c54f3183c60a0a797c6bb00d93cb627a85f09e5711dc23a8f088e231dec3884f298082143c1c74f2780b20fbc0514f258e6e1c5a791c75b1bed3c866938df69e3f1d746fb4f1d89a604ec1f98059086e12cc3b68f1b8da63b72780c0cd1e013c66259843307613c5e12580a69da703d476980f09a330fd468c4f1582320262789c4a30942182431185f09e2308cc6964f0f882210b2786c5230ac53c2e23e847b1e13144428b85f09e0f349c1ea4f059cf23b7436987649e0704cc3d04f0180a23b926fbc4211bed34362ab8d0c9dff181c29043f187e21b5277eceb7012905b6227816c9df710642234e79899e39e277cc46d093d3bde35986bf19c13bd621d841c836706cc0194ef38e36178a6fcc3ed1bf13bc611681c69ddf3acc1f04eed8f1e03da5cec05117391b6e23481330db6038a775c02303953ba66f48d169dcf19bc2634d2187023482772c13b09a63b74771c16d0dce1b3a770c6b119fa3b7276fc06505593b761f9813b01453b6e02c83ef026603ec76cc0a319fe023a76bc5591a2f022c68b4ed5894a03d4769c3451bbd39ee28d8e7a9da307bc6894ecf819a3502766c03f0a0e3b2e75b808e9d93010c04c4ec78472012404b4ec584660272761c21501211d9e12587669d83181414b43a3886e0e8a75fc4370a5a27423b3c3f3027a029a33cc6790ecd3af627784a287470fb429683a29d7700fc10a850d1d73024475bcd7d07193ad635f80909d671574758c55b0be13abe307829a9d5b07140e48519052d3aae1d282470a5616b2754c0470a3608b40ff839f038e0724308802300fa034414b4ea7886e0cba752c37f07c13a8e32985929ce30fb47384e8f87e63a3a750c02d03913a7e28d8e0c9d3b0b1414b4e9b874a35ec6814e999b8a384c6e046ed80161bb274bc211012138be01b81ef1ce638bc6e04e958b0a0f82749c47b0be13a461a18dde9cf715641168e7a9d1f04f40514e8d8e6a1afc04a4e65808e3992745c77f00f93a26329858c9b630eec28d8e328cf3173c2ac8061008e0eec732839901020ec406880cf1aae36c433c82550b5d1d9e0308381008e0eec7328e330732020428881fb0a6e1d9a3ccc22d0f313a1e1608611052d3a1611984309d07013428d839e9d031a9c35286210cf539fe1a3862d0cf539f62ac8e7b8b9e163a727c3f51c9d38963088da88f3301142e781ff05063894144825319f61e6273cc467091533ee0688cfa9cb71104064419b88ce396a009c19b002539de73a838a9ce314347384e758e661c9a739c50d071939c61c6852d0e4e1ccc1d247678ece0ed2737c4b30ed21ce2736c5170b2618241cf4e6b8e661ac2734c593093a0e7a733c0490456025a732c3bb00c201fa061c66f097d02fe05f80c30065398e67e80a28db71b6c36780a29cc3051c07a8e5f85be377c2f685e51cbb10bc2524e5b8996122a72cc5030735395e1cc8e558c1a1482729c41f073d394602580989c9f014468c4e4d8206024a725c3730319392601f8e4788420e2a722c1910065390e1b98e418ba60a1a71fc5791c7b0f4c2464e3b8a2a14742f8465188f2194271cc66f0d4538de33880cf0efd38a602380610776020270bc6d708d2385c07140e58dae11a40728e17801e1b526fcc52d074936263c2873a9a8301440354ce1806e023a5e7c03f071527c621b87708f43014405147999c5201f23cbc21d1b891e4e02880a48f23024400080a48f1f18b41a382de8f1b092c681478b827a36243c4c00901451e0e2ab824b0b411dfe0fd820305591dc602c832e8edf0ddc3b8476b817235023b3c41113e11b1e1f186c68eb30f8c1fe47578436385a3aac3771bf11aae1bb86aa874f02243c4438b86ee0e2a1c7c377071d0e261bb8388871b0ddc1c643a386f20e8a1d2c379074d0cbe1bc83a4836f0cbc0db4725979e0f8c670471b8e4a1c6a387c78f0e1d02ae3c780aa8e3b1e3c3aa46a98e3a1aa2378c71d0de11b4e38e86d28e2b1e4c38a46eb8f261baa36ec76f0db91d1e3cc87968deb1e8437a42bd8ed60af23a2c7830eb11d0e3c687568e6f1e3439b46d58f221b52009c79100251d063c8877e8e7f1e443b345e38f16178a1eac74507a91c5e3a183d48e2b1d041ea47118e8e0f5236ac73f07a90af638a82bc8d531c5c15e429f8e220a7a055c6d50155004e35480129c6b044404c4d0387de340a719c047073536ae20c8daa9abb022c6ae40f3811603ca077c08b01dd03d604580f481ef022c07b43b787020eda1d7c381075d03c604580f0883b0e0c20e409d8112027204bc089012d0ed61c083b487630e041d84501870a) (ReplayFast.packedGroup 6 0x130a86ac05921a735ec6fc4e6b9cd612ca3b6c6d30ed9434613982b504e938161098e04a19f048c85c50cd8232025a865c10d01253b0e01e8ec2a1930fa402881f32131431e04886bf0e9a410a32ec65d0be1431623684df0985430e1099076a183393c12586fca05f0fcc81746fd8dfa09ca85cc049217142fe2f88de9070a3e6a85ec4db07fd42ee02482351a5942e611a8096a16f1d3c6e750b589ce1022859c2c3052516862d080a4a163018404050af80b237e23bac775091942b602a8137014542ae3028da89cc7398c03550a980a200dc1fe874d0e961d3c35f8cfd0d6a3384051806b01f204c40658188979b04cc5e64dfd802a37f22d0c6d10f0a1682853c0230a520eca768c0391da142961f683a4a1470ef4850c0610765427e27a85349cd71db436980a280df39ac037509d87d201441fe8f5500d9426e3a683fea1330ff47aa8dc09c331d647aa8e18a12f010c6964d1380a6344c7358df8a12b04741178096a12704647645091815a0514078508f823a025a846c10b1b09422e0fc8191038942260ff8288a10f146428985f0a10b13342004cd187ce0f946685083827640927a2c03b0e9a1d2c3a787290e661ad47a2838ca1030f9c2dc83fea0ff1724201477187de1dc283ec4dd019a411283dc3e707f91e8e3d18668a0f340048074eab80b233f43998eab01490a460e481c703260a442f8507786a209e278dc9f100b23c6c39e507580a610dc737832ea0e711a407f80e29fc7041c04a4f1980760e2a1cbc3b9072d013e233873f19fa133c76e813b009e3c623b8c73319fa01643b880a308663f8a717c0511c5d16061ed858109490e9602983a4a0e30874048506f99aa127a718c0f91c6141b626f8408a0d70ee41cc5069877a01fc6d7c3b1017a36ba833c0af0839419627285d7080d418e304842ca09313740669049080541863af905f8e560e2282ec6550b29416e0fe82889ea711b42708f52a0b30f9c5a85057806e411276fc0631dbd4156080878aa0a7012c1cf505180763b3a827c3fb04223d2274bc6bf1d2d41361c083e0a02f01441f487a10d92405a825c0fb1f6941267aa8070a08f02f42234881911221fc2268880a08b01441f48f7900d53bae00a8eeaa0870f9c2e083fc9b3f014401b8d9ea0830e947ac83fca07f0f8c81ec4dd07f540ee01681caa07313541fd5037886640d61f78770a0671324818c3e907f540be09e87a0a05b087c04a502b823e0272814c123012d409e0c883d707ba011402f803293bf234446f82e911b12696026839e93230c0c18482f7134924be4c882f312560ba449742f393220bb4179899292fb277c4c0854312f940960288e6300d9408e1f2899789a20fea4c8c92d13220bfc4cb5021843233cc634501f939e2b8280ec1210655406e10d8217182902ee05c8156816f02ec05b8032a03336741fd5017807601aa80ac03f0121404e1f480a4a023048432b84a68f171b5c67e83f30f15403e283838ca01b172c7ce4ecb807e3b2a805c0591f3d40260608032992f151c4764c378a620eda612c6110531274e11282231849273e4e78c97043e30c24e7c219042a30da48ac2131585244e327860d094d028602880a0922324444e7891308a224524e7c45508a6275a488c9cf122211744e9439383820e4c06d435984ca07441ac500787d2029a054c05907de02a2802c4d108030f94200500387d20ff2800cd9d07f93ffe6ce83889ffb07cc0f58a409ff70f6c7fcc5cb0b193fde38c879493bf153c2a289de9b0300fc6c04ff580b2014452b4ff380723fc6028806c9fdf04040494fed80c60eca4edc0511f3d27667f689db13b215344f049db8a96153c4ed4fed92fe26042a4897a9fd717243ac4fe98ba2101a7f3c55707ce1b527f2c5c707fd36fe3378dbe9ecf3d9c1ff4fe382621302790cf210d853f863c480e29e3f3c7c3a64fdf884212227eec46707ca1c527edc6c10d7e1cac3a6838b07f6107c26484a69fb30fa43d04fd780b20e927eac4d707f53ef635f8cfd1f7a023a7e9c03f1f013f4603f808103aa343a7e7c0431e213f36091822f01393f2e1b382849f9304546ae4e8b99f63a2a7e3c761091d3f161de84089f870e2c3b0848a9f8336541ff4e619cc203c27dfc6c50da202447dec00101453eee029832e9f73135c21083fb1f6f36741c54fb5807e023a7d9c47901e5188e311862507c13ec600a802303993ebe08f84a0873b354c6a5839c9f5b1a9435185ff1a7133e601e850919f130361bb8c0c9f5713b42064fa98c36199a7d3c33506a93e96199835486470c8c6d44fa3879e1d3c1fe4fa18b8e1d627cfc3e907fa3da40524f9d8ab2164279bc13d08d63cdc0514f9b88da0f82715c04d1c553e66000808e9f2f0f9c2de83fc9ebf0de47af4f958cde16c27c9c0531f2337e42de8f908e771544356873a9f233d643ac4f5782123d5c7b04f8f8daa1dcc2bc4f8d80920e9a76aced501e13e2e1ed858e9f13045423984a09f0f13840614f859f0636547b04f83806e3e06084808e9eff0f8c7bec4dd1ef7073c7bccf5507f53dde08f8ec49eeb11cc07a4e639cc61ac2758c5950b1e188c7584f078336119c7834f73893e3dc62ae855b084e3dbe21285f09edb0dcc1444f6b87d23d941fd4f698da61d4a7b3c6d50e953d963a58cfd0f413d8e09980a29ec3136c1fd46f18de2))) (q (q (ReplayFast.packedGroup 6 0x34ce6999070a48300fc83c4c4b842a312a8c5c03f23161d64281874d1d2e072291fc2151841423e024908ea47b138c2368de4a4771d2c8424f5d8b720f9c7ae523988d22c421fcc4d7084201047db83f8a46f3d64753523589a20fe43a692338e52349460e509b89ae426a847c235211d48c6283922f843618ec2be522d8e9a44c2915c63b020a1232904c42109ae0ddc802874d24123f72914c74f2009489e3078296a44b389414b860b094d488e26888f6a443011406891a680e701cc2be521f871a48763bb857aa437155c1f686d49f1f086c31d8f8ea43300ec83c50bf8c86193c85f52178c5e0b8a7bdc4dd00760f8c7bd52158a660eda909c42109ae46927d0d1b11f4148463948e46a41f00ec1f18fb8a41b064c280520b89ae100a518c4cd14613cf62368f3c9f473e8c5034e3f843618ec0858e3ea4130f4c394875d0ad70e242b58488a40f19d43194fa38b8e3e8a902c7291e31480e0c881ca8007000c36b9072a4031cbc3bd857ca3ff0cfc18e8374a3fb43dc69251fb815a00ca8fcc421169547de0208fb8a3eb010c7648d2d23e7048c11f51f18b921d648f7cd9d230547b610081f9055947ae05c82aca3d31ccc6fc51e79a4a0f8c80051e5826a477a7d1cd250082143c10b872b1f4638728f1c5571c3942de807872b216d478601681c4a3bf03f46c24e09843638228eec46923b93e3e2ab85bb1f1d477607f848aa3b702b407b51d98ef615ea8ebc50f042e15da8eac33f06e905be083816e9acf041c5914d639ac6359c58741b3838606ca8e9c1c7057e0a22750c0191d4135be0838d6e972f143459b4a95811a2a545cb51d1843e306a8e7c469020612328e6c381078a1f228e5c367065947261ed85908b0316542c08592a38f041c5b451c5964a043458e51c3812a35f41c551bfa37e308a8e0c46908ce28a28dfc21f18e146f6118865f0b2946ee01f8f499e920ff28dcc3c1010146de11890dca36b042473c51b38b1a0f6c24f51b187c646be0298f44a35b45cc81c51ab80a637e2147c1fd051d46a626d84d51911469e100807c9d27349c899447d88fa3a4a200c4d5080146961c58d9d0805468e1f28fb8a3430f6c2c9519f8e9a421289dc3e7227546767e0808ea33702441f38086a333007401881c4851f0a3c0e35197864e044c17251958bca17ac2925193818a0ab28c8c50d22bd082e1418285058e082a8c7c65f0242368a8c6c36d0511462e01f91730eb1420e6ce91309ebf0fb47af4359856a0d6279bc3f31e6d1b6e07f86da8f230fa43c8507587d641d278dc3ef1e3526461f9908285e72644179518987c63d82363c0370d8d33e61118cf89ce30104738518780762a8a3c1c5bb0f0543262e490c88ce713a433949f187de27c27f1c0371fc53fbe1128feea0430b9c81049d3843a274a679c21d19e546162ee8e1aa30701047395181807239ca72dc0631cb5422e022908aa1fb0cd487e4fd787de3f5a808c4ef202119460a486509c3b38741c6517f80960e62612c2c318490c8e3058322a2fb0fa48bdd17307f945e61b38288a2ef11cc826517580c20ef468251739b3a0e328b8c6530b2945be2738d1ea2db0ef4205516b88e6045425151698c6a12928b3c74d22cb137481851638cbe0b5a8b0c5bb0b3d457e1c68d9d1f2d12ce23384b2a2bb0424790cf211fa50d2e1a585aaa2b7051c1af818aa2b30ef46f3515789ea278a8aac46d09c612828a9c03f22a30fa47dc50798b8641e2718cbcf1c623ed28a7c04b012d45361dd8e32a2970efc719514989d6101a8a3c4711e1145161f183a485af11cc08d84a481df044c16b814701dd450e0a48479022603c28a0c4df0819434e2ed840a9a3701641f790d31a3534160228d048edf14b43b7513f8e9a44f61f48fd4a27700fc7dc513989ba41fa89bc23f086141a6021806120d144d628688a4a26710840cd4e2780a2389a898c3e5099a0fea81cc3e5207144be0288edca25b04246f9512b843a1d526eec3831bb93b860288ee115453cbe0f98f2f1a5544a61dc840aa24f3aac358512587ce16e41fe4f31848e3cc2709c5d5081537fe01b8dff1c2641c2891c6b50e9e3f52890c0531d4d447e1f9804ea23b011c1dd8398a23707bc01c909c9ecb0fa47b28f60a2331c9c398872b19fa1aec3a780a500da099c1fe4e6b82760fcc26784671cd5445e1f48f60a22b0fcc0514f2f9e5e1cc27afc0591ebd444e208844287e3119c1f851118aae16dc2bb510f8b861d62748c5d5077e102a18bc3171d2139161c080651c893a9e1f58ea6a21b02f406a463f8c3a18fa885c08b01122a6e54a8a9aa1ff03140ab479b8c7e43fc3cd51098686095a883c5fb0519441604582dd05c60a842f28616a207182c14a5101824243d287fc7090519437e04590dea1fb186c33450fb86860b9287cc3430b5d199e3cf86668b430fd42d050f79b3a0ffa1c7c4a50a06107c1c750f58cae128a879c2ab04bd3bde01b80511dee01b2878c2c10c1e06ec14c50ef8a063b2a876c54b1d95015e30290e880ab015402b870ea1d717241fe50e9858a185a873c2c50c0a0a52755c3ef1d550f7e1ef822d0b21439638786f704a1438e3088d70a1c3176432a8590a1bf0d0c16e50dd8cbe164286dc72b0e2d1f461c08383208d1f3e3e887cf006543662e08402a1af180c168425d83ba0972339c673029a) (ReplayFast.packedGroup 6 0x1d347de874a8f1300dc94b46db845e04a22b4c7890e96445a007c3e902661e8467e874b0d961d7402884db01fe11a436d90bd091a003c2b487148f1333f436b8788a63700dc83e53198076454298bc1ef10b53df61f18f7c9b2f365c6704707855e0ba438381b69297252c17a893ea62b08ec04b4eb19d6219642ca5313801a3f9a988c2251e914c3e07d8bc2a5ff042c97f44fb89f614da986c6c31a4e13642485243807a3d5a8f4ce1d248600048f48772841f083c84f85290391467e111919a9cbf1ad48c3434582323c54239801901e203d41a28e5e9fbb3f748cf530b8a120884931d2630ef61d447cb5225858648928b8c5d922e14c261d08e2a9efb00dc7be51b38a0646ca8a3c46f228d4c1e66a84e1093e1a8c212866d0be14c167b8858ca6071ce43b484b0a14b00e40f78d128e7714b42db81ef0a121cec8525301845e045c04e406f80a607bc0378df89b0f37e46c38576a5ff18ec24852fd9d664a9a753c0011d4d1bc63788576a5f700f481652f989ee158c2f28520a5ef1d347cb4e179c2e1d6a1d1c5bd25ee0e8a81ed03d01214bde39b9228a5eb305c1118acaa5e720640d0881ca5e302f422452ef98d6087c60b503d8d7e40f2976c03d16654bae8498baca32301048c85001a00234923b7c50d0edd4ba62108a8ca5cf3f3c54052e587ce0f9457f4d6b86e613bc0c745819ad604040868b0e871700fc35f8729011e0e341c580f90b014b8e11892e2a38f04248e3528984621764944411381ee03c408982dea5c71764148524d868a0b9232ec65f249912f625e84448c97192c32e52e19f82024296fc2c901a9278607b812c93bb36940c2497d92fa27844ee854712fd4b7630684290bde149296dd0af19254b6602c8e70a5af10845c652d59652041c5b652d387ea398a968c13d172141ce0fe81f705591e26099878920e54b3e26f8e30a5534aa48c152cd877a434a965c061077a0ec22c0c503083e16028e8d1d116cd4b261f183faa58f04245b452c59686087c59652c38ca646ca960c65309de46ca95fca45043e28ca95ac2a325694af601f9151169543be2ca91c921de128a95dc0cd16514ae61478b4ea56f08c4951525989be496295ac2a104bd356e6ad80f08cb708c42ca865b1d614ace8de82df1bbe15742c652b189be347a957c23120b94a361ed84a49b43360401f8da107d24a3281ec74d20794ab65ce808ea54b0fa495252ab87e6398a877c0f921dd382e26f8e0aa55336748184aa38e621aec551416982be05a473152a78cbe164a952cff11e633cc43c94d0780a23fc41f49003014a078c68352a38cbe16023aac10716dd0a3e1478754a54304ec793428f851e49d294ac2ad1a560a1c948c3410b5d49fe3948e48a2cf112c81a4d679ace2d9a695c25325451aae35f9166851f1d541088d2b007e141c1c6872719fa1ccc14786ab03fe45d45a380591a0637e41238b510baa0a0a858c3bd21610a461b48288851f49fc9488b49007e4a8407c80fb02122d2c582828f071a1cac3a79164851f11cc69581ff008a084401f85030ade0a3c0e48ea1252a400c0c880f5068a464c3a682d90e520a441c5841f08394a8e12a82aca54300fc0478ecb0d7e15bc3a69002a53f445c6ca8fd2a53b042450a4d2b9a562822828c0f5015e17c2695cd2b0e621aec8289290a5370f1c2055299819a398a94bc0910d7e1d3435e8cfd07d236843d0816320614a56114811b1d423572949c7330d794a460508b188d571aac596528f86d20a02946c4591b354a2e1f4874d0e961d3c35f8cfd0d6a33843d0815b1a814a261b482849d0313746cd467b9d023eb469c85e50cf538762ab85070b6e3872943c47f07c14a161b985dd05094a0e9298094a36346c43ac52818446308a90fc50f243d36e61b38db8a4ff088c596448f8c1e36a21eac3d51a4e123a1dac061076949f62968c7ea4f7170c801527989da128a731c0511cc549de1f490031ed2029a93ac225168549ce1e98488a4e33714503526f88422dfa92cc46d0ee1480628792011a493b361b392589d73140c75c40a181420dcc01f8ecd0bba13c493583bd24de0844111908905120a1403d82471c9604c4283838d0e4e33f40548c18a4df0dcc2ee84f124d60ef401f8507071a1c9c3988cfd1ba2025407c818f031601ec0988287048e02a45a3526987d23d228f1c50723c53b369348b48814349a405085dd1691028628383731d9a13c493782110142282205cc0b9031d49be01f838d0e623744936cdc514113b369348507007e0e3439886bb0e4e33f41b9875504223b342748a4b007e014403681e30502091c05283f3190d3b3652580a18a0e00fc1c687310d761c9c67e805100d63b3403680cb01f2078c0c480a1050102e605c818aa4d7177492f5269807e0fa483c5267860222c287bc4d721ee3922932c5570b7215e2931c5570b7215da930c47d01ed497e278840ea4bb107c7dbcfb707f9496e366873713e149661148288a4af10846424245848a0a02050c131048e028292ac131031138c635f87291c61494e07c818aa4a30a8c06b524f89d63fa28e1c03f093e128c20f80f923854936239811b09453be626f8ef8a00316e41f39000a33716e48cd416d889605b2925c36b0d4549261e588eaa48f0f942688d9aa48b44ac5a752438aae16dc694500f807e403a4abc54d12ad)) (q (ReplayFast.packedGroup 6 0x2d9a79dd10b0ff527be1b98f3a93db160453d81051519263614b85e90161261e0868b7492b7256c2a08928930b26144c689ef130e27b219dc33b05bd4e9e22587cca5e30b0c19d82970bca0b7a0f0c1e10a6646e27acc3a9088d274602480988a771d647ac90348a5b0e8429684370a764bc44e853a5a3de408a945c03725154e8e1dc906b093610227c1c0371f051c2e09d84cf08ce1c2a1e6c03f07994e8601e8d98a73f01048a8539da2a200048ff43cd82120f329cdc23f229d4aae09d92aaa73301647c85397a4b21ac275bc03b1d6e37129c7c559023211cc11985cf013e3b4c2c8528782763c5a90fc3e90e4e1cac67e87330e9e3c9c81a84ab07f541861f18e9a86af06d41ab43cd88420f347dc4d4f88da194c7a984a3083e4e3a0d4c5cd080d069601f810d1df901a601c8068800b06a400281a4992b325461681f3147932560f581ef14b130261c0837f078d270e2f28d4e832f13e40cb49b393660ba44e145eb8bde17ac23f4be18eba364464a4449870e11224f5c42120c212424c5c041243d13fe01881970bde17ac27f928692eb151429e897493133eb414349878a8a26224c2c98513d6261c29f898a93d715342a389ea930b153c2a18549130911262248be10a1a3022224c5070a122f6a1d6cdab00660eb40638448a72b0a9c1508204a72304f48124f2f80763cba777c37f1e563bba2b4c3e90ad135fe26d8775222d26666bf86bf13324e429c9cf271ed24b229c8c74d25914e3e07c8d7ea71b1564752538b8b5e16ac0ee8538a45b1afc916404f87e60424027538981f64e227f3c00120f13d767f38f5ca7131e2c35e904aa1ab435471e53879eb2100a8c0cde92661440e3b88ff787b63aaa4d6c4df080d26668b386bc932b105420980f493273fc4359872923010bfe17f8993061e0c244d6499385fe2664186899285ff0c0c18382ff132926a630e863d06b73fdc16a43578582440a14ec35b053a0d5a17cc2f905e20c2c184894485f30be449b830f13510be617c82f7127935866b08c12a6fb01648ffd0391ed23b72200cedd1ed2100268ac0391a29408602383bb00c2020a637d02118dd250e15b894298bb085462e417782ee47fa8bbc08b22ed4bb62e189da8f070fd43c14faf89c63eba957c51326f948f601f92ec9f3317649574efb829a48f2060c0c11df53c4e1ed8f12800704cc26c842108d237dc7e180030eb535b66b68fb480df00e40374f83973a3e0a027c04f1cd61af47cc5385883e1d929a9c60d0859265e1f2874b132d3ebe2368faea2cf1ccc8b34e9b80b219bc2d785ab048e14ac74d523787d24d4a1f5c3eb00a6134491b538389ca2daa90dc379243544fe35f913e98df33cc6375381842223827a5c03f1e954dfe8f790eaa09307cc8244761871a1d84246537d83264cce2989332a6f717649bcc65323923af27f9c1e91fe54dde1258f9ea6eb0ff47aa8d40a6e700dc7a450498b9241229b8c5570e2234329b7cec9212e452c30683bf008e020403f81b902fe4dac21685218bde14829b6c217034d4dae20785891a7d4da61a58256a6cf393c90886caa6cb16fc69ac24b1a694c362108109261a3f4a2f3c5ef0bce10b270ac6c91c294d8e1dc8de69e2f0fd478b5361877e10226aac3af1fda3552164c1870592062a9afc3e920f200047cf4c4b843a312a91fc21d247d4bee08692fa9b13040c58543eda15e36242db852d0aae0fb42cf49d3977204f464f49cf93a6273a9aed2e9150d4d6e19e834903194d6696b8b78a6af17bc6774ac395862de42848aba9587141c2868ac28dfb1bf40524e5f9cbe1b32782c42b11c516a6360872b1c9113ee2d481dd09f51d968da81091e0a1d940008dd11f014cde8a683bb00c23cfc99b5237a46e0fea9aac1191ca14d4e26883fb1eb227c275ec6531d794d462819052a69f414c8a7858b09494d3601d907ca69713dc29045b38cde16ca9a4c479011641329a3c23b20514d1667e8d18a68701841d9915701014d061df90b4a67f00540328d3707354cf61df906ca17b155c2dd8e089f9305247e4500d8baa44a271cc4e91c713cb623a847707b619bc2e5900d0b1e16ac3268f2c9547391c01d8051154537be6f793309c7f136c2e390bd0e9a1d746c88e3ea67708ec99cc65520193fa62728fe8a59f11b49675337a29a395488e42c98592035a99ac5cd08193e960818ce09e1f00dc04a4e6f822e42e227ec1db09fa14e271ec1331e4d325671e857a8e170fcc21b8e6f20691b763018f0e821f0a3408786dd0e15250e0b08fa4927f24fc10c8215186524fe64a821f184d24be28d914a85e724bc179893f126e0bac49c493f85fa0bc449f493b928624ea62ec21f18b9250e178830912854cce2ad8500a4a30aac9284f4580a60f8c7a290ea99af11b466b533186fe3e6a997c5c11a323da4201532d8a3601340e4532b8ca64032994c103011d4c9e20c80c1016144560289114914322a4450826911354c9601e9268879f170c01e822319f20f3c7a4532387d21e4a990c04123454c7e01f9268a63b07cc84e4fdb8ab23e6a4a4c1111d91243e12f827e920f162445447918e9a1d2c35f8cfd0f2101de7cf800124d101d603b80750065238601f8ecb012203e47ed43cd879a3f0a0b1c8e102c6056c4a448e1921e057c48348cf919e235417a88e0a52f00dc2e18f489f7b) (ReplayFast.packedGroup 6 0x25da9ecc5e124ae272e4e4854f13952a164518a8511d54f5e289860719aa005c2c2801d07c12a162a788ec85c318840e18049003a005c28d85850b16140c84383e108f619543298681025a0b841798b6313da3b2c54253c58512388c5a94981802e00541d884171a4119a6795839a8bc326044bb845712f114e615783530e461c7c384879f051a178433441df80c2077c29c4f59817a3d626dfc2551b7d34ce2dd821d0c3e092c0008d32a58f0b349e251fb869e16d413888a0846b08d48a740558b76015493251c5a38a29f2745c6270cc12fd65fb84d717e92b9615082a3054a3a2a555caab258e4f3c5724aaba38a2aaa883c08b00ba47ea82fd05f0e2d0cce05983330d5d0c6618c8d709a9b09c41a944bd818a12f2672c5e71ca90d5e2c58ce4816f12746a64075859a02dc03a80d686430c841ab4087810e024a6ffca8d142a2d6c6ff8b7e9a17342c883410f8bf60c3408753d5880a0f028eacd8d23a94f4e2d581dd0b5d4f4628d858ea79f042c54253cd845e425a6afc03d043e024227ec4fd0a720e1401941db855a41cc6af81db03894f2e09d8f40a79311a45e0471b849631f216ac71b05aa2b52495c2f512551c6e16a871aa78f011c1cc45a9807e16a483853c583aa36ca9e1c2370b294f0611b92fca5c30fa497053bf8ea241fa87ac4ef21e93f067e08ec2a76f13449db53bda23a1094213914d00c20eec2388f3f0be14eee2d286a0a773171c10e8f48a76f41c46ca8fe49c730dac71c4d1981221afc3a69022801b33f42ab86d5001a34623b7c1eb0edd451e8a391a0a76b08547a44e5d8b9e3e722f2c5ed0bca18c472e4de999aa10946f48ea4a7670a94150815491af197c46b4f2b9e564e329d8c46d09c2335c24f53af88f6421a9d6c6410c9a37729d5c3d30ae91bbe01d86eea75307a401c86c8a6eb045c117914e9d730a9c150820c8ec316442c786350a061d824dfc03f0cbe43742c682111d7126c619f8154933b26744d882fd137d440623691009a0f0fa40518f69222d1aee395874f0e621aec3938cfd1a0d4d4611980969eff00e47bf534b88f203c27fbc03b00db014c0368545228934363938ff70ee133e62ab8cf88efb087468687730efa33f46e88d19000241c29a1c04726854c4e10b8b52a1572d4c10b81e921554bc67b88e88a23301441f4803b22314a367938f69221d48fe23b866d09851dc6393872b0ee21d3c26492c8a44f1e2c3ad522588422302908c88704de21ea900c38b0e99353e2708d4ea3e716fc0f990c09e5f014479751eb80ca14cc1d9430788ce066c1838488a24f1824885c413085942ce2818e888d9301447f886c91a3142ae2dd90c0a137135c6cc50098c7648027efc0b701a93ece1b4869e9bdb170c88d44978936125c24e8dec9ddf484484d499383de264a760c5590b9e46da36dc4310db639426c3c5570b6e361a67cc5b719f13a76029912700d938962e58de09c4721cc443827110f536ce1a491ea9b1f11dc25f46058c0a3a726b9c605058a0a62063c0c72011358631d92649a7f107c9a849ef886247cc72849e987a6132c7ef49b9877a101a4dbc3731c711d262ab83f50e9125c631d89ea92d3150c3ec4967a59e1aca4b0d2b916f122fe26784b28f47092c45f461f84960fd437e405587ce1dcc3a0877d0e0633f412587831a32029c13a90d1066a4c4c25780550c3e1e8a4afc3e719fa092c3c18d19014e09d4868861b066a4c4c25780550f45256e02c934492ab0ee469f48a79156229c29f88a4929f047472848dd91a60ba446e494d867202cc35749178a2e3bba481c391085523e64a789210a9e25322bfc57f269523d658280fb1631236e1df80da91af4a3486e488381fe2c6a3cecad118ca085460e47959ac635ca0c8c04503211c6e6b08217156d1c6602180968c7f0fa49ba43dd87ba0f5c01945f588e611bc058435b808640a216ad23f1ac106460fc8190835f27dc0f78ab882f300fc90940e181c20b0c1b580d481c30b0c6d980e1216607e406b40e1857e0b0c76080e102f24bc446d82c313de36cc153837503064bc422b88d682f3038416189ef1b660a9c1ba8183110605e40d784870bf20bec30e863f0f2a1c6414b860f05aa0d6c22b89610a9a25a21adc9ef058636cc153837502f2226216ac3371b1d06be16189ef1b660a9c1ba818311f2240c070ce2511ea0b0c4f78db3054e0dd40be81831c4a129c4778883058627bc6d982a706ea05e49788e25090a06bc4b389b9066e038417d861d05aa1c6c3ce82970be618fa0d7c883090a0b0c4f78db3054e0dd40bc818325e238942fa835b0a9a153c4aa82fb16a607ac0f98c3514c6388c0228297221617a4307891713d21a2c0d749559c4a0b0c91389b68c7f0bec31f435b92be25c419b80e105f618741ad863e910742ac4f78db305860a9c1ba817d030638947d98882924b24944ad8958924b2554491853f124925562a3854d12a93ece43f8457111136ce1618db701a92f26239849e973313446d9498d9732263460280fd17912e6665c8bc301fe2fea4c6c10b020a2e620d7c0f9244a42cc7d9898d13da025c0d7803307ae130a54ccb53021a041454c490388ae240a4c6c2c313191ffe3ff8802a42b019490a47ff8ffa115c3ff4191832207224f6c58113da2a124c3c98716c5442e045808913da16045724aaf955e)))) (q (q (q (ReplayFast.packedGroup 6 0xbf40d1882b0ade20a21bfc82d05fa208a1a9c0c50d1e209215ac7b504de1f62158cb530f6a0bac3e04271818a0ac413886090bfe113a138c19f0562063c06287a9070a0e0c322827085630314018801d004a00bc3e787d108521f3422587ca833f031400e8031004a00bc0cf42718be20f5c01786270c8603d454d402b870a0e040158534833f1a5c349857282ef46fc56b40c5818a0074012827100fa05dc3e882b505621a640cf8353274e203c2a0884486a7031400e802504e201f415890d70f950ac615887dc856b05dc062801d004a09c404087d5070a0dfc1c085350ba20f02158c2b1018a09c4018802f003a00943e7807d0fa211443e642b1818a00740128271010205dc1bf838127a90a2e241871484e330243e4417784e2015c0bb41d7837e11720bbc7d903ae05dc3ee42718fb21f740ebc0c50a9e1ec20cec03f1df905de0628177033a067e300801d004a147a0cec9cd1812102a0bbc177018a00c400e81cb07b216340cf819d056230c20cec0c5056905de0628031003a072c1ec858d033a0b9c0cf827105961a1c34d81d7048602640bb828b056b1ec43de81a10fa50a2e1ec858d05160ac622687e085170f5c2618025006200740178c590fc61f3c25687ac83af0314018801d03960f642c6819f1a5a075c22a419d818a067c1ec828b0b2246644e2853d03ae10340ce8c310d3609c2145c7e107b2149c29e91450b1a1034062819f070a0e0c1c086850d3609c45a9828b056217c42f9802b0a6a213c15a88111576204a15ac2b512ea20ba15ac61b056a0cd46a6871f0e421e7c3a38fa90c7a16642b6884880570f6400e802b004a00bc1c093d309fa16aa158c19f07b20f5c00e84570c650a2e40a882b10aa20c415885fb0c360cd41a987230e421c243a3828b0c7a06842b29291109509c63d887d904e21f1229ec0c52389149e0628031003a072c3008025238a102c604851f85a201f222ec38506fe149a22bc3150132090222ac7b503472db44e78915203d031606283850702068c28f87d90fba150c7fb41a3818a068c3ec87d30a7a1f52226c7d30ada1f62221c24b18c503161c0838313ae031420284eb09ca110c34c87dd06fe20dc226842b1069111e15282ab041903162b884470d060312227c83f089e116c22c8846889f1fac22b87ec888f111c6a584550fd2113c3f3445588aa113c229883c88ab210422c883a888f111c22a884108ba210a223c7eb0fda11443f440c587ae0e0c1c08443088e0314261457193ae15c4204445588aa114c423444f889e112c3f546838d062096018801d004a00bc2b9c7a50f9d15c603d8c088a3f0f641c2837f228a18040dc85910a3d075e0eb8825239a20820ebc5730ae215bc426419f833e2b0c1bf838103ae4a6c4e641d787020e140cf81d70faa2b0c3ec81ff0a8614f43ee91450fa52b0e1bf801d0bb2177413d89cd0f6a34b40ff885301b61f4c95c8ac2833f0dfc00e802507021ec49d787dd0a9e1f642ee819ea75f0dfc00e80250702067c3d8837f003a00941c085dd0fb2102c1e3807d05a2180492bc54b0fa545161c2837f22892716300925688af115c4e250f5824243d29b5c109279d26de2e989b6a1c308c4870510189c2440297ac0610761467e01f838c9d370efc9e34cd787de3a6a001c0ff000521469b584309017138466b4809807a467a0d1c3850702075a0cec19d1022202c0d18808909f2154428853d109d4bce37086fa85830b0414c44298c120dfc1c184288a4f183c2935291870a0dfc3008526a4af0e141bf851ea3b70cf494851cd8ada2072429d2f516f115ce425857310a547161bf801d004a0e040cfd1b923990676979819d033e20a238dc71b18bd2aee29e8541102918863108ddc927f24fc5718ad904262aea4ebc37f0702275a8a2c6010a49411e300858c9db304ec76c4ff783ae1f523d2c38307021f7422e84510f4a411c3e6464b8c960b5a6c7c5c7010d360e6bd879290330bac174881895573aac3a5499993323ed2542c5b50a0645ea4ebc3c10f9127361bf91cc939707cc36449c9823a026241fc83d107e27161c1838108ba11443f390471075252e02384751c664d4c1cc494592960ba41808944937b022c2398d20935f363c0a58d82933b08b42ed859092fb1e347b490428cef19dc79c4625828a476a2c2c4452692111a170c51b05c201141e589af133a161c2c5858527ae19540e181bd0092005c826840d09e22604097897d0c4a35624d7c51b05c201141e3499d8d2e161c206899c8c4b18949d7499d85c2011428d83ca85c3161c0de82e10d222a124cdc0f913da11ec7694981a38a2aac083810b151925f617993c48bc34f4c38685aa8a733fdc3ac42e1a7ae070c28d858b0b0e10ac2f086930caa0b842038b670a72495c5b94539933626bc17e89bc85c3161c2f0865505c21a4c28d93d70856070c0228049006a162c281897d071a1cc43958dd10e9e14e45b48a15151a267426884dd19c23e5c5c58b2513da19445c745398842266c4d789c9138a27344de85c9099a0cd417e853892fb2dd45b184d71339178628d93d7085606f42c3897d0a56101c9ec89cb130210ac5ba85e109ae27542a789d6930301149eb8035002e140c1c687270e561ccc3a78421142a3e5c8a29023171e2dfc5c589811a4211dc84353d988564f645b949cb9396) (ReplayFast.packedGroup 6 0x154c13c82730a5e17dc159828d06621c14357805b08720cba470cc1d1eb6293242acd2318ad213e0f590c2909b172445445ff8c7a17fc63342b98b86142403981eb04f200142a982b91a15212e02c8f9119d631548c1850d0fda487c2da8d0d19cd21268c1921f10911fae28687ea909301647c883e326fe460c28687ed1956115c657484789b62cf459885c30a0e1f522b0c3e3163215847b091af143115862b091b11e8a170c6564561870e158453a46838a0e1a0a422c5c710891f4688c87d0905344c43a5873307c620a22b5c4d7084215aa422c3e31ddd210e31d92731c1121062e98f94907f0d3479c483d88f23b9a41dcaab231120de7378b42906b335c644456198ee31947d08a4c88ef11dc2b083e090631f5469f92fe905f2dec7bd8a1a905b026c5a7482b8136322a414cea71f71209601d91ac8fab18ec9d587d4904739bc5b148219e362a3a40ec1331625204e04487211025206e2ac8e88903330843908c1e902b202c8b2481389ba3dec9c98a4102664baa408cf691b9d203e7e78a1a90173da471e47ed87c601048bd47eb808245cc81f47e9844218ec0858be08f9f143c3e747e7845e045c38c47e3a3fe32223f0d1e718ed1f7608b8e508fb3158c1f047d58c7637223e9c66f19ae0f6c06184c3086604c47dd8d7b1e4d1f4678c8d1522ce1ac23e7d189008245ca3e6c6230f811f2e78d8c788f93145c88547b98f722cca3e2cc5712fa30b23e0cd1d07c11ef62b48bb88f73345452347b5821603fc51047b189aa47945d447ad8b9246ea324c5cf0c911ea602381ff07b10a46114829085170a2c2ba43d9845a3a0c28d84251ee2164c32383d88f4b08a49474649846219247ce479f89a236623bbc4d72741007600e91068edf007474a4075803a01d205fc01d017d031e00e80c68e8f00747ef43ad803a0eb2391c01d1dad1c8600e8fda836700740d94623803a188a38ac01d1f351c2600e8ee88de3007468b469b803a33c21f0c01d07c106ae00e81aa80670074019469988de11c484391a08d2b197c343468f9b2a4ca2343c3e30d0e08447a58d811b3623842da841f099246ca343c38b0e9a1d6496485b5099243ba342cf8b1da51a0e21083888cfb08f42c746678a1a087c0ce464f95362e6a322c3e323ed18f62e18cf68c4f14246c346218b824dda30dc4d70921186612385b51f3d128608c80af1da901ce2e1910f0a1201ca1e8c80b0941069e1f18d250a1e010468685b522f5004600883d10de2069a2ffc5550b65166626b8df5227915ce3c5874a8adf15642b7457188423eda2b7c5cb19ad112e28481eb08950b8e31882e28a9b01043b7453d8842135c7e14429822e10a229ac41b210d149e029846d1b96138406181310866028c6bd8fba8a3f08bc814406d8e961d3c39986b500d913f6237842520cd12b62368f8689070844995445d8a36165222bc5b51a1911567aa9130889f33f4051832381660c8a226c5bd2235112e2be8005060209e2214c46916010f660e481c7032618442f842c18c220b021b7c4c90bb2194c288851719aa127c2128f0906de3dc42c88211094603e426e809309a22c9c35f874d06e61a8c3358f9719210dbe983836f0cda185c34e41658ca643bc10891c311c20f6c85941639cae38ca0b0c16302ca05840ae890887af183470043c1a596428c8a58e9b22ae355c810438596b610845aa430d9ed24a1a184c30d061222ea1c1c3e320810e0647d854d11fd0dfe8a58ce51d350d5e1f790ad1e4e340c09c90e486a74eec3534335848e402a192c3b907624cfc1d7432386724392190c5c31b590c5e8528cd285d30dac35342c5806e3a7215ac295184e0ac610d8c32852b088498942718e36340a134c1091db1075e2108b3883ab1d2c3ac41b788023d8c5d541a383aa16b20cfc19f195a16fc675419f8b8a16dc65740c5854a37c2018c2570b5900be5e28b668057045c98a40259e521ddc8eb401d8056009400e80c50d2a25a2015c01d018a1a443ee4025803a031433f869500561f5200ec0c5003a190c3278ddc803b031400e81a30062009401787cf036e067c34787a4833f00c4017801d004a1f3c6968099018a10340cf87bd06460c8403e89cc833f067c3e287d9018a00746968099064a09a43d285ff03ad09a6062801d1a5a0264192826905d20ad45b341d7833e1f14062838507062d4c2f882e90c4e1f020dbc19f0f8a031400e81a31a5a026419282611f1a3c4441290e70cfa17fc34787bd0fc63a2c330840d0fb20cd43e08619036d068e0cf80c5070a0e0c0d182610f8a20942ff868f0cfa10343ec87e3066a17c49d686450c32189c3e081b70f7a0b1414a82b1051209c40eb87d2856307fc4e64271818a209434787d90a961ec20dbc2e9036e2d9c5b6871f0b72199a0d1c19f0f8a0d4c2068271018a068c19282b116a62d9c3ec82b58b8e4eb45b642b1818a09c40d1835305624eb406283250f821f643138e8b06ae17fc3e985490fb909a606287c10fb20c5c13487b8856303149d683530fb203140d182e90f7a0c840eb92570f61068e1a980c5070a0e0c15a8645275a068c3058e8b0561068e1a982b5070603141c2864516a64eb4018801d10320dfc2ff89c51d1607340d1881a86ff0ad41c1819f018a0e143228b53275a00c400e86a50c42181c0e6837f034620842a4881c8347)) (q (ReplayFast.packedGroup 6 0xa3400284ab906e01ca225c00511f601cc088914f0422443c3a587330e9a36442e18b430c7615e450485550de244845a642b1852a0ac21aac467099a1dd4842427189aa41fa02dc1111ca100160ea80051632016c1aa82710956149c2d98705089516ce3e28849193a346c6664527800a016c1aa8b1904e212ac02c81d50e461f8a255c84b199509c602c8f9104e212ac4178fcf172912ae13883e31ec21d3439480591f2247fc0ea84ab1efe460c5bc87231f9e299a138c3e31ec21d2c67e874d0e5201647c88527167e460c138452787c63d843a6872900b23e448ff81d50956460c293872318f1149e2938ca0895701648ff82b303a90d5602d8355095616cc2ff8705971e429432245ff86aa16cc5ad8d1b171d16ce1aa81d50b6617fc3918b8a8bff016c1aa8b8c8b6700149be8b1889570d5459c444b80b247fc7c88c530e46315a1aac05b000a2c6402c81d507c6341c7b091ff1f221d2c399903506aa3dfc22584ab101e2e52255cb19026210cc1aa8f7f09563f3c3918a16895720f45c8444b80b23e445a88b190ea20d54380844b16be1c8c5ae444b809617240f590c3168600ac5a7435580b23e44159cb3f167a1c8c59d405b800a2c642e182b300b60d543f08b3886ab170c887874d1b221d740ea84db089612ac3e785090faa0d52255d10f0e9a36443ae8565140e2ccc3f38846889701642e183830a563e7c123910f0e9a36447c891ff165a1f3c63c8c7d0b66155431e821718bd016e0028b1900b62d2c0ea9375221e1d346c8875d051a2d0a02dc00500b6001402c910f0e9a364458c91ff03aa3074225821716b5112e31e85550de2322202dd10f0e9a36443ae8059163247fc0ea828d00b6045c5a98b6b0de2305480d85550c79016e58c80591f22112c611805b16c1112e8a78211221e1d346c880590b860e0c295853b08663e7c123928d026247fc0ea844b00b617fa225c83d16750ace002910f0e9a36443ae8b1903aa0f8c0338f5b24322384599828d0fba2cc2002c05903aa04440028ec51f2212ac5ca81d50222001476284ab08962cf48c1872b0e9e0aca255c1d5022201b6887874d0e5201b48c18b2c889704447288ec516f10d5652387e718d501b67288b44800b2d0403680590b860e0c297853b221e1d44380874d0dd636447cf928d067202d40ac8b2d042e07ac284844b04f200141578d0906a9069e5aa81a7243e3492036c06d09561c147c98b60902b47c466944ab80da07544a48a4300b21884529406d902a1c145af81d50e462cbc02c83e30072348c0f7911b204a1ac4036873307f640d42558c668e0b1724382481583aa252450445279fd61d343948c210633460c63d42b3971a44c43288b9083ab2c1440a83191632047c6ed82b307c6371c6a2809d006a084450481d5169a138c7d78da30a4e389c20f86351b221ca49328f1916f507560ea8b448a7337bc7d742b3969e0acc119843105663f3c1198829063238f43668cfd0d6a1cdc3a590af26562dec29c8a1a85670acc5a049698a1a46b2483cb55165e01048c8850d16c246b43908b5c91ff00ec4c9482986320acc58c8b411eee2d3a02dc3e30b8e0ff43a587330ea21ab4380874d0dd6085c02d43c383e620a2159c3e30786171c1fe874b19fa0acc5828e3d16310f0e1e182b320922c623dcc90708610f0e1e187b907860acc58c83190b9223fc5158bad03d6373c3a8870121862db448ac1231d9123fe1598b190632022402c8d1b06622c443908b148f73026c589455197864dfc5d143c38566154458c42b3863235141e182b31f422d1236dc3e30b8e0ff43a786b51f421ee2159c3c30aca0c646ed82b28acf159c50743c38632351418c8ddb078628647a28c7a8787098418c8ddb023e3b1c10483f707420f141f18db5141e4dfc5034319969601ce1e183190db60c641e188ff169e10c41088f8d009642545a18b2d0c7601ca47fc3c3046610c418cc319168923ee08e82349057170c2de8cb485270a8414943c396823fac68d8b050e961ccc7eb852b19fa340c12380590e9a0f8c1bc8f470aaa2d442d983c2905307ac5034811929e44da2b9c57322610ae659682170571202e9688b128e0b446c59643c3960a3a3c5a6431986322c641e18705161e38f409986cd19fa4a3435a87370e9614e4322470587860c6458c83e3161e2d6c40590ea87870c6458c856916090c665a58b05241e0f0c3828049102208ac7338a0903fe0e1c1fb83a100b246e40118dfd038a183c18c82890c3209fa408c3c316820de423483e30b8e1d643a6875d0e5215ac7a34705965a0f8c0209078834f2cbc5b081a716b9159e7d18a0a8787159c41583c28acf0f0c04d8b13211e2db496b870487872d2c90783a10ace19141c3842b07ee0f0c0218fcf212a4b5c5b68705273e2eb2382c469020a16621e1c387078610844714645971a3f3c50a4567968219145a58567273e2cf22b3c97d0acd19165a5864510522cea2b3c56f16a1075601d805306f2487c8178f37071a33f42b381d48d5f155438a45f78e0213549df42b987c6171c1fe87510d5a1c043a686eb1b22112c15c45519c7a172440843319dba135467e874b20fd0ace5288a1d00b2171c3ac874b19fa1ccc7938e8f206a04c452784331c410a3626d828c80b7142402d428d8b8620c202dc5c907c607ac83b8551000a) (ReplayFast.packedGroup 6 0x1ae43638eb5043e1dd47be83eb0872114c8128d030672074c37b86fb0dea1c3c370871f02860a7406f8013057902ae1f18775007a02ac7ab9399227a48dc3a6874b0d7e33f439993291a063c9c7eb9035016a0ce4297831984a24bcc0a140ab884602ac18c8435246e173c2ac8834886b4e64646431981560f8c3ba8c6481570c6421185b1015615642e791b7246e10d410f906116d510d601e83e306af36640f6c5cf06de206a055c3e30eea00f41bc85fd163201649cc8edb0a4e45943a6874b0ea61afc67e8733011e340c79390ad1fae40d419c815b02ba14bc21a825106ae1bdc0f686150d5202ac00944578bb2115c87045fd8bfa16d42de86ad0422194c27791c91ee61642356d237007a0f8c6cc86af192117f61f1803d0eb23d243a686bf011e03e4108937a8b630f8c3ba8b4086e31094784866b0d3a1a8c1b886168aa716f45b044579ee2235a211c3cf1916115c1e784230b6a154c02c8a510b622c648ff91650e9633f479381311b96323a2d8c3cf007a16c4108821f16da04841b39179050a07ec12a8cfb1ad516c61f180911b321af42648cfd0e66340c7938fd7048e04c429585b08aa716f41e78b948847115c18c838707c61dd401e83cf0eb23d243a687510e961d3c3a98211043e1afc3568cfd0e661d0c5b6808f0db6165c805853b1e4e3f5c1238339016a14bc12886f70e3a1c3c0f687c51632057c0ad815d086a185423186a90aa617f421147c586ce174c14246db8eb20f3c3a5873325b5115e1f18775079e31a218cc03d0632115c2da86db0f8a1f848c187311ba202442418559243e20d23f0c5590fc248dc66b8cc88fc315648db8b63007a0f8c10f8d5f1b321af42649237220631e23e2c5bd07c631f48c1872b0e9e0fec2648c8d0b6a0f8c0b246db88ae16f418c83e30eea00f41d086db0fc2460c3988dd11abe2d4c34a87c48fc31fac64e874d1d2e4caa36dccaf0ad6328a22bc3190eb21d2c22b86db0ab2173c75546db8eb21d343949183273231f222bc7590e9a1ca48c183e30eea317a18cc457257200f41e783e30eea0c642da85bd0fc61f8436d80908fc30f8c35e86c10d7e1ccc395874d23060fec26489f10fc10c661e787590e9a1ca418c445787c61dd41e78ca12322460c286921f0fc61fb422b8cb08fd7327465190230ca64ec464f47e3996a4ae466947e1a206333a159c2b316051f562e5905c8fa33d8c58c47cfa1c22daa3e2c84919391dd601e85c927691dc68a384a48e33043460e470584623f2a36dc00510a51abe1b792f11ea516c62d88e431c6e392a33ec47321e918f61118b788bff13bc91145b3800a2a022b5c6530d0d159e26481648ac3156433e452787c640f2255c4db021246721e8c75d239d0c5e01b93b885af1c8c5d241d58ab238920d3d13f1d8504de8658c3280db0f8c10e8d8e800b001409b806d0092069a036c06d062e149c76480591f22286c02c8f910076264c59f406d862e001429383d103aa11cc58c806d026e3b24255805923fe1584117851f0ace00d416b899323061dc453b45618a4e0f4458c831700b247fc0ea8137000a3b24255806d271e0b5c020899314310c5e00281370956149c03681d508e63b242b0856b0d9a3c9c09880f100324d4460b831714d115ae39b90af16f515862b0822f16f2159e32f8e5c8ac34e3c5bc4527800a04640ea43d1826e001425581d50663371c00c8fcd08e639820d3c22b219a075209bc1a7000a075408c81371d8e02242558331120e2c62198c13703aa001408c84731d79069e00281d5023204dc76381a70956346c61191f118f9069e255813703aa001439181191d8e159402c8473034e0cc415ccebd1631069e002808918f247c440c4137969e0e9c00281d5023211cc1d0813709c20f4209bc005034e376c58c805923fe2d7400281a71bb62c6402c91ff03aa046409b90cf08e60f8c2e383fd0e9633f439980a3206a04c421980f30f1e131c5a64137800a069c6ed8b19026e0ae42938c310fd63282293c0591a360cc4293881518b5149e16b91f118f50b5e0028c591026310a15cc137000a069c6ed8b1903aa0464021809700b2022415c84dd1e3632c416b8cb510564e1c6fc42b9800a069c09b8ddb03aa010c58c80591a360cc46498119012e022411f8c8f0e2a37bc2af82b885af1c546f7855f047e0ae61cf8eff05ad04de00281a71bb60164887874d1b222c648ff81d50232010c04b8211011204dc5978b5d0d5e18f209bc1a7000a376c02c85c3070614bc58c928d026e402c19c82b8834f00140ea811913a212ac0d383e3167a2de450c8b5f1a2a1f447bc41a78956159c36d8b2f16aa40040d344ab800a4d540ea43a780b22d043108b50851b48dc5a640738222399a002cb4b000a01241d3828d07c601cc2558b191ec21d2c67e8733254242bc5a78b510e462d32255c073129212aa146c28d000a149c58c910f00e61d34394868307c6317c71f88228a4f0014255828d00e62d1408887190422423c1f18b430c762d042e383fd0e9a1d746c887290af20f4c2b544ab800a3e3429384ab051a001404d856118f5149e002807302223b1c255828d16f2483c50c44ab851a2d045a288451411112e05780f6851b0a344168004851b00142258527221e1d343ae8b191b220a34255452792920752225c44b221e1d343ae8b191b22))) (q (q (ReplayFast.packedGroup 6 0x1e632880790422454c80a86c10e560fa48c18d9b09a2314a0a2ca810db603240a2893f07d2065c0fdcc3f0eea32720cbd13f0122024c01e810d186505163288079042248f404886bf0e9a44f48118cc880f3022c2e785fd00c23db40fd877f028a02b42c39195032e0b7c0898033239201e432690a10a6249821cfc5cf046217f48bc87d521e20e7a37bc3e926fd1bd61f487768db7014c5a340c98db60322370c03d042a172493446db808e037a1b8c21924d1037e21a85cb01be13bc329851706e20e62064c6b901911b1e8f582079aae408410382a508891ae68a6911d077601841d885110d5f148c1eb40c98192014c5be40c980a6032463f468f8d1e44f2064c0c90c32014c60c83e9007a426c0298679842a318230cc05315990a3e1dd8e651c5247ac68740c98192014c33c8b7c8193186439185cf0ab2011c147801f15ca1ab411886490e0a39b40648e7c8d5b04b44f687a6851f15647528f2b051d186602986790c321a562ac90e08d0f087c84d461b820a15ca30cca89166a2d946af86bf0e9a408c5c0436184aa19c41b089888bfb09541af828483bb13a40ee419d886a4cac2818211033907762ac85cb1bc219bc28281dd26b6095a21ec5591e5a0f821cfc36704623e6432a919504a7465c8e540c98a22094c12a855908c6009c00f8d2b1e1233ec0a5843d01910a3e23a828f073d16ce286819c8b63172c32a8e388b0f16547c58f4c81ef0f8c07b456f807a2fac7c08c848ad71af480a8095007a30f22a3c1250f4d151601e8b368a8719ac34e453b827635d2297c101161914ae281843489ff08f499540d9888e03620a6c14d1bc9118e23b87c087c71e3c79c43d18ab2172c2c7430789960c1a1d3c13b21190e968ca8382874311fc27f841b00650e0e2f5847f0bd214921a5c06b03d627d21a1c12b1e750c4e9b485ac853f11ec14ec28d20a60a3e831858c851b022c78583e084c7414c893858c84a3249c49185491251074e45488a50a9222aa0c8c8ad113a0bd444f415f949607cc0f78c2a80d707cc0d74053800a2d22009c2a70e1a0d2a002c15f000a014c035927a800b00140e9815f00a60f8c03583fb099200141fe85b50fa617f2002c191000a004c1fb930883a7057c7c98b9483a3146c2d840538b66014c1f186bd0d821afc39986b50e9a0e946e0854507f901ae2d98dc5006e014c3a5874f19fa1ad46818f271b8201ac13181d101660ce415d829f1f261be41284191968a16cc1f192410ad5057e0028a08810f0dcc7b6818b031e4b1c142406d8b922962002c05900da021c0af8013000a16cc2e1928d273214ec098843303222c642d98b43051a04347108b4a8323041c8e38d6f23fe1d54716854316d5021e043806d80b2074c009819100d9021e00285b307c6170c93a808683a72c6400280590b860e0c295900b048e10049cc806d16a221045a6419183fe08a48bc86191b71057e2d9800500da040e1478b4480db2d04002910f00da057c3a58cfd0e663c9c09890350866040c5a58e210519040e2d98103074e0a343288b0482bf16cc002821d0b8e01b407c81910026011458c810903a61d343a8874b0e9e36443808cfd0e661d0c793815f02ba056c13c8b4b1c5a3f5c2a38463083e0e7c28185150afa33548b441d3800a171c6e7406d9682001403685b283232d141f180050b6600fc9dc8b40800b4e642978b4f00260fdc1d0856f03a6001407c801303fe15bc116851b1bfa06447508e7b008a16cc3578b191d522b9403e8db906ce45e467d83431b6616d4077832b03161d6431a84c90e9a2e3c1e88b14800b004c2b783f70742074c009822d03fe15bc9968193008a39ec1d0820f1de23a0c308851b1d42001414e8b18800b015c2d9800507c605644c289250b6a04bc09383130eb249840988fbc8adf1ab430d856f16f6004c11681ff008a16cc1fb83a10d2a1a1c32c91b9004637f40e285871ae24222356c61b0ade004c11681ff008a16cc1fb83a10d5e2c645bd91b90046004c0ff80450b66462c2da8f6c8adf15bc35680128adf004c2d987991632042402c91ff0ade2e2a30dc61b0b6626645bd461b8026186c356c22d2655186e00987990b6626645ba8b190b9e156441d45fda46e2e42297c5fd169e2d44009851b086a14bc2d9861b16a61ab40868101177e48dc3918caa8d5b186c6328559002616cc35685b527a2084489f80928d5b156400985b307c6021c10885cb27a1186e29780050d5a27b4391828c8a5f1564009851b008a08dc29793d10b2639b42da87590e9633f47938131002618d4741841f0b6610b420984150c3603e40788b0502062d2a30dc7590e9a1d7430d8b4a8d5f04245c746ad80260f8c2d985590b964f4410885c9010d1aa610c8c708c2b086463645fd968a15ae2fe8b4f0ad616ca2fecb45257a16ca2d8c65f2785150e236808b0e1237bc833452f846e4a9a293c479271914162ac85cb0b5510e631c85050ae910d62e5881a884738b4026839f241a3dba06fc5cb01bd0fae28384211ffd0cd6234922a857b1094741429d802608b475481ff22f236e42da833483a71ea47154143803240ea06fc653103613bc06f4013802616ca06fc5170a220e4483740b58422024a055c7d1173d004e59680ab03de38641f18ed10d621ccc1d285430a5e1ad43a783fb1f76014c01e837919fa) (ReplayFast.packedGroup 6 0x31aa0eecbcb0bee149a0d2c559011241349de872100864d1c4de8fcf193e2d4c0ee8bb882a7049499d8152832f156482683a50b26188c064415380f21b6c0928197033a1564044904d08ca3f3c0d2898d07d207ec3a687510e961b643808cfd04e2149c099815301c5149e2e48ba5109e2f0a138c7bd193907ee88b913919390696092872300f21b6c0cb819d1f9e07ec3a986e9034a30fc6208c330a4e309a0d2c1251f9e01e436d819d032e156404481a5209907ee88b8cc904e232720d2c723235206943a8874b0e0233f439f836116d607ec64f436187d2119409d9007096a091c33185cb1e71069689e907f193906760448043034a06720cbd33b0112010c7e78197034a30145ed8bf317f6172410981eb227a1d443808273048e07520d2c3bb0cd1065e0cb8b011f9e0674602898d17e6301c3c585c9247506762ac8089209a3f3c030911d0776104c36383b0832f1564044904d17ce3c2c8a64125834a04940cb8d4f032e049436d81a5137a122c2ac836105ae151c07d819c8a8f0fa45d18bab020e04ec7de9038891701e458c43618b9626fa16bc3e90a1a4cac3299380832f049403c8aa9032e2ada0a9c0091ec5049636d81a5137a054c16b8125079a0fa41b08ec1168217243708ba5026603ec7de8dce86c34bbc35583610126041c61943cd8db626f403c872107ae35bc2a341258db6069416b8153024a0fa44de85b10eea0f347608c9f1772274c24545b187d231045d2813b091740e407d8fbc879b26f43558361807a357c987808e824b01e436d81a5137a0f5c6b7812485af1b6c0d282d715961c841dd87c685af01e436d81a5137a05440a982d7137a0d841e68a9d01fa2b8a1e6c061223a0eec9de842507623484677880702b61f921b0c9bd024a2a7457681dd15c504964de93bd024a34820a9c3e9079a069439083610db626f403c8b0102a62f6c1eb812502022f620a9c3610db606944de807916021dd424581530b61122e03c848a8b631c844de8be7024b0eec09287fa879b01e458b83610db606944de807916020fa43ba83cd02022c74245cec107ae2fca1e6c3e90eea00f404786bd0d7e1e2c3a68c0717f240c41b7914c86c301e453e42078b621b6a0d2c1a5040e0d840cb8b3886c3136c1e6939f14fd0d0e0208968840f081c1eb8c77034a081c1eb834307d248f47ab4343840e0b5e1eb8a86840f06941f486db00f2081c16b834319722bac61f821f06c10b5e36d8207034a01e41a1848b07d23d5c2b4803d05ad122e03c86db040e2a1c1a1c5590685081e24581a507d21b6c03c84f32352081c2d88cb90dea30fa103c20715d5122e36d85fd034a0fa424581090b62310489e813b1f7917f60d283e92486122e0d286db00f213cc26d83e9227a1d343a587530eba1cfc374820715c62bb4085813b026e39e2103c3bb107219e20d2c3e900f2081c24581a50bfa2f74020937f1ce62fdc39585cf0e9e0fec1b486550cde132435141a58bfa2f745ff81a5156117f69cf85fc891701e42458be707af1b6c030911d229a0eec28883b123d60f5c3248e651a1e38a2245c6db040e0fa403c855909161a1c37c8c048d0f01e436d848b0ab21a1c5ec8bdb0b0e04348a683bb02561fec7954687891600f437d868717f51bee2ac86f9808e0eec9a48669152a04ac3d3448b8ab22ab41a1d14d0776161c1a18f2a840f01e4103848b17ba4e94607448b840e01e424585fda2a62a9a245d39f040f122c03c86db17ce018488e914d077614441d891eb08220f5c3248206891701e436d85590bfa2f745538bdf17b21334086848b17b648b47da448b88ce44742c3841f1602489c24546f5807a087c6cc46798ab244748a687c91d4917f603c85fd17ca01049cf8ab11ce635f46af4601a10639ca2fec6db00f22f9c2d8c061223a0eec1d88d571cc9161e146914c8a4f136c1d3416f86a205ba282c041203239ca27fc08b19b2149c66144c58a1a45ea1d0c05316ad0e7e33c8acc86c300f481e42a5808600aa0fdc5c9109d07860f593ca83bb03f43c58996832f1374954413782da22fa03cc07900863b246ed89491f9e022436d86b90ab24134030813708ea13a40ea866f03ba3f4428281751eb2131209bc5cb0ab241341d2858d0c8203261d0847f082e485203cc6db00c2032409b819700f10696286821f181901e603c8b670db604dc4de80c916e62a2c29791d10b662cda09bc13700f203240d2839f159e2cdc75d8b58826f01e40648136834b032403c8b72826f2a2c5b991d116ce2e5c0d28b8680f31b6c03c8061019204dc0cbc65f0242463c4de84350b9613bc1b589130d461a9c29282d10ce230dc87f8188826f01e427f80c90db601e40cb89bd026d065e2e780610ab21c8477d8027002e00a40cb80cf0297052c72d419795ca1dfc94a8d2b03c104de2e7843509de194c1b981370d4e0a940a2c6010c2d04de2e7843509de194c1b983610d4e055c30082d11c9501e603c8a81019204dc1cf9153007e0fa40a28c2d0f3a1eb20a2c3e926fe39cc395874f0b62408c6554137950201e4064839f07d207ec09b8c17042a317a09bc6f5182d01e654080c900f204dc8a985811d96143459c413798ee0fa497784d7206236643a6803d0d7e04da03cc0c90db62a040a2865100f2454c0cb83e90f5a366c2688caa832f317461682191869)) (q (ReplayFast.packedGroup 6 0x1564390846d03ca07ec013801f21be291c28b8511034e191c90341359d82299c95f83e906ad01ae035805304162a22035c8ff00d600bc105813481bf10d428b851101be335400b8d20826b0f944de803903de0d0c25489bd086a145c2888cd51a42005c06f815106361eac09a8ab286874e4454e406b841600bc00483a7041201ac3d78342874f173c0f783e900a200e47f886b119fa029412381fb151d0d862e4931c86871c84547431f84221e7a105c02f0906082a18ec72107961f1a105c1ef04150abe157821118ba437454292a6855f0f948dd8d9b0b6a159a105c52b041509c6784843484171bb474c41fb83ca1c8400f802708da156479c85ad0cea14c40d386590a2e18341e5849f09760ec20f2c7210052007c01385590b1a19643239333034f11b42f8843b0762107421283ca805f00bc59641379b321d2c3a7821119fa1ad4952402f801200bc526802f150200f409b855903de014488d8ff11d3216d4358821119fa4c8c12385ad0a661e74004820a805f2a04004802f034e07ec1f4877503ca296a134c1eb0b92081e2e588a8834f00bc540803d0012173c1038601099a0fa42ac803d226236643a682110d7e4ca450181a7148d081e52781e589ae00f4818874d0d7e4ca43918a02834f0a342c7402f950200242cb81ef03ca08241f480511dee3e140178e99034e31742428655115907962e781ef150200f409b80090ab201447f88e990d62084467e9323048e16b4299820a834f0fa401e81a7007a0fa4028904520621d343a5874f0d7e33f435a9329014602947f880b30672079418c41fb87ca1dd452141dd83de00e41f491231fe106de00489f2834f08546cc41378012014c09b81b71d861b0435a81a71fe629aa0dbcaef13fa065e1f48fd51eaa3fca09bc05318fe00240298a89026e00f40cb805303de362477b419780a61a3c5124137826e065c02981b700a614347658109163238bc3288a6c832f014c0cb81b79c5e29aa0cbc03d0c0104de0298559026e065c3788ca6832f014c27f85590e4629b40f78ef7021a1f3a09bc053026e295c0a98ca4826f014c09b8196833b014413441978ab229ac02881ef1d32087c8708cbc82a70144017413780a644c43a786b5149201e60288d22805f11546914009801201e4021802f268e2d9c24586db137a2ecc07e86db001200bc4de848b00f202245d98d2108ca010c9a380890e423f3c5b38c8702660fcc07184d323be318a03cc48b0db600bc4de800900f204dc0a980f9155e197c0ce8f3d137a2abc7608151032d06765d380fb157d065e4de819701f63aec5de4197937a2a8457b8add0a1a04cc0f588950f5622346908d531132134c449888f092601ec448845b10b1054e09b802f0012054c59b872109022a2c0cb82e71d82197c5a087a70fbe08543d9831f062a0c743dd87bf0f860abc2fd861d0f35065e8e885b282a704dc24586db005e26f40048153174e2afc9c48c5082a7065c09bc13709161b6c01789bd001201e45578ec1051e2f1c07d8ae8826f04dc0048c75001200bc24583cd151504de0048137040e30f209bc6db005e26f400481371d820a3c5e38ae9198e326c3c582150ad504de36d802f137a00245b38207178e2ba4663821f0f1615aa017c02f00122e1a017c153008604dc245800900f2067401781b700062e9a017c0f9262a00ba0dbc13700821b6c2ac8153011241342328f33091506760a98fcf026e122c00482a50e462d9c085819d1856314409d84cf1b0a1b943ae9132833b122c0048153054a2d9c08586db0ab2022482684651e6a04da0a9c137001201e40a98c4f15ea460c3988dd10add054e09b848b0012054c0ce8df3157d054e0048152833b04dc0cbc50d1d960024545415382122a2a09bc0090db604dc0ce8b72826f002409b8b7307ae1b6c88e806107760ec4208914d00f22a6c09581531aae1e9c48b41539cca1b6a09bc0090ab21b6c2c38b72824b1b0c69386e70d7a1cfc084813b07e604dc8da40e38dca1b8c36c8cfd1fc100260a986db01c626f409280890e42010c9a383e90012156482684651f9e065c2e4937f21d61d2c67e81b700020696295917a832f0fa45a98197178230bc09980fd23061c9c67e86d71fc1065e81c874d0e961ca48c18ba101fa1e2a0a9c07901c60494044872100123f3c1f4815317ae4e945fc40e381c60fa400486db024a010c7e780610b2e06940cb84a903ba4dfc59c83e926fe15942b482b283bb0fa40fd84dd0a0a30b20cbc3e9070e02240ee937f21d61d4c37482710476065a138c27118a61ec461a427187d2136c2b48551074e2eaa0eec1dd03f715a488b91ef1741069607183e900121b6c2ac8125011241342328fcf054a1c8c0d2937f21d61d2c67e873f03f6314c26a836083f7002407183e9024a3f3c36d85590112413423282a50e460694875874b26fe03742b285970566038c26d873f19fa049436d855901120d8482641a596a606940eeccab068630b20d2d11702163c7a071c3e900121b6c2ac8125011241342328fcf00f2038c580815317ee2f5c02088830a79038e00483e9024a3f3c03c872301c6054e9bf8b1681c72fdc5eb932117f1002636d8559024a0224826807902a64ef45f38559011241349de872100864d1c4de83e908ca06940ee813322721d343a586d919fa3d8c00480e301fa) (ReplayFast.packedGroup 6 0x16540958a9b1cf605440d381fd1aee21c4073853b16d5069e0958a9b038e18143058da91732069a035c009045a01aa00dc723003503de2e7814700c606da00dc009003603dc03181e483ab07548184063845a173c15080631aee06ec2ca41e58b9e06540dbc22d0b2a3e2c15f81b7051103de00d85cf00124abc05681470a3211f407b80090036051c056808b03ca07b60fe8edf0d35079600485cf003608b47b641d58e9a1d2c35f8cfd20260004028808f13f1051e05685cf045a16547c581c7036e03de12a814701ed06de8398ddf0c4902b62e7822d003200b405680af038a073484381fd20e634ac33b401b8b9e0024097801b032a0696116859502a635dc0fe8ea0832b08b428c81bb1ae20a220a9c6850b29006e09789810036039e004822d10ea01ac43b830b05e2222c6ef887880c7173c12a81948037022c004822d1cf6173c5b5806301ce054c03081ff034a18140d9848f05863a8400d41b3825e26040d3c42b09e625444a9845b1211069600481ff0116156411692af038e14640d0c47d2099065679c83410501054e4fc8a5f145a4a7c53140e7801239ec0338981025e01b61e5887c80d7173c12a8f3906820a12031c4d5099a2ffa017c5cf005e095441f402fa3263b7c1d8401b836635dc2ca40099692014c0358b3500d600240298a110012014c017801b00d6018c10480890e4200e403681ef02a6172407387b90791054e1f48ca727222eea036c05300d600bc044801b0e4200e40048063041211cc08c81ef00da172407383c908624d3c2c4839112fd039e1e285cb12fd01b66538991057101ae0358009140e01ac01780891a42006c23784710e42307c0368271182d01b61f28063165e172401d81a480d700bc00d800900d6018c104806304d2282a035c02f0112348400d846f08e209c4017801b0012018c10481ef00d5018e119932a8037006c02980631669019631882de80c700bc032806d00c5019603280090036281a032c065005e10c401782330012082400d8b2f0b9207cc103406580363074017801b00ca2cbc59985c90076484a032c0891a4211941198ec51cfa397407c8503074a18d40888065187e314c4128bdc80cb35fc58b401b805e4cec00d806500a600245084065805e014c00d806500da00e41b08c6080db0224119843c80cb006c0298c7f02a6320200dc1a7005e006c031c5cb00c5006e00481a700ca082400d8a4504d2296450f861b14b5019601780e70036069c004806d005e0f2c0ca811123d608240448d210ab2172c189853108fa19347fd92dd03d60192036c06d14b106562798b9911cd03ae3c790f905bd039e2e580ea8193042c502406d94aa4c8452d406592fe25dc4908983090e01b200dc5cb034e006c01780638ab20224690847508ee075433785ab27a614c412b85f1067a1934823869e8037172c01781a70036018c02585590112348413185170192019418983ab221645fa064c0c90c56188c9e985af04ae0a8419e86170d3d018e2e580e70ab2006c0d3802f011234840048209074a16343118d5908fe193420b829b242a0c4c0ca80c900c60eac6db81ef12fe25ec4b9896d12de17242858706832b00540c8c3cb0761039e00d81a7005e022469080090ab204a410483a50b1a193414d80e703de44d44c6413583de228a073c877110a0684439401b8b9600bc0d380eb0ab20024073801b0a06082409a86070c1a164410881b703de31dc1e58983090e25da09ac02f0112348400d81a708fa13d40448d2108f2156423d83130556111490a401b805e03ac0738559005e163407c808900363482075c55901120a7c69040e78ab200bc0448d2101ce163c8e486070269039e2ac802f0112348423d80dd034e15940048211032a140c708858b03ca14c423e85f30c1e06dc0f788ad03da039c075888d113e064419b89a883db07bc49385c916a9079618982ab0b0a48520cac02f0ab2022469081a70b1a0654326847c832b14c428081950625006e326847d0a62140400d8098836f07bc37741a7805e00240d38ec501f202242ac85cf046634848e486230b1e10f40db81e51d0a299c5328573144507961c38382836f03e42c78465051a0444507858f0a0601040db8a73235a28ba0dbc76109b628c20d3c02f011234842ac85cf046647242c78607087a04d474283a4826b156423e84f50b5a091c1f48051014a1b3435a8d2281bf11f4690402f805e2d22035c3cb114500be029806b166a01ac53f806b0012281c035802f001204d410481a70b9606dc61384830f12037c5eb41a7805e01ac09a81a6836f07cc42641a78b9615644df85610a06467c3988dd10906405209ac4831b8a1af435f8cfd0e9a04d40f69030826b04d400485cf137a2e94991902f048e07ec62041358b9e15641c38da10422397473e86590a0614948cf84f50e4e16b467e8247264501ae004806b00a6292403581b7005e01ac004813504160b5c15787210f8e291c18d81a70b6a0c7499241a78cbe1c8400f802708da15640f290dd0722145c28884a5034e0c54903431b98ba08f43d942d7807a0f9416b831b0b6a3d2418ec21514850c6e1f2803d0ab20c7c86e42d787ca00f462e879e855f1b8452d420b8ab20e1c157831d04150abe01e83e5055d082e75d8a5a826b00f4017806b0012173c76082d704164afc68c81348417))))) (q (q (q (ReplayFast.packedGroup 6 0x146495780e1052e06ec24782a101b21f3405c8ddf13ba03da06cc02d01c2123c00481c30376006c05e80ad239203ac07480d9130206144f680ed01e903ae01680e1001206ec00d80ad01d603a2070c01b017a0024056802d0a32146c957812b01c21dbc05c82e281c303845b38b530b924922095c009003602b40168519255e0bcc5a980b913da484443a40eb81d604ac18182f711a904ae45982ed116903ae43c80eb10e903de54d864f01d221e4075c2eb10f503a65b38b530b9203a2017ceb9058e00ba070c2ff01c221ec17e887681d3237c45c826b115102b62ac8009005a146400d92af0362070405c89ed017a34840748e45006602b418940e98ab2106c99380b1210e4854154862b01ed02ee1008045003a47b405d806301e5038645a92671175036643d888b060a21d205ec08b0d5902ee075862d05b64f4c156402d801200b405d806101b20b340fc807b076202f48868db7017600b42e580d9059a01ec03083b1221a02f4850855903ca193432082d1036603ac6d58445082e33d403189e10b96002495781d313da21f206cc0bb001201146d8802d0b96006c07480cf01b236dc070920281b3006c2e5802d001202ec6d880e9025604b40bf817501b2193432081d4825700242e5802d255e079432681d305a227b4035411393da069c71181a516a503a64c0812f01d2388c06292de81d310ac061c38510fd02ee01685cb0036156405d82cd1d7200ba05dc01b0b9600b4061855901760d8c0f28681025502ee004801b0b9600b40618559255e02ec096817f02ea022c06c864d034103662e58ffb0d4e1a8c30286710cd6050c08940bb8012006c2e5802d01864abc2ac81e50c9a03640c5806303a602ec356846281b31a440a340c3930204bc44280d903da221a016c5590b96006c00481e50c9a19040c38db1008a018403e807f03f210ac0fd8313075200b406182071af21a0479c402d840235dc0308045255e04b40748f8b039a17c4016841c840f172c061818f1af219fc79c41fb8b9607940048187008a018403e864d1a7226040978885040e221a0c3c1e5030e04b4045864d0ab2002495781a0830f07ec0f285cb00361564105818f030e1a049e98d790b5d082e0fd81e50b96156433f869727a616bc0c2801b1af107ee2e5801b0ab226040978885110e07ec75c802f059e081e2a4888883f7172c443888503db152c43941e58ab23fe2074c08b0ab203a40d541d5a55e156423e85f101d6112a0e9c5590c9a190423e80eb20a103a6074904c837b4c9c01940f581e203d47228d7907c5069e3c790f905b906964a28937127a0bbc49c41a3834626cc4dd41a383460c0417a89b48347269c17789aa832b018c93082db01d5051e0e983810a9e152c47e412ba7a603de12b85ae81cf233c46e82ef06022332061c1870d2e0612056c3ab10f900be223802f0419018e1a683490b5d00be67a81a2803700bc00480630b9e006c096819501ed006e00d8b671c0600bc302800900c61e6473d85cf015a06ec06140ad8c0a08b42ca81a51aee27b40d3402f80c6006c5b385cf001208b4957802f04aa0d7c79c834d0f1e0bcc09680ad028e1464930402f8012018c00d92af01ce146401780df825a02e604580de805f00245b3802f017204aa017c0b9045a173c2ac83df239206f40fd802f13d906f63c782dd01da4f4c0f6918d1ab504ae11685cf239206f409589ec817308b46ef80b8837b08b42e791c903f60b74095c0ad01e1039e0048063045a006c5b385cf0b2a03dc6ef812d01730dcc1794063825e018c004822d0b9e07940ca859480db11f407840639302006c0738b66805f02b407a401b803604b401780090b9e02e412a835f00c63ce43c7806c8173006c4f680091cf604ac01787990b9e02e40dd860501870f2c47c40b980360b74017837300db01b400d89ed001204ac017822d05e602e400487990b9e08b4140824703aa13244db8f2d0186190421d908680db006c4f680091cf604ac28c802f0f3208b42e7806d037635c46d4829705023694123818909920f2c0ea894112620bac4a3406d801200bc00d822d0b9e27b4036825506be3ce43c781bc83f70be449a892b125906f61798b6b16d215cc584406d8036002416e802f0f32173c1168e7b255e0dcc1798b6b037a07ec0fe90731dbe01b20fdc22d03f506f60178373025600243cc801b0b9e08b473d83df03f607f40d681bd20e63b7c063819083f727b4140824703aa13345b441e58c1635c482d8d76836719bc27486a4817315646df84e906e602e4839412b803600242e7822d0b2a06cc09582550ce23ce20d9c9ed025a18146bb81a783fa01aa095c0090b9e08b42ca802f0f3239ec9578fb1038e41cc036c64d0c8217c421f819080d70944035854f12ad01ae4ae854b12b100be00d8009045a173c9578559153604ac017851900d601b402281ff034e071430281e508c5069e2ac802908c501b6004801b02562a6c73d806c80d70024017801b00d608b473d81a70c0a123c5cc81b283cb200c400854f0fe1069e16e812b15362e6421584f312a224cc49d8b6308422da2017c06b0036173c004822d1f16069c01781e520e6110477341e5801208b42e791d30b2906de482891b08b6247a017c5cf001208b42ca806b1cf636340a78d770556071c01781ff0795069e2e78009045a) (q (ReplayFast.packedGroup 6 0x1a8c73f90e9065108fe82a86bd1fdd081692e901080f701ec5a741e58b921eb401f821903ca3eda0e2c4d5056101ee5a682951692171c102823f00f613bc0e283cb04a901ee03d826c847f2d3414a8b490b8e08141f2818d1bb62c62102cb49040a171c5a6826907ca063455442059692171c14a85ff16990556120825b065501ee78a80491e2a046400c809d1eea35749d981550556081411f8311221201ea0aac15513624e5414f40e387e611ac07e80e323bd00962ab8024853f0d2403d4295838a0a545bc8295171a0abc5a6829f052a4e7459442b1861a4362157cb4d053e0a540e282af0562423c5b684cd07ca119c1bb85c921d63d9c3a6875d084216644f4830711e60bec46f8d3b06762362158cb4d053e0a549908b3c855f2d3414f829507ca172487b8a90855b108473b89f0853f2e2414ac295051d0a6e2848c16852b0a545a5418d9fce100203ac075031906ee0dd878c852b2d245a685c724110a3e0e28b4484d30f9401f93b6801b09a4006419d87e60672138c005170503868bb855f08e602248678e2d1bd637a4070426f89de23da0eac24b1341067601b819c838b2d3c36d81d5040e0712134c783095e3c5a0cbc197184507560ea8b4904120f0c2e388a883ab07140258b490b8e2d3413481d51e2a09b60a8853b112d09a60e28b49169a09a408f914f042213441f28fe50e9e1ad43a58cfd0b8e28240f98dc300e20d3c06584ef24aa4452134c1c516922d3426883e51fca1d346c8875d11f609a45a1426b84d648ba134c5c7169609a4135cd3f108509a62e38b4b245e2d0a133cfc1166907b60f5850926d907165a481ed038909960028acc83db07b4131c005168d07b62e381ec838b2d240e2826313e629f42e38e0e84c72d245a68263141107165a48b4d038a09942e38209069622a2132c3e504c613442e38fc1140d098e1f28316838b2d242e38b4d04c613bc0e284d10eae090c4cf426396922d3413184c915020f947f2874d0d7e0874936426396922d3454083e50b8e0ff43a686bf043a371452685c7099a23da12ac4d113a9094e277812106d6094480890d7031d058e023917f0bce058a128c4ef0cae0ba2106c5e90a41081e88e914d086238a410380ba841703346cf420783720a3a100c76d0965020e61282c1010507ee14a900883f339643be41f1808e01841dd8daf1cc907b61dd88ea83cb107c8088b6c81870004310405587d2171c02a83fd0ea21d2c3808785018507562e381d389e62e6447b41c78b76155c12583f50efa34cc2a0859e817b02f438f41c58cae38b4026836b21ea4044277847108de33543538e3b0326015c6a581ca8387047c9cd41bb8da61d220d9c22d08b906b68a680bb2239069e57987751899069628d8e8321c6071a0d0c03f202a3ed410880f90b2a47241c7419580122a4a0c8c2112029061e0048b7a8307140c75b417fa1ee315a0bdc00916a105d60048b60828f08640a3415784b223220a3cd312029050e8a88cae825700fc8d14113845a146c74184251d6101ee450811323f601ea089c8df04ca2322087c3db08e211bc843858c81ef0f740198d690c65019603282dd01160f8207ad217034d03b613082b081d7087c38c40e782220cc2070c46f0941037e236894a81b3170c9af40b981723a6a067c4751de9030e2dd895e817f165c29640bd856e0cca05dc391268502e66ed936e815b05fc042407b84ce22f203ac0bf02ad018e2ac808908c5014e30280e680370b74073400980a62d1c03d800900c6011400d85cb086a4cac28c81b900ea1f5c3ed854f0f5d01ee004801b0ab24134238846f210e10d2031c063086a006a031c0090a32146c00d92af0ab20f2c3e38cd5209900be29d8c0702662f2a016c06123d633ec041401b8012006c11b93388047015c34f401d86ce0c9c1a3862d06ce094a00dc0090136172c01680090a32008c022807500c2006c2ac80631ae2476c017801d02fa060c022851900ea146c03d808b13da036203dccfb017a422a00ec00900c2011428d807d035a47b400e812d13da1ab421580c71101018e01680090a32008c02280750036018c061407585a201846a9807c80c7002428c92af01be018c0678009008a018428d80b9037206b403d80ad076201d420c80bb016102e603180090a3201849108297255e156405c908b01d233ec0ca89ed034e388c1798b528173146495785590b1602e408940638012018402285190a364abc2ac807d037206b406f8045030a02b403180bf23d9030e0048023008a00b428d801b130204bc07080c3040206e40d680ad0e8d030e2158e2301850386097898100c20024022851b00fa01fc0dc8903015a1a6c05d9327110102ee0d68519255e156423e80ba817b06c42c585430179036621587fe817b018402280330a6a3482056c42b011627b43f987f90ffa20041378384805f01141ba8dd9234d008e2e58023001200b428c92af01bd008e2ac8009005a146428d801b015a02f406c8d71005e0384170876f0c4607148438023082e0642070c009015a00b428c80d91ae2156400d802f01d24abc07080eb0612234c18788b081d721dc43a830b111503866b88b6716a603844c089ed02b2037403685c9029205ec468890111522dac47b81f1099a043a074c01923c1038643a888704da21ca06cc01b017a00240568559005a) (ReplayFast.packedGroup 6 0x2d240b28027129e01dc2da815500c20eec35c93370bbe00b41d8843315a20fa454784cd210a1d2c39f84b3027a2a5a0aac165004e253c30c80bb9692009c03b81650176177c0bc8155231e03bc160417980ee009c05d85df02ca2d244a785b5000a05548c782c701de1c940d38d351831055603b80bb0bbe059435c86da817705940138155025a02ec5a0412d86d6048432b901121ea44041ed8471084a13bc8b5812c81772d240aa800900ee059401385b50db6037c0168b4f16962d3410e90850e9a1afc7268b04805b0eec03083b11b56011c05d802c82ab0594013894f001203dc99b81551692001414a8ca881ef0dac07b4155969200140048c4b00ee16d40bc83e909ae05520bcd32518910556002826681df4ef487a402d81de00b207bc1210cae13bc8b580f6825b38ec211818b06a636946a440f782aa09043508d730659009e096802702ca04b403b80f70d72177a07bc07702ca04b410380f70b6a00240bc933701be08140f28a82840b02ec71441e596a607946568bbf047e32aa0f2cc6f1532024c35f874d210a319a0bcc0f716b104b61d080f78db6009c0b286db01ee1ae412840f782ca1b6c0048207266e079406f8243077638a405d89ed025a24c205dc3bb00c20ec46d5808b0d364532013c165077638cc88e80bb02ca44742128427277a018402380771b7613bc2d185310b4a37ac2f880270052190c31980f7220a1a8206fc3bb00c20ec422080df0ce609520b2cb41168a05941478205169205e40b280770b6a177c32982c7263e084435482cda4023e5a163c653059908160b28b49058e0fa401f80770b6a0812163c009007e01dc2da83e927720b1a166c2370d3243d20bcc16502f20b346ed8a86859b05e403b82cd059e16d463e8d35182d0b3e0048b79079e305a166cb7302f305940bc828f9bb62a020bcc28f02f2059403b85b50bbe13bc329916b1d76308c5cf824b1a9e49dc161c13d183d0a3e0bc81651bb601dc00482d50b6a4c7a128c5df00ed05e675d8c1a82cb2d240bc81650012026c147825118ed0a3e128828e82cb2d145a580770b6a2d240bc8165211e0fa41fe874d1b222d3c9188b4282cb01dc5a483e90b6a0594147c6f7167109c66ce8e7282f305e45a241c799b641c43628785038e336a0bccb4b02f22a0212ec21d021e024212dccff1e2d05e603b85b502f22d2210cc24b15ad07963ab8c6f15a9075690a8dab1c89055e28388f0821f096c362407b8e36055a03bc07b09d201dc6ed8b49021e07540048c650aa60b0a0eac077021e376c632810f16be2d242e1807b169213a4161414384963232087cb4900f601dc6ed84e9169617241614077969201dc0048143035a043c1474143821e2d2403b800900f62a0c0a18d4f18bd050e0a18f970e9a1ca41c28bcf16a9050e0a18ca2821f01dc004810f035a1b6a087c07b169201dc004810f150e0fa454985c103aa030e0618fb683ab107c7a9935c821f01ec03b8b490012043c2e484e920061d3435f8b7b049618843c880010422023c07c9379130e19541b5832d00ae1a9a087c03f09d20fa408785c10496410c863917b24ee1d34108850302621afc7c585951f6a130c3409252821f17241f4803f24d245ec10882190a06165432a8b6e80ef2d045a4807b03ca01dc13883bb1b76037c087867304ba17240ea8b94858f0dc45b640779692079403d807704ca0eec06f8673021e36ec12e83bb0b8e075456b407780f62d240f28263021e2d4410e85c700ed07965a482c7059a2a445bc83e903ca2e32166ca8122562d12163cb4900f60b342409359085613a42e482c6859b01ec274848108562d242e382cd150e135c21089e6859b16a45a242c789ae279a161c4d711ed01de1258076838f071c66e41bd8762429c0de414d92b61c9a095c37708420f52087c4e90776043c8f58cfb01be0532087c66f00c213a41dd9021076247ac7d684411b6d01ee03d8009021e026c6ed8b490256081c5a58b4104a341641288b5085832d745b083a316ad04ae03d8009169204ac5a383a3169909462e08165968a0fe4596410f821e01ec5a48009035a098a095c0051709043e0958a8302562b2c095816500f60024972825109de194c1608aff0b82188437b800115823edc0878d928583194c277916b09a20fec3a58cfd15261d9c53d42518256059403d800925ca0b0457f8af90b820942160c07b0256059400492e515262a342e084d10ae200049974251818615c20b2ca8b025701ec5a4812b04a205945aa425182562d241608c79169201ec004812b05822dec2e082508583059403d42518012334426890051f821d343a586bf04a203e4090809304322d8a128c4ef0ca63af48b5810f04a22e9482a8c3282cb13bc1f48164857f13bc0b242b987f608443a682b78ca60e2a095cb4900f6002415b812b1966327c89d8caa856f2d2403d8009056e31e401f82b907ce3ee464442b9a2a233a215bcb45169201ec01f83e509a2491c7dc83fb04221d34394919f0a06165432a861483431afc39481a0828700fc0a142b19cea42ba054c73d0da602a2157d001165d0a7e01d8ee080f701ec5a04295879e30a2095cb5502562d6a147c00516ad06361f285c3031909b631d835484d3086c635425b8f0a071a03dc07b051d095602291ed0059094609084ef2022195c1b582510c06))) (q (q (ReplayFast.packedGroup 6 0x412075c1d1236e46f432f855d1ee2458c1188369251207d487d8326803b16d41f4801d01d504160d183fa81d72bec01b8ce7020a04dc811401d846216d41f4801d01d60fea00ec23109922e641b386550d4e1a8c02b801c81d705542da81a281cb054c07280eb031216f464941b38b7a134467641a38e9e1ad43a58cfd006e4a920c4c5b507d200dc103904f0ca6081c2c891c91ee2129407c8d9681d72a442da865303662b240d180eb0311068e2de8ac515fe2ad401c8ee083130dcc27786a30d4e39fc87381a281cb322c56883e901ca2e641fd928b17d9039656885b506e606246708dc5042203920c4c051006e16d435e86c119fa1ad49918ff1048e078c140822d0b7a2152072c0e51d0606cc9e8864d0ab615742f88415133505562de8afc82a7054c0aa81891522079401b92bb208905560c48c8b0cfa05520fad0f11aca4ad413f41898312197c11881d3057a38b428d81f483a703dc5a841a5a2c60b6421384251e124bf20c4cad107d20fdc1fe874d0d7e338407c81890bb2074a0c4c23106ce008e0118e7f0caa0caa0a9cb4f1502054c0d28189040a081e26485d906de3a247b892c2840b00dc1f488f5233906960d284c90ca617641b79305179106961f483ff0e9a1afc6e28211258a146c8b8418987d206242ec836f25e24b020c4c037233a0ffc07c874d0e961d3c35f8cfd0d6a371410892c5057a38b4741851b00a2028c6a08ff103ea04c406581e3093206940c441539502054c1f483fd0e9a1afc2c08ce083eb3acc2c9415387d2176401b83fd1e921d3410886bf19c203e40728e830a3606cc0a980af20c5079626884dd182105561f483fd0e9633f4589902f172103ae2688a8e81cb03ac072410589a2339a072ccbf089a30d206fc10b020a2c0205dc48107ee02ea064c0cd163502ee26d8bf4801f2d040078a0880db03245064023846219542ec80230659003e5a2800f00d902ce28b80de80cb0b7c3178064801f02cc05d8155129e08bc3ee914f01f203940078b0481cb039458041558166055405d40e58b7201448928f9f0e9a093c3ae84d7066a03920aac431042244943a68d911ac22d0a086c48101df148c21684130fb102ee2188e85045603ba059c0b301762a0401b85b907ce135c086919c81772a0405d844d00a200dc1f384d7227a16f49b990570e96055484e4179983e3a7c647410d821a2d0a059c0b302f22a0402883e70b7200dc25581a725da08a484c81dd848e078c1b4827e834f20245ea417982f20f9c0288a910b7a41ec3a58cfd014a091c9444179806e05e489e874f0d6a3fc40f192e282f302cc09fc03720fa2fba059c179150200dc2dc815907ce014409f927b25da426431f874d0e96093412781f50d7e33f47d280a301661b7a09fc051006e16e42ab836702b20f9c2668fdd210a4b848ce874d0e96084407c8d9119fa1e4c0518247049a093c098813f0872426431f81e303ea032c94781890d120dec1be83590e2620cc33285e282f32a042de803705ce0f9c02883fd26e6113484e863f0e96055611381e703ea33f43798793129a028a0a0cd471a7903de2268b2c81df113461040df9d660a3205bc623016e3544829406d968a03bc07b80df00da2a4a096c22518e101b60a08a9300a20fa40968b951d06146c116913d0e9a1d2c3a786bf19fa1ad47d28ce10146370407c813103c63bc49968ea10c22064c0368b14825b077459f40df87ee0024096815501bd056e0f1909c825b04b40aa83f7001201441f485d3227a1d343a5874f0d7e33f435a8ce10f263704086824703c61e945b6415581ee04b40a0c159006e01441f4927b0b864bb40aa874b213a33f40f381f50146050409f90e482ab00dc02883e924f6170c976874d0e9618fc84e86bf19fa079c7d280a3067202cc18c412d81de2a0207bc0ef01ee04b40aa931b07ee002454840f781de03dc5958155a6362a4a07bc0ef01ee00dc02883e924f6170c97690990e9618fc0fa81e7089d03de53e8ded25da3d941238a7f06421d3c35a80f702b601c40f185d305224daa07bc3210ea61ba43a786b51bf603341a7807103c63902077c0ef1d0a10c411580f701bf014459e80df227903de025909500b62c1426b913d0e9a1d7419a8b4281df03bc07b8569025903de077800f163103be07780f7162a0fdc0048b1281ef03dc096cb2b07ee002459440f781ee014402591170e961d3c3a98cfd0d6a1ba48098247172a08cc04b80f9019a37ec038834f03c6176414040f7a6ea0fdc0048b6d0216014488b874b0e9e1d4c67e86b50dd2404c6918247167a08ac0668dfb00e20d3c0f185d3050103be07b8ded01de2c0a07bcb1901ee4dd45a140f789b6170c190874d0eba364441840ef9cce03e41158b0106424bb43a78753048e1ad437480cd1bf601c41a781e30502174c58a40e58aae11a41f390811eba1d343a5837d06f61d74072848d05a618e431b8ef281bf3d5469140bb821a44fc67040778a0e036c44a402d8c76143c794802d0e5e0f4c8ec402d9f8e3ca2013c165004e253c03b85b5169202ec016865709de45ac88080ef01be00241638ac725ca00145788a9f157a069c125813d03d60e7c7a040df805a01dc0b28027129e177c09680f6805b02ec5a48165004e253c13286b900ee0594013894f169202ec01682650bbe037c99b402d8176) (ReplayFast.packedGroup 6 0x868a690210a2a01c2002c0050041015e118865f06ce40740d280a3084e015a03dc0712042455c6dd407187764bd488682a30a6e36ea02bc3670242472c6d18c2513ba0a62010cb47035a003a006ccfd0019003e5048021001e4324540826300422d1403d8021001e015c2e3807101560fa41fe874b01c233f48248b05163240bc0a18b4c815701c4010800f00ae171c13085650156446c0d981c3162d02ae0918e5080e32d2c1f4818f1686008400781f300ae171c17380ab023a453c10883e925da0ff412487510e961d3c3808cfd0d6a09e47ec8071017a250a055c021001e098485d820903e6034c055885a831f135c0d3407b87ee015c2b28021001e09842ef85c700f6063c6a281b3163101ee130807a831f06ac010800f00ae171c0c783e907fa1d2c67e8e4f1919063e0c783f700ae1594010800f04c2177c2e38259049623220c7c18f036a008400788fb00ae171c26b920b0e9a1d746c8826b18e106d60c783f700ae1594010800f04c2177c2e3920b086242ec0f98751042222a438082791d7206d40d9834f00ca277c60041b380424124007418f80ae1594010800f07ee09842ef85c7031d06ae010800f00ae171c130871b13b5069e02b8021001e171c7f2874d0eba3644135410f821e1e5a02bc05704c5068e23c83e0832f160c457405780ae28220adc2151465050e044853880af2d3c010800f04c20fdc004825900ae050c04d81f30412172444d824b2092308c5f88ff302b61ad49148c908287015c010800f04c20fdc0048259034607442e481f303663a7c741851b0042003c13087b71136111c6a58f71034e3a8c1d58ea50bea06aa02bc057013600840078261041207cc1fb800904b2226c0a1824b032d015e1fb8021001e098400482590346074428d8e830b9207cc02b8d4b03963a0c1fb80090bce278a02bc3f70012015a0e8c021001e07cc1fb826100120964104889b0b9206ca0e5c1b3034f2314465853f118d015e741851b009a179c0d388a700ae1b7477583b683670fa402890990431069e29489e30a6e072c0e482a30c2208dc14b41a380422d120cad0cd264d063e13081f3041222a2010c0211411062e26b818987d6100a010c02100760d820bdd2131695030e2e083e70185036612580d8828f0d440a34177a09604cc12d415b88da047c75e415587ee06520a9c3f702f5008e1188022829f3d4469440e789c212b46e585d30cde110421d814f217e039a07ec34f0509037e06f8a63145e03f451340df81be1ed451640eb9c624bda06bc25f0552035c9ad40e7867e1a8a072c0d307962192010c0211681033e1c586bf0cbe1d547da402182a60394007803b004241f47bb8b188043003c9a680cf02a60394007815504562c641c3811f01d6039c010880b1a4a0b0c5824155a0562c62067c00f01ca054c0aa80cf001d055608f8faf09c6107c78c872900760fa4713415381ca003c54092b90076368410886bb071a140c8b8414b8bb20afa010c3e91ed6405c01087a0820b10ac4e340f78b8642da075c3e900761cac394874f2066389a072c00f26322d2a067c03b01c9008622c92050d9500762b88ad0801f2d045048263003a03dc0078b450096008407580cf1e2a35141fb8009167a399c07c83f700124aec5948b1307d213740a540cf809635141fb80091e2a00e495d83e91cc6207459440218096054c0aa8f15004102ae0668b18804335141f48051015600842e183fd0e9633f47b18b048043399c71683e91a8a022458085c307fa1d2c67e87a1020a04c4998846d2302125c21d80cf098e00842d383b6815701441f485c307fa1d2c67e80aa82ab351401c80e482a710c41158ded167103de00e80f71689052e0998ee31e0504fe01c8b32826f00e459e412d80722ce2082d02f164d03de218822b03a5007600e8a8101ee0fdc0048b4e81ef170c01b859707d24bb493d863f213a1d2c15d81e719fa0c8c3d040eb87ee00245c6401d803a2d12074cdbd0805028e118865f02421dc200ec263001e00740518a81169603a40758b95020a0552075c03702a6324c1f48037231e05dc1038d9881d303dc074813f009a00dc1ec85bd02b503a60828b4e81472a0401b8b4b01d603a40a985b900a20fa401b9125233642747cf874b0422078c1238cfd04fe0a0c05181310d163732074c3e909c603a409b822518e2170c096413787d24a5a074c4e31c5a01342dc805107d200dc8cd90a9213a3e7c31f821106ce0d7c1b68d7103c6091c0658edf03b603a40a540eb81d604dc0aac03702a741f45954137806e41f40d340eb81d601441f492811b8a1af467e9323048e4a046e286bf0e9a15941fe8e990b6a078c8808373048903ae27185b907d203ac096c36721510416271804d045a3a0c28d83d902263dc4734827d03ee07f40c5876b031d039683e8b18803b003c00e8a8116960fa40728b93020a44949458b26820b04b45b583670b720412096c5b9006e4c42072c05107d20394096813708022caa096c12d0b72014401b8f4921323e7c10881dc825b01442dc8401006e3d241128b1c81cb0fa4072812d026e054a096c3e9025a04de2da80372046134409b412d806e04b47a4415386ce041627790a881d716e401b8f491012089459840e58b7213bc1b990a8803b054c072801d0b6a03ac54880370b6a0fa40d98d990422)) (q (ReplayFast.packedGroup 6 0x14108816302e905ee002809102ea033c9d48b3682eb00146ed8a4a82c747cc5ac415d800a284a05ec61f04e6002c05e86fe812309840484155a6820f020a9c089008601841de89490379053e0a58b2482833e3476285db1a3e08cc0c0828902820a120a5c5dd1ba9050e021909722da09ec85840f792aa0c94025906b01d7179c35740e980964e8c72840e79a8a371c8158fab230a175c2da8211006a2d548f18b5e812300140488f7716b1024681582111b8e00d46a28005012231d206cc5d71f5503567648e9b077e126c42840ab81562a345ad83871f9e0f1c86980c3800a2e1a055ca81070e030c06780ab1635033e0028b5881873f3c7bb83c721a602ee0028b228157376c1e38de6812338745c44077800a2a2a02acf8d16ea00761df8162801f351c33d400580ee00141fb80550012003c06c929f171e003c06c807722ca1d3435f819100ee00141fb80550012033a002c091001e056405580d9007e00741f485bd1f2e457c94f8fb71e921d343a8874b0a06084435f870119fa3ed407c80bb1ac6001412581c51e2e04c40ae827703c63a849a58c88800b00141c240bb856e0152055c0d9015602ec31080010b7a05ea055c01d00aa026c05540bb81222d02055c0d9001e015405581c50186107c7a98ad281572a0c048c0ab01224af406c40ab81b2024402a801d045a194c166400f9632015400283f7001e059400e8087845a07fc011407780aa007404d8a80804717647b6401d803a021c01185c900ed008e0558023017604246f98023010e0fa402a83f7001200149218c44817702ac01183e90176035426e803f00aa0ae46cc40d5815602ec01f808700460fdc02a800918ae09c48b240bb87ee01540048005010e31f2055c00f00aa3f3c04381548123035400740878b7a007600e815300a901de02a83f702e9014e0998bb0803b03648c880d900a600740eb80c280a72cb48c88052803b007460940538046014c07384dd003a0fa40028fc118bd014e00e802301ce01dc26e83f700aa0024002800f00a6010c9a384030ea21c0438d8c6b1c0a317a029c159000a2b64029830d15d901de26e83f700aa002400282590e361384461401d81b201dc01f83e9004612ac00e83f700aa002404380bb18ad021e03b801d01b2008c1f480bb007e0fdc02a800909ba3a048d2917b233a084420f850301f2041c9518c3880ef003c02a8fcf02aa007606c80770176036403b8041010e003c00e805480ef008c043807707d2036401f84ab1671021e06c808700460fa402a85d90ca613741ff81a10e99021e06c919100ef02ac0074053800a03a2011cb1900ee008c1f4805301d603dc01f85b5000a0fdc007816507d2460c28687310e563b2c6e8874f01f202441fd82110992021a07bc03f07ee015400485bd1f72315a075c00507ee015400485bd18f9014e1f4814300aa16d400283f7001e059400485bd06e6194c27786a704a61a8c65d878f00a502ee01f83e90989008e1fb807707d20154004802320061d3439480eb017600fc739817e81d70fa40a180bb800a0fdc0c38054804701dc1f480eb01ee008c8c890f71671008e07b80bb004600f40734023800a0fdc007816506e601541f48009233a03e4011898681ef03dc1f48143800a0fdc00781650296015207bc055000a0fdc007816501ee134463c40f78bb209ba075c07701d603648c880d9007e0fa40eb8fb681d701dc02a846d231e138c0758005182e4bbc99240d5a5ce0152055c0ab00a900767e783e9003902ae7e78a7e80ef2c6402a800f000a0fdc973816480ab2d3c02a807701b200fc07b407780aa036458c8005001e0fdc050816480ab01dc02a80d9031a2d3203bc05501b22a040558f8d0286035403b818907ca170c0a784cd23fa063458b4189831a003c021851f17c901de06a814300ee0f942e1814f099a09b48fe818e829f0f942e18b39164a13548fe40778286003c002909302a214ec03b40d58a0e170c06a8b3a82872d340078043212a376c2e181431cce03e40a7920916d1053e2e1826d1695050e5a6800f1bb6170c90485c307ca48d2076c68315f102f637581ec8177001426b84d1199102ae00783f70155015605e80d900aa02ec0a780ec8177050c05d85c70315050e1fb800f004e2fb205dc3f7001e009c5fb80bb0285053e26d81438b86062205ec0bd1f1a036402a8143029e001406d850708561084478418f82162c5a0a7cb391a4a1cac3a791651649050e00280db01b2141c02a80ed0856135c21084e913c903b602a8b4a81cf001460b40bd817a0154974850707121cac3a7927a80ab015454080d901ce022438a800f06b608442aa83e9029d039e06c80890e2a15541f48b4101da053a02ac0550286003c54080892126039c131414f8b86053a06cc00516890356020917c80ab069406a8b5101b2433c02a8b41031e03b610d8b4280ab001406c81a700aa433c13440d981b2245400740d981da036415741a7800a317a076c1a7000a03b402a41a7800a2d4c9858c2681ab2a4c0d280bd01b22a0a03ec1ff008a01f406a822903fe0a8c1508365121d06960078a81008634b47c6821116a200140c7829b24c5063e283926282870a3c00740e1855243ca05eca87000b098c00783f7000a009c0f840ab804e2c62002c00f04c600141fb8009014701841dd8d05266d) (ReplayFast.packedGroup 6 0x13b468f400589020154002807b0102015c240805517c63aec5f3405780ae0402074c2230a12444407487731932046639990ae822b328496c8ca88203032468d8ebb16e103265ab80591ce2317a040c00516320324013407b83862c5c02bd159004d001600280570cfa2c6202bc00500f6120402a80570102040408a85db22da2c7c96c8b20822b06840d28667031904060c5811508e613b42ed92791f12456c32c8119085d02062408055037e165c04092b9030d020608a847309da49e47c48609085e10544ca8fc91cfe0dcc2ee8d6b21ae1a9202bc07b0902015402b8081017603461df85db22910206064818a80af040499b8b1d16522c8410f8080800b01ec2408055000a015c0af8b190462197c1b3812123960cac2f2924d030a03446128d65256d057e2408055037e4ae40af9159030d057e31e815e80af074402b82070175074699b810116422ca402c82230c4d069e1df926a82034cdc064809f813e088c0c8400580f6120402a8005160202ec0d381bf0bb645b40f6810103a107b65fd92d917f9074610f85b3163d06fe95c8b1e834f02ec2cb83bf22963a6c038933d213e444c5908ebf164d001600284ed22b2032468f92b916c6087c0afcb7101022de2002c15f0342087c00285b3030d057e0d08597035a00140bf821f007a3a34857409f832205fc040c509038901ee2408055162e027c2398115012213b406492791f12456c03d8609010210bc2ed81198bde265429292b2813f02448ac809f019313b49b0409f80f602048b78b3306ee0fd45818b35167627c409e846b086e1ce439b80a90e2e1da42ce84b681034ae4621407b81422cca037d293215d017602a800b1501014e066815c803704cc447400b8016014c00d8f8d009201bc08c90cd1d8e084402e8b4103e207b450c406f9f1a017403781f1141101be58381590266282c01d80c925a501765aa81cb141d014e00d80490112165c7c6818b212e026c0e8821100a6346c63981ed1705014e5aa8b5723d22d7a00dc01b02b2165c0108261049616fc02980c71a36072c5244053813609642ef88c880433e345a0401b8b2e0564010801b01ce008404f401ba19e3e345a98159009202240678ec9212e424c1df8e9b229606fc24e81b903620204042805d0e8e263c150801a801701bc0058b4103962822005c06f0112165c021815f0016425c84981d10422070c1fa8b41049616fc68d81eb00a63d02005c07b00864d1c0d083f5019e092c2df809103d6084c70286fd0dfe002c3758d11030d057e03791f480f705642cb807b02be031c0e181a71a364ea452441a78386089c5ab415f8412165c0af8259034e226a113d0a51485070e59780d59a362cd203dc9ef01aa05642cb81c300c20eec8a68f3f00f5070e06780e79a3605fa04fc0e71d9101be037918507ea3f3c119809102ba00e41138119013e3574098929881d316dc02091e280df070c03782491f9a0564069824501d109267e68344848b036c1fa82451432033401c824c848b16dc1228248849b21ac731850d1799092628488b704422834066886a81d3056406980db140e03344358b3d0a0e2cca037c18b02b2034c0748431165a092452880cd00de2e0a124c5b7048b282406681ef10da09ec42d424182ba089e0c480cd007204cc73141c3808634b4108818b0286070c113423f87da31ca113cb45044e08ae0208e1d169d089e60c91e91841070e1df81c30bba103a054c0a9215d07c602881f08433013419283b920d610ec9a98e0c840f0efc86942058766355400a906a83fb04c486241f587723834026832520d614542088445055614dc7f641f19cbe393a0f1c13b03c507b62ab8e1f1a5e00049a2877283cf034c12082d510b9079655e8d1b1571078e0998aa483bb29fc01c80cd25562b4a0edc5dd2291075e1dc906c817b07ac2df8217017a000430f40bd83d6092c2df82170179074e9ab89e283a34b2c85183bd214e41b41d641cb9c9e033470a41c580b2361a012c5bb0049070e8bf849b1ca106f61258ac6836b496c3c641b38b76155c12580590f1a168436686630e6e40dc25f4005800a14ba0afc00502bd06ae0028544834f001422141a5800a359a0d0c00516cd06560028a70832300145c4418f800a33020c6c0051805062e0028b48831300145d94187800a31d20c0c005190d05fe0028b7c82eb0014623414f800a30f208fc005147503660028c4e8123001459b405581b22c9406c809100aa2a340a78a1516b647cc9d482111a862ce2055cd1b16b50156048811f212e165c0a980d902ea01540558b7e82f7096446040ab8422346c06c8c9d015647a465640558b2e054c5bf8fcf212e0844033805523d219120bac59702a649f40b1d14b077e427c474411f951a036606c8b18818f02244aa804b064a0ee4835860d214e1094063844509be1c544d6857f09ee433c71d8f130cda190c08c90c51b1a475430b86a081cf3a6c24d816280e3428c8a6915709ea01c481040d981222a0408f89d11bb605d4104902b1b8e039c0bd8de701b216fc01a821123c60e4c7fe88a50a1a1b24520417b9bb640ac1088d4523e6291a0bac26101cd058e74d933d077e444c47388e508a6114443290d711d902460618091017500860308043011245341dd80210a2a06e434d89e3032a0ed2048c0770122047c0bd8049012e)))) (q (q (q (ReplayFast.packedGroup 6 0x57202dc10100b6381c0e8811d129e02741178b5483a316d40ac808d00aa052c5a98b550902165c07b843104222d7c0e6c5570c7615e43b98733215e2d5a0cfc4e7029211e408890910591016e080805b129e061a02dc10100b63e34067405b8342067c0c881870202056404680550862016c108863b012206340e4c4690311067e0808021033e3e34521419f820200840ae8a0f02962042080c021150204040cf8a09038f00fc4e541c38aae45820cfc15915020404014802102cb067c523410182b22a04014810082af0564011c029168900860ac8597004602346ed804300aa0084130824b004e139c7e293411c6a10ac0ab809b04b248940e3415782b2008c0108261004e42d49a08ddb0856139c7e2808d00aa059421081bf11b6055c5c18135167905960108261004e4d042738fc502c900860ac802300420564011808d00aa010c0e1818b1392381c2da814b039206fc5af41c996a607ec597402d832200b404841c383864d045aa81590046010c71a934109ce3f14046805522de071e5bc8baf18e611a47af41c3830e05640118159011a01540138fcf008642540d08597035a10c410881910aae16dc31d85790ee61ccc857817e816f022405b402d844200b20ddd2bb143104fe1dc8204807700ec09f41a9835200220d9d335001106be6808008832717340044179884e37a209ac5bf0a9904065a281350315008e5408029004604040bc414d829a3922080c2610202009c68d8185037e2e0a0c2c03f04b905e60bc826102030404013417984c2009c0b2c4e702ca06fc68d8cc482cb2dc41bc81bb08ca06ca011c0bd150200a45a2813502ca07fc95c822d004504d65a0916f257104862ee9285052207dc06b40d588420ddc283905e805302f4540818b022a00a42cb825901aa02ac5a040d5877e1e8c5a040ab8b2e07d468d819f142100a62cb93410052120410c81851422346c52140298052146c74185d725e22d2a014d0b501aa165c12c84e7009a0ee4055846d220231bc121820f0052269477c91550a06145431a864301f2158c7878ea50d8a1af440b881f0ef64964125859b0afa32a2014c46d220238b402683910051035685a934109ce01341dc8a4d024238b423691010a06090c4d28029884a035401481931d4a17c431489af247d02ae01b8597026a02ac0e3413581563292090c1350efa048209acff514ba296452b910119e6361a08ac14b031503a602c80511421035e95a80d681ab072474381cc817f320c05f817881930ddc1fa8557022902f60028b1881530ee42728408800b062c00280a9017a0324074813501d22a049b280d482ab10ac0bd40d582aa2ccc21080d5077a3c120aac1551d762ce20aad365187d03a60aa8a8116aa319407481af077a00420d7c03f1c921c9c3998105055a3182082d0af194d03a6597842101b603a428683bd0209032605e818b000a03240d78135826a2a020d7ca8109ce4d942158d1b167206bc21088e3077a2cd20d7cfc51875032605e80a9031603240aac155035e2cba0dfc5d71c0d06be5aa8e2f1415055655c8ad911fe27da064c4e7165e10241de80c882030ef485a40bd83162a0405e8101026b4d940cf8a3280f7067c03d41018b2e05549b280d4817b00140c580a9017a2a0463281af041204041dc8b2f026a290a080c10103a2119c26581bf18c2132c1fa8437215e119c39a87390d7e1da497d84b116a6198c27885d70caa492a0dfc3f5146a30a40df81c3215e16746c141d194b6329c8528c2e835f0efc1bf80118bae497a003c5bf03d60fd410b850926e2001c00840bd83164d0405481d1017a07940f681f1275242940d78c6083e34d949a08a4283db4d04519803713962cba0f2d3410201020651a808100f6290401a83b903f102f605e81e503da4ea405e81e503da42940d78ada83db4d044fb8d1b035e27f20f2c1e5035f0ee483240bd94fe02f49d4934114fe02f4028820909ce0fd40d78ae10e76155c28485b715b60ee44bc880d1a461acc6c8828a817b4d044fb80bd140107460028a8103a207b49d48c6483db4d9452c41d1985a28f40cfc0371395043e64a8597033e043c01e81d103da085486041ed99f232b20e8ca5904ba29d2087cc55185a043c51e40a983162a0405481a7038b13c468f41a7a5722ccc67c8b7881532a040c581a7038a176c89481d1015242945a340a98bb644a42ed916f03a200f42cb84f106e6003c1438023048e08440548a1083a32cd485787350e7a1afc36992710422281c1fa80371e62344a0e2c1c50bba381c2cb84f106e6003c1438289048e08440e8803d01522e0c2ab85090b6e3d3c50840a9a15e02a439a81310d7e4a0a0e8cb3d07da2cd20e2c5dd2251070e1fa90af086e4c0a060c0c11dd9063e35e8119031d06fe1fa83791e4a42ba0c6c55700720fd428485b703de15ec0088710822b436c79440e981d20452090cd1b14dd01ee51a8d1b1471003683886c50d7a1e1467e83f50f06003478b866303fa285a002c07b000a120402a8121030b00dc0afc9cb16810486503936514150406080803713962cbc67c8b5e8203281c50c8a0b0a121df2040ca3504ba290203dc07b0316015c58c407b800a2cb42408055257201ec67c8b2880f701ec04090a519f22de49b18b82810301ec5078a1926c6088c28481c5142101ee67c819080af) (ReplayFast.packedGroup 6 0x440218ac726ce2a1a010c0110086003c0108b4126ce2d12010c5970086062c0ac80bd04b20044033800f0902006402580f7041238d40108b5d08ce132c5838b57027a41d2010c24b00410046003801101360064547800f099612040ac802908564d740c580430b2e09640de80868023015c50485970086062c0ac80bd04b2003c26584811d92054c07c8011085601d41258b450842021e27889a280eb003c5aa91330eb61ccc4f88c608023004400340578032285c2cb8043000e056405e818b0032054c0088b7718ce307c09a8c8080230efc0084043808601167c68a808087001c0c581590b2e02f47e78140801f010c0ac8055001e071c0228b408087010c504404982ba071c0674045800e062c02b8b4a8087165c0ac8055011a001402480450032018402181b5168d010e003815900aa023400285970092010c5a04045809201140ac8055011a00142cb801900c22d7468d8c8080bf092c6334045800e056402a808d000a0114024405b80be097a024c15900aa02340028007010e009a007c00702b2015404680290092003c0e2816516a901262cb8019000e056402a808d00520014007804500c22d5468d8b70808b165c021c22d0bb607fc8448ecd05060db41af802583fe08b4022811d1d59003e0ac8055011a016a003cb4f000e0564007808d00aa0ddc2ab807500860564007808d00aa001c00c8025009227447c690bb1c6a03e45b58a4f012e4d9c9e440258086001c0ac800f011a0154210801901424d9c0128a3e8143006463380070032155c0078159011a01540508111013a08441178b6b0c76262c59d40a188422cec91c80c88087001c0ac800f011a01540c580190b2e010c7648949139203e40508b9122661d6c39989f102a6320a050cec901f210841bb83f50aae3c1c5b59239012d003e003800f015a02e4050936714a1028600780a118d102e60078159000e015405c81c7001e02b452840b9a5722d7a056c00f02b20014003818b0032165c05080ad017200fc03080bf055a2e0a05fccb1029a337a030c04500c102e60078a90815b02840c5800f02b2001400c8597015a2d7c0da804500c2320a056c18b003232c467391591a36337a050c00f000e4ae4548400f800e0ddc00c8557001e028406b80ad007e02e41f886bd0e4e41c47238a0a817300fc12e8c66815b001c00780a101ae155c1bb801900ea27fc9b38ade8143056400380a100aa12040078557000a062c00c83f50b2e035423380ed0a0e16dc397877b0aea18ec05c8b6a801f001c0ac80050316006402280ad01e212042ab83770b2e018403a80bf001d03c605680d7800e056402a8185168102fe0c281050e6a1ca480740ad800e155c0ac800506ee062c00c917501420154240800f00eb0fc43938682801f2bc415880ec800f001c5bc800702ae02b40078431042228648f98b5e800f05640ab808d00aa120403a842b015a00642cb8115017e42ec10482590e36001c0108c27070a07bc4b5400794ce295451b8467000d02fe0ac808d00aa00642cb8a0f01ae119c26580bf1a86274410880f904b21c6c07891f316a503c623384810856155c31d848d0ec61d6c3bd83f1217a0e1441340bf856a02fc8558c3281af2dac64f821b23e502fe31d818d166501d60c58157086208440258e35129e05640468055090202b400c859701ee003c03a91f316a616dc0e64075a38207947af8a56801f165c0c58157009638d404480ad00323e3427883730bba003c14380d7054e07649288074817308a42788120815b02b40ab8b790b2e062c0a990971bb600648a580b9077e0dfc0dc805f033202fc04240ad82b2055c04680550316425c76480431392376c00c859702a603c4056871b047d02b62ab821101f2062c00c914b1d360efc1bf85030a3a06e420f85231bc602b430b8661010a103c0be85b50aee1a843b987790cc61ccc3a08d270f06066c08240f18aae425c1088ec901f23e3400e8c7908ce132c078863b091a1d8c3bd85b70af101861de80612596428c85881d300fd03c67af8cb6812f0fd42ab863b025501ce2878f290442487202dc029030d006600c81bf031500860f9889a80330564080808d00aa008402d84210032067c03993671432009404b90bb140d025e501837707ea11a47c78a0c80e72d3c2ab81010032016c0ac808d00aa00840cf842106ee0fd40398e470e4e1b54234814b160d01ce50184690192282c7c68a068033016c00c81590202023402a936703a100660c881590202023402a805b06ee0fd42ab81d11c8e1c9c36a846900e606248a18019212a033a039c1590202023402a81a10c76016c1fa83770aae074472387270daa11940e48149022203c400c80cf00e6025c0488211131507260ac8101011a015402d83f506ee155c0e88e470e4e072436a411d83b2097a02dc1010042016c08e81eb16f210c410891f314a107ae080802102b2023402a81eb141e393c9d486cb1666364485d90bd16c507ae0ac8101011a015485a8021033e253c21883b9042247cc0f2c24b03ca0fb453041e5a17a1dcc39981e508d242bc51241e5a436284208ec05b030e05640808021095207940d0811d229e08440ae8e4f0d961b446c887010f0a064412585570b761e0c2bc90d104ea3e9c6c590fc83cb04040ac808d00aa074472786cb1b2242f40c841d18042)) (q (ReplayFast.packedGroup 6 0x319a013c015001e282a010c00f000a165c013824b004206b407340218b2e034c029802080b7005468d8a6a80b3005468d8a6c80af042426c813b250e1d9402b86cf0dce05b202bc3f502760804943405584b21eda01cc7810f0e1e1435f87031f7e3d0c04940158052072c00a80390136019c0078209019a00140699317165d00e60e58054802b062c00a803903960334033800f000a319426c80d3004a16dc5af4055802a01260078ac68073120402e4027801e033a010c25910bd005601b800f02bd00467e98a0e801f003c0088a08801f00a4066800f006e004400283f50042009c76792ab1cc61acc09980e5002a2ebc9678bb4802b0084002800f005200440668027006e0fd4731813101ca3b3c358873323561acc35f92ab002a022c23980d300722d3426f90c51c6213041f08c7318f610ec314822d0bb6421c7584027804200a4066800f006e0054008800507ea3b3c73186b30d6204cc35f87332356009c0c48bb107723a7c0698039176d009e01b83f51cc604c49558597011611cc069818b0072012426f90c509823a9431480271906176c0894027877210ec013404983ea320201cc03707ea16dc047816900490086014800f1f062d2a00ac00f0052005401b80cd0072008495580491d9e307c60b8967012101260078015004238bc5a240218072003c00a8029019a00dc024802100aa30842ed8ecf25561ac460f9259135a0ee460c4055804200e400780150052033401b83f500aa42949558e6302662ec40eb8bb480ab00840248039001e005401480cd006e0fd423992ab1cc604c402a811b1aba03cc05782d900ae137c32e8b4e80af323c78485db0cb501562398b4d09be075c86280c1098100860248039001e005401480cd006e004400283f5032202448528079255609040bf86b303024d2435f8f7122c60082024cb2d19f2003a022cb9d1fc500e65a58029002a3e0c0074019a5aa3c045c8401180ce00540028597031600e400c804503fe08b42ed828305120044070835d00b601f2022c961001d00660c5917503fe165c00c40398b2e003c0c5810322ea07fc00cd14b077e147404282d10071005600c80150092062a00cc019008a003c0148057007a015428692d91d96042463f4057801e00a460b8057225a312202bc00f215e1cd493f8c1c80ab31dc00780291f021af408c8c72808b005400c804525622cb402a92d9168d015663987cb0051011600c805500ae00a400780d90212011202ac0150032015402bc17f00b239c40c3405580aa068432f8231001e053c0ba838b0e6a42ba02ac00f0052041c022803d043e199c0c78094808b003c0a7817500de3ed200cc019002a0114024d2cd1411011600c8015001e00a40228207253a28cc01e808f00de2922022c019002a03445044019802a00642cb81ad02b9006600781ab003205fc0078029215e1cd435f8f810185006600781ab012200640bf800f000a42bc39a86bf004208c408d8456804306840d2902c803305fc01490d50311005600a81a7001d005e6628f1b199d00562cb801900420ee419281db005a005400b83b30bba101c0228397041a4be44e18d37209a0aac25c858508fd01161ca85e70dba278c4ec40218032003c0028597004228cc67c8a508043011c8a58e9b077e0dfc99e92f91caa444c27c802121ae00e410187c70e8d00e61df88a3192e058a010c3bf1d36011c03f8085003e0e74488849307c100660078019266e0084007402d877241ac075839a8043027c0484019832a33e408f400f95023e34007802900722a0400c803b004208cc04e80f907ea00b2021d26f198500b62ed80cd00a23b3c35886b719fa1b9c68f80a50992091c07e8172803300e40078029005a006201cca811d0a0082014c005163100860078067000a00a40698021257600e4240803fa6b210ac433403980ba332c21592d710cd00860078029007200845518b448073155c0028a810052015401c8f8d000a2c7c58e8b17084208bc0648429013900e67c6863b163e2c5c2108072805b2a8c0c340299502003c0c58029005a12047c6859701ee2cf48528b82805b01746454029801e00b401c80cd000a019c06984d910d2394407c8f01086208bc7c6938300522cb201cc00f1f1a01742cb80f7183a1cec63f402d801e01547c68481000a165c07b802d0e762fa2016c00517a900a631d810b09b200e476786b30eba1fa469f8490804f38ec706402590da21942028868804704bc4c0885680230cf495a8024801f0114007801115020084504800520d24f347e790971d92084407c822b00461364598801d1679008e0028449084200141c4872f0e4e1dec3999111215e302a010c05d16950046007801102b900762838970802301dc7e780190842007400887e70342042c01640118322136421083f50aae00440c4401d800a02ea00cc05d0185004607f81331c2e4772007c045001e062c5048b450902001c540400f950201740618a1518ee001e7e7801c800b003c0038021000a4d9c5a040058046003c0108421002200fc0038159011a001401484810032165c2158027055a0964504859700c223041258b56804f0564008808d0052003c240842b0042108400380190b2e017c0bd4023804200440038027009100860ac8011011a008a003c007038a062a008c00f02b2001c010809b0052) (ReplayFast.packedGroup 6 0xa401f8dff007220843858020807303a45448b81142204240668ee48053452c74d860d085a104496580288037015c0c5800300b6006c014402d8072285a00dc3b9007a45dc0a8801b14f600b4501405b8316015c02cc3bf249d015e0068b44809b00fc02b8a90807f174489440258b8a009201ed1290b4604fa006c00d169d00e678d8a10801b00340018f2f1411003601c8387007a10ac0c59069001a2e3496b8b8309b21c2c47784e51721003601c818b20d23b241c3803d0856000c00681292176036c28391f911e1003607c81171b4e141c0068b8b16d613644b8400d870e10ac2698f1b24de003201ec0390006062c764909320d2048c01e8da7169900f6269813b1e362c2c0718b64807727cc5518a8c801b1714006403980064914540402d843a082a014cb4d1e362d1a00ec4d30276242a001cb41031646140014017819a2162003c0cd13e5000e0148b5b005a005c003802915062d7c00184d91d9203e400e803c805b00a40038aa3141500a65a58017000e00b4002803900522e5426c8005279a3b2407c801d16dd00a601481910baa050c6e98b910e162e0a014c4d9031610842ea93cd1d92141c20680f9071227ac3968e93005100e600b8a80805b00b454680d31f1a28541c3842b00a203348c388670d6648cc96b402d805a2a8c0018a03260201b450c8aa30006280c98084d9003a2832016caa313e500661df85d10815001e0038b40801f296c3858a568017012c4aa8ce520d5001e00580170316003c5a28f8d000d003e54383bf0bba102a005c00b1916002c00780d3037600fc0dd80d31f1a10c41178a1916da394407c81371a821adc05b86e710de37ec177830110c621841498064801f002c00b8a908017062c005800f1f1a00e46d38a0f019a00ec9558b76801f062c005801713f60334069842b26ba219a005c017001e175400580191f1a012c06980991a5a103407c822f016e285426480cd025a3c04436886f1a8215b435b886b0dce3abc0b9886106024e0a00cc00b002e2a32005c017001e17540058f8d0096034c04c8d2d201a103407c822f016e00646e9802394221c2c50b4019819a3c04014886e8017005c4f98019002e003c06680d30046033402884d9001600b4544400b8baa0fbc33784e506d2335c35283db0c2612fc219800a805b0ee47f440298c764e0a00cc01713e6034c00b800f003200a4547870b151100a626c85d5077204fc1b481dd009a08a47068399005a183420f83b1085a007c209904d09f6169c1408d531f6618d45478467223e1d6c2444019819a008a007c029003202247c6804b013234b411781290346003c97c90528053001400c804b013203e45c98f01143500660028a92802f00a45af92b90052062c00280590032016c02f85d51d22450400b405f800a334c671933d1e3633b202dc3bd0146384c66940198052006402d8a1880330164014818b00be01842ea801914d20f1c0668037255626b46674019831600a403085d5003229bc78d914114ed006601b8ecf0d62006492c8c82803300dc76786b10e6603349558cdf17a63aac81a808b0abe10cc0bc84fd0c960062030c00514f2338c066803725563b3c9cb8cec80bf01640148b7903160ee40ed40598052062c02c805f000a334c6758e9b077e136420f876519da1394473405f9d222de202cc029171a00a47c18a1880af015c78d8ce71f0629da02bccdb14de067466f402996824ae45a2818b0092015c014805900b6282202cca0311ea016202ecf831451016e07d8059806e4ab202acb771e362dc2014c18b005201545a280579d222d0202ac029000a2dec045818b22963a6c30680550a2a043402b40558316015402bc005171e01c499e8b851e362e4a02ac18b09020dfa014c049168a28240c58f83006e03345a592ab1b3e08945a18029169901260028b50807300145bd40298116046c6f78e0a80433e0c50b400f8bce3c32005c32f0e721d1423040058052003c002808d00ba0082002c05f000a2a040bb8b0500be003c54080050016062c5a58039168613ac32e4039849616fc0a3400f80be092c00283870902003a013c1091505005675d8baa80172d3c00a800b00432d2c002805f04960e1c007c00f0b2e10840aa401580be16ec12583f515021df410e8d33007215040e1400d91de23cc20288e2800b2d14006818b002a001484b914b077e16242054005801a00140134015831600342cb804900a9001600a800f000a165c68d80211421015600a8a088093002c74d914b0c1a02242f380ee807b2d4c08b8b068043031c07b400d9502017c68d8b47001a0084002800f007a00542cb8b41049601c41dc8e9f064a0154894840909723a9412c815b032d00f6006802100ae019c01e804880af165c010800d00ae24bc1e080591a36092c1fa8b35170208542df81e080b300842cb80570782003c0304057801e0084006806700de0164269813b250e015c36586cf00b61afc373816f1d8601ec28d8e2d057a4f04039cf1b16c901be00a800f14b63c6c52b40678bae44a201ecd1b15990036540802100be00348a585030efa2d3a006c00d00be008400a8d1b01522842006c00f000a017c010801500ce2a040558081021e00f40064067802a019c4f9400d801a06ec0f34067802a015c50b406196ba3c6c5ab405f801e2d02029cac70eca))) (q (q (ReplayFast.packedGroup 6 0x1e5409380030ab2005431a800b00320f843fe87ef26ba04cc017930d161d00663208009032615642f5847f082e4b2c9c5867f0365002e00281510f2a049c0698017036e241448d86910d2611640054017826604ec0f1805d17a1005600b800502a2003c2158795024e000c00481930ab23e742c68019002a070428981b9036200841f0801d035e0f1c0ea8313075600cc20d847f016218ac15482571e710086002815108561e5409388010ffa1fbc3f8935d21da00ba00ec3e1003a1784009866b08fe106c019902703be00c200ed2cb075a428a00cc5590012064c2c68565133a3abc1d280f507c21fdc40287fd0fde1fd42fc813302720bd44d440178006064c2ac90e12672195411b858d002b00140a8800f08561e5409380030ab20e941f087fd0fde2d049ae813302760054017400d801210d432984eb0019003e00181931c360022006c4a3094e244c209842e800b012404580030ab2064c1f0847b08e6003414e800d001e000c2ac808b07c211cc232872301ba0044002801716ee2a8c50b4017821613642ac808b07c2119409d8f0100423c8c50740058022042c00180090aca00147e7909720d208e400b80291e66010415940178216136409d8f1d16ae361401086e2802300445c58a15053e2dd2008c003001241a45c58f1d16fd003600780030ab2022c1f08465001a00440858023002e007400c855903261c8c7c18a6d051a3aac1e886bd016900662ac808b07c211cc23d80b30031007600187230ab2022c1f0846508f611cc0068011001e042c011801709b2064c4ff828d0b1a18d400c8af11d561ac43ad81cf092200d47294019832600242ac858d20c60e5a00bc0031e0200044f94011801a003c17380030ab2022c1f084730e46008c0088af914e60a3401b83d104220112008c9810039003600780030ab2022c1f084650e460064085800d004e00447908016804f000c391855901160f84232800f00320034085847b004e3c845bb40278006003408584d905ce00240c9855915da10846fb875b0ebe1cac3a1802b15be0d440138aed25960ef421984450712117c0628549138100ae00481930ab24b34013ceab15e1003608584d902763c04000800d004e27ea000c13b09b21d9409280211f021b8c000816d1cd500360858009032600ac8b6800c805704ec26c80279bee00843ad401980061c8c2ac808b07c211942398019001d00861f9819319fa1cfc05384b5048e198c79c401985ce260400c8b8b003b3c0450a401997160b9c4c0812f00060024269813b00322d6c6c28b751ada2a3200cc42b259a3c74021887e802327fc5518aec801f000c2ac80090e460074008800f009600ac5b5870b16ca0a344aa400f8022007400c800f00060024391803d15462822008c01d0032000c2ac800901160f84239847b0e46004401f802116d619540598ffa80431c2c01c4011802200845474011804e04947c18010804f00ec543401d8006156404583e108e61c8c00e8c89004e012c0158b68804f007400c80030ab2022c1f084732676298c14f8cb8803b006400780030ab2002404583e108e611943918193004e00fc00e802d14e633640f982c4805b3c7453580cd006e4aaa013c0030ab2022c1f0847300322a3450a8b7516d24ce432a821103063fea00cc00f00061564004808b07c211cc23d84650e46006483482a516d63c745b240198006002401281930032009c547915d16ed009e385802715122dc49378764804f04ec21592cb077a26e421984bd009e4d744b2401980322da2012d14b1d36145c216401980062a345ba8ebb267208dc59c400f8006156404583e108ca1c8c00c800f004a4cec5a98b6b04663a14788809d006a03e47808f3314bd00962ac808b07c211cc5b4855901160f84239872304764c0408b914f14b232ac14f8c9c801f0064001855901160f842398723005a003c5b589811e022832007c0030ab2022c1f0847308f6064c391800f004a0a3432d8b5c801f000c2ac800901160f84239847b03261c8c012828d0cb6009c780803f001d0096001855921c20092016c0190006156404583e108e61c8c0168b6b13023c04531402d8006156404583e108e6000c2ac90e116b50066001855901160f842398723004600647e782a516a50066001800900320094966869500e62daa012c38500a50066001800916b64b3434a801916d5008e2ac8009051a452a00ecaf91e3a2bba00dc0cb02d6002a001c0030091006678d8cbc802f3e0c533400d8e162b9a005c90b12c6059c48e40038316369c00d818b001a000c01e8019002e00745c88a19171a3c0438580f902162e0c5b682350015007600b818b0036000c006803d003200740118b4d225e1b3439b9121168d008e0118a14803b005c0c5801b0006003401e801901a6012c04483b912aa41ac306842d082610441f083af0b46101c2648a09019a009200bc18b0036000c006803d0032034c9aa8151003a2e4450c813b002d007602685d109d600b4066801d16221714099890c809b0ee4927403d96ee134c09d8029141e0144066912f1e021b3436780f90d6a1b9c0b8835116c642e459981e900d100a683480548037062c6d3818b00ae006c5488b91005201345c693851d3500a600d8b9100ae062c0148f1b170500a61dc805901a606ec432401b80ae062c00182610036) (ReplayFast.packedGroup 3 0x22400383e08017000c000800500160034007d33b02510036005800502a2000c2ac800101120f8423281931d8e3b2476283a501a608241e8858d0476003406f898d15460042006c06b0d221a4c00d400b80061564000808907c2001c0068002800f12540d940018006006400281510016003c3ca81270006156400980d3002e1fbc48283e1019a001c2328a150002285a009c0090326156435c80251d22011c8a583bf125e3a6c2f685e1002606a4209868d0cfe0f847ce823d05ca007c04183288017000c00c800a80370584482801b123100666d38008802b15640c9858d0d461a741658144801700140a8800f0856)) (q (ReplayFast.packedGroup 1 0x240038e508013000c2ac800101120f84002800b08da003c00180010016002476481930ab24194272866f078e16ac00a85310c9a018a003c00f0ab2) (ReplayFast.packedGroup 0 0x1240c58dd71632012400280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26573 : (runProg 6 (evenMask 217) (s26573,get4 s26573 0) p26573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h71 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u7 := (R (R (R (R (R Z7040 u10 10) u21 21) u71 71) u74 74) u85 85)
  have u52 := (R (R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85) u116 116)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s26573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4174,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z6728,Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u36 36),Z7442,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z190 u72 72),(R (R Z4760 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1249,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1249,Z1249⟩,⟨Z2329,(R (R Z7600 u21 21) u85 85),Z2329,Z2329⟩,(R u128 Z3294 128)⟩,⟨⟨Z679,(R (R Z4899 u8 8) u72 72),Z679,Z679⟩,⟨Z1513,(R (R Z7173 u10 10) u74 74),Z1513,Z1513⟩,Z2537,Z3550⟩,⟨⟨Z819,(R Z5379 u36 36),Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7260 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2781,Z3820⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4356,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z6768,Z1113,Z1113⟩,⟨(R u44 Z2128 44),(R (R Z7498 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R Z4788 u8 8) u72 72),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1379 91),Z6924,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),Z7649,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3313 128)⟩,⟨⟨Z713,(R Z5078 u36 36),Z713,Z713⟩,⟨Z1544,(R (R Z7193 u10 10) u74 74),Z1544,Z1544⟩,(R Z2589 u116 116),Z3615⟩,⟨⟨Z898,(R Z5547 u36 36),Z898,Z898⟩,⟨Z1765,Z7308,Z1765,Z1765⟩,Z2830,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4624,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u85 85),Z6803,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2214,Z7526,Z2214,Z2214⟩,(R u128 Z3186 128)⟩,⟨⟨(R u91 Z554 91),(R (R Z4817 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z6954,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2430 u103 103),Z7733,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3375⟩,⟨⟨(R u7 Z744 7),(R Z5128 u36 36),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2651 52),Z3663⟩,⟨⟨Z928,(R Z5713 u36 36),Z928,Z928⟩,⟨(R (R Z1865 u108 108) u116 116),Z7338,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2869,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4738 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z6830,Z1201,Z1201⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7569 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3209⟩,⟨⟨Z621,(R (R Z4857 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1496 u89 89),Z6979,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u128 Z2464 128),Z7789,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3465⟩,⟨⟨Z783,Z5201,Z783,Z783⟩,⟨(R u128 Z1641 128),(R (R Z7236 u10 10) u74 74),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u101 Z2740 101),Z3746⟩,⟨⟨Z985,(R Z5783 u36 36),Z985,Z985⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7408,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z2915 57),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4256,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u116 116),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7450,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4765 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1253 u72 72),(R (R Z6908 u10 10) u74 74),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2350 u38 38),(R (R Z7618 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3298 128)⟩,⟨⟨Z686,Z4914,Z686,Z686⟩,⟨Z1517,(R (R Z7177 u10 10) u74 74),Z1517,Z1517⟩,(R u52 Z2554 52),Z3566⟩,⟨⟨Z826,Z5405,Z826,Z826⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7269 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2792,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4448,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,Z6774,Z1132,Z1132⟩,⟨(R Z2164 u108 108),Z7503,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R (R Z4795 u8 8) u72 72),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1388 91),(R (R Z6933 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z7657,Z2382,Z2382⟩,Z3317⟩,⟨⟨(R Z720 u74 74),Z5085,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1549,(R (R Z7199 u10 10) u74 74),Z1549,Z1549⟩,(R Z2593 u116 116),Z3633⟩,⟨⟨Z909,Z5596,Z909,Z909⟩,⟨Z1799,Z7314,Z1799,Z1799⟩,Z2845,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1154 7),(R (R Z6809 u21 21) u85 85),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7533,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3193⟩,⟨⟨Z560,(R (R Z4822 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1426 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,Z7754,Z2435,Z2435⟩,Z3382⟩,⟨⟨Z754,Z5141,Z754,Z754⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2658 52),Z3670⟩,⟨⟨Z932,(R Z5757 u36 36),Z932,Z932⟩,⟨(R (R Z1869 u108 108) u116 116),Z7356,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u52 Z2878 52),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4744 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1210,Z6845,Z1210,Z1210⟩,⟨(R u37 Z2285 37),(R (R Z7575 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z651,(R (R (R Z4863 u8 8) u36 36) u72 72),Z651,Z651⟩,⟨Z1501,Z6993,Z1501,Z1501⟩,⟨(R u128 Z2471 128),Z7835,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3475⟩,⟨⟨Z790,Z5292,Z790,Z790⟩,⟨(R u128 Z1647 128),(R (R Z7242 u10 10) u74 74),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2755,Z3754⟩,⟨⟨Z1001,Z5803,Z1001,Z1001⟩,⟨(R u37 (R u7 Z1962 7) 37),(R (R Z7414 u21 21) u85 85),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2933 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,(R (R Z6755 u10 10) u74 74),Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z7480,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4775 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1351,(R (R Z6914 u10 10) u74 74),Z1351,Z1351⟩,⟨(R Z2355 u38 38),(R (R Z7625 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3302 128)⟩,⟨⟨Z699,(R Z5013 u36 36),Z699,Z699⟩,⟨Z1528,(R (R Z7183 u10 10) u74 74),Z1528,Z1528⟩,Z2573,Z3577⟩,⟨⟨(R u65 Z859 65),Z5431,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1752,(R (R Z7284 u10 10) u74 74),Z1752,Z1752⟩,(R Z2803 u102 102),Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1136,Z6788,Z1136,Z1136⟩,⟨(R (R Z2169 u74 74) u108 108),Z7509,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4800 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1396 27),Z6940,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,Z7679,Z2403,Z2403⟩,Z3351⟩,⟨⟨Z724,(R Z5092 u36 36),Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R Z7204 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632,Z3641⟩,⟨⟨Z916,(R Z5610 u36 36),Z916,Z916⟩,⟨(R Z1813 u103 103),(R (R Z7323 u21 21) u85 85),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2857 u103 103),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1170 u21 21),(R (R Z6815 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2229 44),Z7541,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u128 Z3197 128)⟩,⟨⟨Z608,(R (R Z4834 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1430 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2440 44),Z7761,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3388⟩,⟨⟨(R Z772 u71 71),Z5158,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1620,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z1620,Z1620⟩,(R u52 (R Z2670 u36 36) 52),Z3694⟩,⟨⟨(R u27 Z941 27),(R Z5763 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),Z7383,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u128 Z2893 128),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4751 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1219,Z6860,Z1219,Z1219⟩,⟨(R u101 Z2310 101),(R (R Z7586 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3246 128)⟩,⟨⟨Z666,(R (R Z4870 u8 8) u72 72),Z666,Z666⟩,⟨Z1505,Z7004,Z1505,Z1505⟩,(R u128 Z2481 128),Z3496⟩,⟨⟨(R Z802 u8 8),Z5354,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u128 Z1651 128),(R (R Z7248 u10 10) u74 74),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2768,Z3799⟩,⟨⟨(R u52 Z1007 52),Z5863,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1972 37),(R (R Z7421 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,(R (R Z6761 u10 10) u74 74),Z1109,Z1109⟩,⟨(R u121 Z2106 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3105⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4781 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6920,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2367,Z7643,Z2367,Z2367⟩,(R u128 Z3307 128)⟩,⟨⟨Z706,Z5062,Z706,Z706⟩,⟨Z1538,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z1538,Z1538⟩,Z2585,Z3589⟩,⟨⟨Z883,Z5462,Z883,Z883⟩,⟨(R Z1760 u102 102),Z7297,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2811,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4562 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z6797,Z1140,Z1140⟩,⟨(R u44 Z2179 44),Z7520,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3175⟩,⟨⟨(R u91 Z544 91),(R (R Z4809 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z6947,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,Z7691,Z2409,Z2409⟩,Z3357⟩,⟨⟨(R u7 Z732 7),Z5116,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u27 Z1570 27),(R (R Z7209 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2644 u116 116) u123 123),Z3647⟩,⟨⟨Z922,Z5677,Z922,Z922⟩,⟨Z1845,Z7333,Z1845,Z1845⟩,Z2862,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4734 u8 8) u72 72),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6823,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2236 44),Z7558,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3201⟩,⟨⟨(R Z616 u108 108),(R (R Z4845 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1483,Z6972,Z1483,Z1483⟩,⟨(R u44 Z2448 44),Z7782,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3443⟩,⟨⟨Z777,Z5180,Z777,Z777⟩,⟨(R Z1631 u64 64),(R (R Z7230 u10 10) u74 74),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u101 Z2729 101),Z3729⟩,⟨⟨(R u91 Z973 91),(R Z5775 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z7400,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 Z2900 128),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4756 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1227 u8 8),Z6881,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2317 101),(R (R Z7592 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3257⟩,⟨⟨Z671,(R (R Z4887 u8 8) u72 72),Z671,Z671⟩,⟨Z1509,Z7022,Z1509,Z1509⟩,(R u121 Z2523 121),Z3540⟩,⟨⟨Z809,(R Z5375 u36 36),Z809,Z809⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7254 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2777 u38 38),Z3814⟩,⟨⟨Z1018,Z6720,Z1018,Z1018⟩,⟨(R (R Z2032 u36 36) u38 38),Z7429,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2952 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z6748 u10 10) u74 74),Z1032,Z1032⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7445,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z191,(R (R Z4761 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1250 u72 72),(R (R Z6905 u10 10) u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2332,(R (R Z7602 u21 21) u85 85),Z2332,Z2332⟩,(R u128 Z3295 128)⟩,⟨⟨Z680,(R (R Z4901 u8 8) u72 72),Z680,Z680⟩,⟨Z1514,(R (R Z7174 u10 10) u74 74),Z1514,Z1514⟩,Z2541,Z3551⟩,⟨⟨Z822,(R Z5380 u36 36),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7262 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2783,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4360,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z6769,Z1114,Z1114⟩,⟨(R Z2142 u10 10),(R (R Z7499 u21 21) u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1380 91),Z6926,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),Z7650,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u128 Z3314 128)⟩,⟨⟨Z717,Z5082,Z717,Z717⟩,⟨Z1545,(R (R Z7194 u10 10) u74 74),Z1545,Z1545⟩,(R Z2590 u116 116),Z3616⟩,⟨⟨Z901,Z5552,Z901,Z901⟩,⟨(R Z1786 u36 36),Z7309,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2833,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u85 85),(R (R Z6806 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7528,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u91 Z555 91),(R (R Z4819 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z6956,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2432 u103 103),Z7735,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3376⟩,⟨⟨Z747,Z5131,Z747,Z747⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2652 52),Z3665⟩,⟨⟨Z929,Z5736,Z929,Z929⟩,⟨(R Z1866 u108 108),Z7343,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u52 Z2871 52),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4739 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,Z6833,Z1202,Z1202⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7570 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3211⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6982,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2465,Z7794,Z2465,Z2465⟩,Z3469⟩,⟨⟨Z784,Z5261,Z784,Z784⟩,⟨(R u128 Z1642 128),(R (R Z7238 u10 10) u74 74),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2748 u85 85),Z3747⟩,⟨⟨Z989,Z5790,Z989,Z989⟩,⟨(R u37 Z1959 37),(R (R Z7411 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4264,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1039 u116 116),(R (R Z6752 u10 10) u74 74),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7458,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4766 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1329 u25 25),(R (R Z6909 u10 10) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2351 u38 38),(R (R Z7620 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3299 128)⟩,⟨⟨Z687,Z4930,Z687,Z687⟩,⟨Z1518,(R (R Z7179 u10 10) u74 74),Z1518,Z1518⟩,(R u52 Z2556 52),Z3569⟩,⟨⟨(R Z827 u72 72),Z5408,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7278 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2797,Z3841⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4456,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,Z6776,Z1133,Z1133⟩,⟨(R (R Z2165 u74 74) u108 108),Z7504,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4796 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1390 91),Z6935,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,Z7673,Z2389,Z2389⟩,Z3322⟩,⟨⟨Z721,Z5089,Z721,Z721⟩,⟨Z1550,(R (R Z7200 u10 10) u74 74),Z1550,Z1550⟩,Z2594,Z3635⟩,⟨⟨Z910,Z5601,Z910,Z910⟩,⟨Z1801,Z7315,Z1801,Z1801⟩,(R Z2853 u103 103),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1158 7),(R (R Z6810 u21 21) u85 85),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 Z2224 44),Z7536,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3194⟩,⟨⟨Z565,(R (R Z4823 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1427 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),Z7756,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3384⟩,⟨⟨Z757,Z5146,Z757,Z757⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2660 52),Z3689⟩,⟨⟨Z933,(R Z5758 u36 36),Z933,Z933⟩,⟨(R (R Z1870 u108 108) u116 116),Z7357,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u128 Z2887 128),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4745 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1212,Z6850,Z1212,Z1212⟩,⟨(R u37 Z2291 37),(R (R Z7578 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3239 128)⟩,⟨⟨Z654,(R (R (R Z4864 u8 8) u36 36) u72 72),Z654,Z654⟩,⟨Z1502,Z6995,Z1502,Z1502⟩,⟨(R u128 Z2475 128),Z7840,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3489⟩,⟨⟨Z796,Z5331,Z796,Z796⟩,⟨(R u128 Z1648 128),(R (R Z7243 u10 10) u74 74),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2758,Z3756⟩,⟨⟨(R u52 Z1002 52),Z5853,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1969 37),(R (R Z7415 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4296,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1106,(R (R Z6756 u10 10) u74 74),Z1106,Z1106⟩,⟨(R u121 Z2096 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4777 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6915 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2356,(R (R Z7630 u21 21) u85 85),Z2356,Z2356⟩,(R u128 Z3303 128)⟩,⟨⟨Z700,(R Z5014 u36 36),Z700,Z700⟩,⟨Z1532,(R (R Z7185 u10 10) u74 74),Z1532,Z1532⟩,Z2574,Z3579⟩,⟨⟨(R u65 Z866 65),Z5432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1754,(R (R Z7285 u10 10) u74 74),Z1754,Z1754⟩,(R Z2804 u102 102),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4551,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z6793 u21 21) u85 85),Z1137,Z1137⟩,⟨Z2170,Z7512,Z2170,Z2170⟩,Z3155⟩,⟨⟨(R u27 Z518 27),(R (R Z4801 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z6941,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,Z7680,Z2404,Z2404⟩,Z3352⟩,⟨⟨(R u7 Z726 7),Z5095,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u27 Z1559 27),(R (R Z7205 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2639,Z3642⟩,⟨⟨Z918,Z5636,Z918,Z918⟩,⟨(R Z1814 u103 103),(R (R Z7324 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2858 u103 103),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z6816 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u44 Z2230 44),Z7552,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u128 Z3198 128)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4836 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6966 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u44 Z2442 44),Z7766,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3390⟩,⟨⟨(R Z774 u71 71),Z5175,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1628 u64 64),(R (R Z7227 u10 10) u74 74),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u52 (R Z2673 u36 36) 52),Z3696⟩,⟨⟨(R u27 Z954 27),(R Z5765 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z7389,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u128 Z2894 128),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4752 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1224 u8 8),Z6869,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2311 101),(R (R Z7588 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3247 128)⟩,⟨⟨Z668,(R (R Z4872 u8 8) u72 72),Z668,Z668⟩,⟨Z1506,Z7007,Z1506,Z1506⟩,(R Z2483 u108 108),Z3527⟩,⟨⟨(R Z803 u8 8),(R Z5363 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u128 Z1652 128),(R (R Z7249 u10 10) u74 74),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2771,Z3810⟩,⟨⟨(R u52 Z1008 52),(R (R Z6714 u10 10) u74 74),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7424,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,Z2946,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R (R Z6762 u10 10) u74 74),Z1110,Z1110⟩,⟨(R u121 Z2109 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4785 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6921,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2368,Z7644,Z2368,Z2368⟩,(R u128 Z3309 128)⟩,⟨⟨Z707,Z5064,Z707,Z707⟩,⟨Z1539,(R (R Z7190 u10 10) u74 74),Z1539,Z1539⟩,Z2586,Z3596⟩,⟨⟨Z888,(R Z5464 u36 36),Z888,Z888⟩,⟨(R Z1761 u102 102),Z7299,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2813,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4592,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z6798,Z1141,Z1141⟩,⟨Z2207,Z7522,Z2207,Z2207⟩,Z3178⟩,⟨⟨(R u91 Z546 91),(R (R Z4811 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),Z6949,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z7695,Z2414,Z2414⟩,Z3359⟩,⟨⟨(R u7 Z733 7),Z5120,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1580 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2645 u116 116) u123 123),Z3649⟩,⟨⟨Z924,Z5691,Z924,Z924⟩,⟨Z1848,Z7334,Z1848,Z1848⟩,Z2863,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4735 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6824,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2239 44),Z7564,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3202⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4846 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1489,Z6973,Z1489,Z1489⟩,⟨Z2450,Z7784,Z2450,Z2450⟩,Z3446⟩,⟨⟨Z778,Z5184,Z778,Z778⟩,⟨(R Z1632 u64 64),(R (R Z7232 u10 10) u74 74),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u101 Z2732 101),Z3742⟩,⟨⟨(R u91 Z977 91),(R Z5776 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),Z7401,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2901,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4757 u8 8) u72 72),Z187,Z187⟩,⟨Z1240,(R (R Z6901 u10 10) u74 74),Z1240,Z1240⟩,⟨(R u101 Z2320 101),(R (R Z7594 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3263 u123 123)⟩,⟨⟨Z673,(R (R Z4890 u8 8) u72 72),Z673,Z673⟩,⟨Z1510,Z7024,Z1510,Z1510⟩,(R u121 Z2525 121),Z3542⟩,⟨⟨Z813,(R Z5376 u36 36),Z813,Z813⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7255 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨Z1021,Z6721,Z1021,Z1021⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7434,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2953 57),(R Z4150 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4182,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1036,(R (R Z6749 u10 10) u74 74),Z1036,Z1036⟩,⟨Z2054,Z7447,Z2054,Z2054⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z192 u72 72),(R (R Z4762 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z6906 u10 10) u74 74),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2345,(R (R Z7606 u21 21) u85 85),Z2345,Z2345⟩,(R u128 Z3296 128)⟩,⟨⟨Z681,Z4904,Z681,Z681⟩,⟨Z1515,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z1515,Z1515⟩,(R u52 Z2552 52),Z3563⟩,⟨⟨(R Z824 u72 72),Z5403,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7263 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2784,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z6770,Z1115,Z1115⟩,⟨Z2148,Z7501,Z2148,Z2148⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R Z4793 u8 8) u72 72),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1381 91),Z6927,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),Z7654,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u128 Z3315 128)⟩,⟨⟨(R Z718 u74 74),Z5083,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1546,(R (R Z7196 u10 10) u74 74),Z1546,Z1546⟩,(R Z2591 u116 116),Z3620⟩,⟨⟨Z905,Z5587,Z905,Z905⟩,⟨(R Z1787 u36 36),Z7310,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2837,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1146 u85 85),(R (R Z6807 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7529,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u91 Z557 91),(R (R Z4820 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z6957,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2433 u103 103),Z7738,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3378⟩,⟨⟨Z751,Z5136,Z751,Z751⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2654 52),Z3666⟩,⟨⟨Z930,(R Z5754 u36 36),Z930,Z930⟩,⟨(R Z1867 u116 116),Z7347,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u52 Z2872 52),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,Z6842,Z1206,Z1206⟩,⟨Z2276,(R (R Z7572 u21 21) u85 85),Z2276,Z2276⟩,Z3225⟩,⟨⟨(R Z643 u5 5),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6986,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u128 Z2469 128),Z7810,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3470⟩,⟨⟨Z787,(R Z5268 u36 36),Z787,Z787⟩,⟨Z1643,(R (R Z7239 u10 10) u74 74),Z1643,Z1643⟩,Z2753,Z3749⟩,⟨⟨Z992,Z5796,Z992,Z992⟩,⟨(R u37 Z1960 37),(R (R Z7412 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2931 121),(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4275 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u116 116),(R (R Z6753 u10 10) u74 74),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7462,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2980 121)⟩,⟨⟨Z247,(R (R Z4768 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6911 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2353 u38 38),(R (R Z7621 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3300 128)⟩,⟨⟨Z691,Z4933,Z691,Z691⟩,⟨Z1519,(R (R Z7180 u10 10) u74 74),Z1519,Z1519⟩,(R u52 Z2557 52),Z3572⟩,⟨⟨(R Z828 u72 72),Z5409,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7280 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2800 u102 102),Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,Z6782,Z1134,Z1134⟩,⟨(R (R Z2166 u74 74) u108 108),Z7506,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4797 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6936,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2392,Z7675,Z2392,Z2392⟩,Z3326⟩,⟨⟨(R Z722 u74 74),Z5090,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z1552,Z1552⟩,(R u52 Z2600 52),Z3637⟩,⟨⟨Z913,Z5606,Z913,Z913⟩,⟨Z1811,Z7317,Z1811,Z1811⟩,(R Z2855 u103 103),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1167 7),(R (R Z6812 u21 21) u85 85),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 Z2226 44),Z7537,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u44 Z583 44),(R (R Z4826 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1428 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,Z7757,Z2437,Z2437⟩,Z3385⟩,⟨⟨Z760,(R Z5153 u36 36),Z760,Z760⟩,⟨(R u91 Z1598 91),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2662 52),Z3690⟩,⟨⟨Z934,(R Z5760 u36 36),Z934,Z934⟩,⟨(R u37 Z1879 37),Z7359,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2888,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4747 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1214,Z6851,Z1214,Z1214⟩,⟨(R u101 Z2304 101),(R (R Z7582 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z3240 128)⟩,⟨⟨Z656,(R (R (R Z4865 u8 8) u36 36) u72 72),Z656,Z656⟩,⟨Z1503,Z6996,Z1503,Z1503⟩,⟨Z2476,Z7846,Z2476,Z2476⟩,Z3491⟩,⟨⟨(R Z799 u8 8),(R Z5342 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1649,(R (R Z7245 u10 10) u74 74),Z1649,Z1649⟩,Z2764,Z3757⟩,⟨⟨(R u52 Z1004 52),Z5854,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1970 37),(R (R Z7417 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R Z6758 u10 10) u74 74),Z1107,Z1107⟩,⟨(R u121 Z2100 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4778 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1355 u89 89),Z6917,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2359,Z7633,Z2359,Z2359⟩,(R u128 Z3304 128)⟩,⟨⟨Z701,(R Z5018 u36 36),Z701,Z701⟩,⟨Z1534,(R (R Z7186 u10 10) u74 74),Z1534,Z1534⟩,Z2577,Z3586⟩,⟨⟨(R u65 Z872 65),Z5441,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1758,(R (R Z7290 u10 10) u74 74),Z1758,Z1758⟩,(R Z2805 u102 102),Z3873⟩⟩,⟨⟨⟨Z35,(R Z4556 u36 36),Z35,Z35⟩,⟨Z1138,Z6794,Z1138,Z1138⟩,⟨(R u44 Z2172 44),Z7516,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3158⟩,⟨⟨(R u27 Z531 27),(R (R Z4802 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z6944,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,Z7685,Z2406,Z2406⟩,Z3353⟩,⟨⟨Z728,Z5100,Z728,Z728⟩,⟨(R u27 Z1560 27),(R (R Z7206 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2641 u116 116) u123 123),Z3644⟩,⟨⟨Z920,Z5656,Z920,Z920⟩,⟨Z1815,(R (R Z7327 u21 21) u85 85),Z1815,Z1815⟩,Z2859,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4720,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1183,Z6819,Z1183,Z1183⟩,⟨(R u44 Z2233 44),Z7554,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u128 Z3199 128)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4838 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1470 u25 25),(R (R Z6968 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2444,Z7771,Z2444,Z2444⟩,Z3405⟩,⟨⟨(R Z775 u71 71),Z5178,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1629 u64 64),(R (R Z7228 u10 10) u74 74),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2700,Z3710⟩,⟨⟨(R u91 Z967 91),(R Z5770 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7398 u21 21) u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2895,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4753 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1225 u8 8),Z6871,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2313 101),(R (R Z7589 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3251⟩,⟨⟨Z669,(R (R Z4874 u8 8) u72 72),Z669,Z669⟩,⟨Z1507,Z7010,Z1507,Z1507⟩,(R u121 Z2516 121),Z3536⟩,⟨⟨Z804,Z5367,Z804,Z804⟩,⟨Z1653,(R (R Z7251 u10 10) u74 74),Z1653,Z1653⟩,(R Z2774 u38 38),Z3811⟩,⟨⟨(R u52 Z1009 52),Z6717,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z7426,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u57 Z2947 57),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z6766 u21 21) u85 85),Z1111,Z1111⟩,⟨Z2112,(R (R Z7495 u21 21) u85 85),Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4786 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u27 Z1363 27),Z6922,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z7646,Z2374,Z2374⟩,(R u128 Z3311 128)⟩,⟨⟨Z711,Z5066,Z711,Z711⟩,⟨Z1540,(R (R Z7191 u10 10) u74 74),Z1540,Z1540⟩,Z2587,Z3613⟩,⟨⟨Z894,(R Z5466 u36 36),Z894,Z894⟩,⟨Z1762,Z7301,Z1762,Z1762⟩,Z2821,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u85 85),Z6800,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2209,Z7523,Z2209,Z2209⟩,(R Z3180 u64 64)⟩,⟨⟨(R u91 Z548 91),(R (R Z4815 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1420,Z6950,Z1420,Z1420⟩,⟨Z2415,Z7699,Z2415,Z2415⟩,Z3372⟩,⟨⟨(R u7 Z739 7),Z5125,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1584 91),(R (R Z7212 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2648 52),Z3651⟩,⟨⟨Z925,(R Z5708 u36 36),Z925,Z925⟩,⟨Z1851,Z7335,Z1851,Z1851⟩,(R u52 Z2865 52),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4736 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u71 71),Z6826,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2242 44),(R (R Z7567 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3203⟩,⟨⟨Z618,(R (R Z4847 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1494 u85 85) u89 89),Z6974,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u44 Z2453 44),Z7785,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3456⟩,⟨⟨Z780,Z5187,Z780,Z780⟩,⟨Z1634,(R (R Z7233 u10 10) u74 74),Z1634,Z1634⟩,(R u101 Z2734 101),Z3743⟩,⟨⟨(R u91 Z980 91),(R Z5779 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),Z7405,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 Z2905 128),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1245,(R (R Z6902 u10 10) u74 74),Z1245,Z1245⟩,⟨(R u101 Z2322 101),(R (R Z7595 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3291 128)⟩,⟨⟨Z674,(R (R Z4891 u8 8) u72 72),Z674,Z674⟩,⟨Z1511,Z7025,Z1511,Z1511⟩,(R u121 Z2529 121),Z3545⟩,⟨⟨Z815,(R Z5377 u36 36),Z815,Z815⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7257 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2779 u38 38),Z3817⟩,⟨⟨Z1026,Z6722,Z1026,Z1026⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7435,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2955 57),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4214 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1037 u116 116),(R (R Z6750 u10 10) u74 74),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2058 u102 102) u103 103),Z7448,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z4764 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1252 u72 72),(R (R Z6907 u10 10) u74 74),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2348,(R (R Z7607 u21 21) u85 85),Z2348,Z2348⟩,(R u128 Z3297 128)⟩,⟨⟨Z685,Z4910,Z685,Z685⟩,⟨Z1516,(R (R Z7176 u10 10) u74 74),Z1516,Z1516⟩,(R u52 Z2553 52),Z3564⟩,⟨⟨(R Z825 u72 72),Z5404,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1712,(R (R Z7266 u10 10) u74 74),Z1712,Z1712⟩,Z2790,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4387,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u21 21),Z6773,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2160,Z7502,Z2160,Z2160⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4794 u8 8) u72 72),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1387 91),Z6932,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2381 u102 102),Z7655,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u128 Z3316 128)⟩,⟨⟨(R Z719 u74 74),Z5084,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1548,(R (R Z7197 u10 10) u74 74),Z1548,Z1548⟩,Z2592,Z3632⟩,⟨⟨Z906,Z5591,Z906,Z906⟩,⟨(R Z1788 u36 36),Z7312,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2843,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4664,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z6808 u21 21) u85 85),Z1148,Z1148⟩,⟨(R (R Z2220 u108 108) u123 123),Z7531,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3192⟩,⟨⟨(R u91 Z558 91),(R (R Z4821 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2434 u103 103),Z7743,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3380⟩,⟨⟨Z753,(R Z5138 u36 36),Z753,Z753⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2656 52),Z3668⟩,⟨⟨Z931,(R Z5755 u36 36),Z931,Z931⟩,⟨(R (R Z1868 u108 108) u116 116),Z7354,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2875,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4742 u8 8) u72 72),Z141,Z141⟩,⟨Z1208,Z6843,Z1208,Z1208⟩,⟨(R u37 Z2278 37),(R (R Z7573 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z648,(R (R (R Z4861 u8 8) u36 36) u72 72),Z648,Z648⟩,⟨Z1500,Z6992,Z1500,Z1500⟩,⟨Z2470,Z7834,Z2470,Z2470⟩,Z3472⟩,⟨⟨Z789,Z5282,Z789,Z789⟩,⟨Z1646,(R (R Z7240 u10 10) u74 74),Z1646,Z1646⟩,Z2754,Z3750⟩,⟨⟨(R u52 Z999 52),Z5798,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1961 37),(R (R Z7413 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2932 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4288,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u116 116),(R (R Z6754 u10 10) u74 74),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2062 u72 72) u103 103),Z7474,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1344,(R (R Z6912 u10 10) u74 74),Z1344,Z1344⟩,⟨(R Z2354 u38 38),(R (R Z7624 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z694 u10 10),Z5005,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1520,(R (R Z7182 u10 10) u74 74),Z1520,Z1520⟩,Z2560,Z3575⟩,⟨⟨(R Z829 u72 72),Z5412,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1737 u38 38),(R (R Z7281 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2802 u102 102),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,Z6787,Z1135,Z1135⟩,⟨(R (R Z2167 u74 74) u108 108),Z7507,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4799 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z6938,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,Z7676,Z2398,Z2398⟩,Z3341⟩,⟨⟨(R Z723 u74 74),Z5091,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1554 27),(R (R Z7203 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2604 52),Z3639⟩,⟨⟨Z914,(R Z5608 u36 36),Z914,Z914⟩,⟨(R Z1812 u103 103),(R (R Z7322 u21 21) u85 85),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2856 u103 103),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨(R u7 Z1168 7),(R (R Z6813 u21 21) u85 85),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u44 Z2227 44),Z7540,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u128 Z3196 128)⟩,⟨⟨Z596,(R (R Z4827 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1429 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z7760,Z2439,Z2439⟩,Z3386⟩,⟨⟨(R Z771 u71 71),(R Z5154 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1606,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z1606,Z1606⟩,(R u52 Z2665 52),Z3691⟩,⟨⟨Z935,(R Z5761 u36 36),Z935,Z935⟩,⟨(R u37 Z1880 37),Z7371,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2889,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4749 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1216,Z6853,Z1216,Z1216⟩,⟨(R u101 Z2307 101),(R (R Z7585 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3245 128)⟩,⟨⟨Z665,(R (R Z4869 u8 8) u72 72),Z665,Z665⟩,⟨Z1504,Z7003,Z1504,Z1504⟩,(R u128 Z2477 128),Z3495⟩,⟨⟨(R Z801 u8 8),(R Z5353 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u128 Z1650 128),(R (R Z7246 u10 10) u74 74),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2766,Z3763⟩,⟨⟨(R u52 Z1005 52),Z5857,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z7420 u21 21) u85 85),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u121 Z2942 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z6759 u10 10) u74 74),Z1108,Z1108⟩,⟨(R u121 Z2102 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z294 u72 72),(R (R Z4780 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6919 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2362,Z7640,Z2362,Z2362⟩,(R u128 Z3306 128)⟩,⟨⟨Z705,Z5023,Z705,Z705⟩,⟨Z1535,(R (R Z7188 u10 10) u74 74),Z1535,Z1535⟩,Z2584,Z3587⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5443,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1759 u102 102),Z7296,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2806,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4560 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z6796,Z1139,Z1139⟩,⟨(R u44 Z2175 44),Z7519,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3166⟩,⟨⟨(R u91 Z541 91),(R (R Z4807 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),(R (R Z6946 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2408,Z7688,Z2408,Z2408⟩,Z3355⟩,⟨⟨(R u7 Z729 7),Z5115,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u27 Z1565 27),(R (R Z7207 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2642 u116 116) u123 123),Z3645⟩,⟨⟨Z921,Z5674,Z921,Z921⟩,⟨(R Z1817 u103 103),(R (R Z7329 u21 21) u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u52 Z2860 52),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4733 u8 8) u72 72),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1195 u71 71) u85 85),Z6820,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2235 44),Z7555,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u128 Z3200 128)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4842 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1476,(R (R Z6969 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u44 Z2446 44),Z7774,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3441⟩,⟨⟨(R Z776 u71 71),Z5179,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1630 u64 64),(R (R Z7229 u10 10) u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u37 Z2703 37),Z3727⟩,⟨⟨(R u91 Z971 91),(R Z5771 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z7399,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z2899 128),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4755 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1226 u8 8),Z6875,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2316 101),(R (R Z7591 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3252⟩,⟨⟨Z670,(R (R Z4885 u8 8) u72 72),Z670,Z670⟩,⟨Z1508,Z7011,Z1508,Z1508⟩,(R u121 Z2519 121),Z3539⟩,⟨⟨Z806,(R Z5373 u36 36),Z806,Z806⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7252 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2776 u38 38),Z3813⟩,⟨⟨Z1016,Z6719,Z1016,Z1016⟩,⟨Z2011,Z7428,Z2011,Z2011⟩,(R u57 Z2950 57),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,Z6767,Z1112,Z1112⟩,⟨Z2117,(R (R Z7496 u21 21) u85 85),Z2117,Z2117⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z298 u102 102),(R (R Z4787 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6923,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2376 u102 102),Z7647,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3312 128)⟩,⟨⟨Z712,Z5070,Z712,Z712⟩,⟨Z1543,(R (R Z7192 u10 10) u74 74),Z1543,Z1543⟩,(R Z2588 u116 116),Z3614⟩,⟨⟨Z896,Z5490,Z896,Z896⟩,⟨(R Z1763 u102 102),(R (R Z7307 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2829,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4612,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u85 85),Z6801,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2211,Z7525,Z2211,Z2211⟩,(R Z3181 u64 64)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z6951,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2429 u103 103),Z7721,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3373⟩,⟨⟨(R u7 Z742 7),Z5127,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u91 Z1585 91),(R (R Z7213 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2649 52),Z3661⟩,⟨⟨Z927,(R Z5710 u36 36),Z927,Z927⟩,⟨Z1857,Z7337,Z1857,Z1857⟩,(R u52 Z2866 52),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4737 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z6829,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7568 u21 21) u85 85),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3204⟩,⟨⟨Z619,(R (R Z4855 u8 8) u72 72),Z619,Z619⟩,⟨(R (R Z1495 u85 85) u89 89),Z6977,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2463,Z7788,Z2463,Z2463⟩,Z3463⟩,⟨⟨Z781,Z5199,Z781,Z781⟩,⟨Z1640,(R (R Z7235 u10 10) u74 74),Z1640,Z1640⟩,(R u101 Z2738 101),Z3745⟩,⟨⟨(R u91 Z982 91),(R Z5780 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),Z7406,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2908 u116 116),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4759 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1248 u72 72),(R (R Z6903 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2325,(R (R Z7599 u21 21) u85 85),Z2325,Z2325⟩,(R u128 Z3293 128)⟩,⟨⟨Z675,(R (R Z4898 u8 8) u72 72),Z675,Z675⟩,⟨Z1512,Z7029,Z1512,Z1512⟩,(R u121 Z2532 121),Z3546⟩,⟨⟨Z816,(R Z5378 u36 36),Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7259 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2780,Z3818⟩,⟨⟨Z1027,Z6726,Z1027,Z1027⟩,⟨(R (R Z2035 u8 8) u38 38),Z7438,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2973 121),Z4162⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26573 ok26573)
