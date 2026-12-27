import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s17243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 639585917098639368) (lf 57349) (lf 57349)) (node (lf 12617883788) (lf 891816087560699964) (lf 12617883788) (lf 12617883788)) (lf 16443547813) (lf 123155503644696)) (node (node (lf 1155211) (lf 7305604284502109274124) (lf 1155211) (lf 1155211)) (lf 16711622809) (lf 2089207) (lf 6641602571436743295004)) (node (node (lf 8043618171440365453450) (lf 738668411596603406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1614019) (lf 3178785) (lf 9150593983432754987092)) (node (node (lf 8265006124671624773784) (lf 87968178372640) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8120885333) (lf 3211631) (lf 98417297440804))) (node (node (node (lf 1204363) (lf 693629116787933192) (lf 1204363) (lf 1204363)) (node (lf 1369129474381430828) (lf 999907977518104646) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16711983273) (lf 98967589650476)) (node (node (lf 1216014783430770703) (lf 8191093036038052151308) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 33539064504349) (lf 2072701) (lf 9297996775047603634216)) (node (node (lf 1319069) (lf 882783600880680974) (lf 1319069) (lf 1319069)) (lf 963880284776317062) (lf 3211569) (lf 846775145363636232)) (node (node (lf 6641602578041397330052) (lf 87968313081888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 2056411) (lf 3473789) (lf 12013387824))) (node (node (node (lf 11074084997) (lf 74775381016584) (lf 11074084997) (lf 11074084997)) (lf 12685058213) (lf 1639378441399468076) (lf 105565196386356)) (node (node (lf 954848893111255172) (lf 846753704350023692) (lf 954848893111255172) (lf 954848893111255172)) (lf 139101174472861) (lf 70927023808609) (lf 6862999539014284247086)) (node (node (lf 88521357582479) (lf 720660610022637594) (lf 88521357582479) (lf 88521357582479)) (lf 1486246157188972610) (lf 3293509) (lf 846775145632071692)) (node (node (lf 10920724719606218145828) (lf 891802894763343908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 105785658228184424664186958) (lf 1638539) (lf 107764152909892))) (node (node (node (lf 11208351879) (lf 74774173548552) (lf 11208351879) (lf 11208351879)) (lf 4362543157) (lf 1728691) (lf 136354475212896)) (node (node (lf 10268893321) (lf 5903651735997144842254) (lf 10268893321) (lf 10268893321)) (lf 12819226783) (lf 3195149) (lf 9298276001523035996206)) (node (node (lf 1318945) (lf 891797395997245466) (lf 1318945) (lf 1318945)) (lf 1744981) (lf 3244383) (lf 98415821193230)) (node (node (lf 3020201997) (lf 107760730013744) (lf 3020201997) (lf 3020201997)) (lf 1843423) (lf 1144001176099864606) (lf 12013535342)))) (node (node (node (node (lf 286739) (lf 8190993954647226564616) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 999902479959965756) (lf 7449485359) (lf 7449485359)) (lf 13208400242012121219110) (lf 13423050780)) (node (node (lf 147336437276676) (lf 6051252709085342334988) (lf 147336437276676) (lf 147336437276676)) (lf 94905178124558541550665754) (lf 136905708437688) (lf 7084360458003596869660)) (node (node (lf 33537319477275) (lf 999877188910448654) (lf 33537319477275) (lf 33537319477275)) (lf 1613893) (lf 3293473) (lf 9371954913417183887446)) (node (node (lf 303139) (lf 8191201133424225517600) (lf 303139) (lf 303139)) (lf 8120885273) (lf 3482023) (lf 103366105989168))) (node (node (node (lf 1597587) (lf 720650714417987592) (lf 1597587) (lf 1597587)) (node (lf 483379) (lf 122054381502558) (lf 483379) (lf 483379)) (lf 1646761) (lf 116559775957036)) (node (node (lf 95668115988618) (lf 846753699786522636) (lf 95668115988618) (lf 95668115988618)) (lf 35738221977629) (lf 16980549821) (lf 8265105207707556298792)) (node (node (lf 1286285) (lf 891790800135438350) (lf 1286285) (lf 1286285)) (lf 13490512069) (lf 3391797) (lf 1112496869227397128)) (node (node (lf 8412526040113556504708) (lf 882795691481890852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14967070875) (lf 10201686040) (lf 16576938032))) (node (node (node (lf 13221601413) (lf 846751504118808584) (lf 13221601413) (lf 13221601413)) (lf 1515687) (lf 13503516619794991923246) (lf 13423345728)) (node (node (lf 954862087519273092) (lf 882782500161093644) (lf 954862087519273092) (lf 954862087519273092)) (lf 9298023808193998979228) (lf 70926889590849) (lf 7084387489496965791790)) (node (node (lf 122608365609119) (lf 882790193923751962) (lf 122608365609119) (lf 122608365609119)) (lf 1794187) (lf 3227975) (lf 98415686828044)) (node (node (lf 828755251310133384) (lf 90167336337444) (lf 828755251310133384) (lf 828755251310133384)) (lf 123710025162911) (lf 14362894422) (lf 108863664537670))) (node (node (node (lf 7305658333200028598407) (lf 6051171644292049518604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362543145) (lf 8389566517) (lf 6420241640352802766872)) (node (node (lf 828750302635278472) (lf 8191048001141289992206) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738221944865) (lf 3326221) (lf 9150449853951027707962)) (node (node (lf 53330676293663) (lf 84670986158106) (lf 53330676293663) (lf 53330676293663)) (lf 16443416773) (lf 3342687) (lf 806234503990509600)) (node (node (lf 7315234829) (lf 108860241657904) (lf 7315234829) (lf 7315234829)) (lf 6913040483) (lf 109962840858670) (lf 5903588682303826657288)))) (node (node (node (node (lf 1138821) (lf 5903651732698609958920) (lf 1138821) (lf 1138821)) (node (lf 104465350049934) (lf 891820485741428804) (lf 104465350049934) (lf 104465350049934)) (lf 1892581) (lf 123155906297886)) (node (node (lf 774704907278172292) (lf 7305631306099873546252) (lf 774704907278172292) (lf 774704907278172292)) (lf 1126003273486450842) (lf 16980599019) (lf 6641611585233067819048)) (node (node (lf 10805813403) (lf 8191201123528620867598) (lf 10805813403) (lf 10805813403)) (lf 1026937276696404162) (lf 3375401) (lf 1112466082901360648)) (node (node (lf 1351717) (lf 882793495277371424) (lf 1351717) (lf 1351717)) (lf 8120967193) (lf 3539315) (lf 107760126033968))) (node (node (node (lf 872488965) (lf 7231862342004387381256) (lf 872488965) (lf 872488965)) (lf 1466515) (lf 893035) (lf 139649520484396)) (node (node (lf 1728659) (lf 76973062094860) (lf 1728659) (lf 1728659)) (lf 139101174472891) (lf 115457138711704186634747998) (lf 7084360466799689891884)) (node (node (lf 18144022454287) (lf 78072708431886) (lf 18144022454287) (lf 18144022454287)) (lf 13490512009) (lf 3473719) (lf 135798813884424)) (node (node (lf 11745435815) (lf 90167335845924) (lf 11745435815) (lf 11745435815)) (lf 15101239453) (lf 11543863340) (lf 103366106382396))) (node (node (node (lf 1105927) (lf 882780301003620360) (lf 1105927) (lf 1105927)) (lf 1466535) (lf 2056437) (lf 15302459492)) (node (node (lf 10268893319) (lf 891789699415851020) (lf 10268893319) (lf 10268893319)) (lf 8523341855) (lf 3318163) (lf 9298023799943902789678)) (node (node (lf 122606218043535) (lf 84669777707034) (lf 122606218043535) (lf 122606218043535)) (lf 5302181903) (lf 3195211) (lf 98415820537870)) (node (node (lf 1342130966160048162) (lf 999902477677985840) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1144037465621479582) (lf 16644595832) (lf 122057804054622))) (node (node (node (lf 1188972293469052934) (lf 7305550241306580729868) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 12416622761) (lf 16712114357) (lf 7896161310237346398232)) (node (node (lf 10404224882845128286226) (lf 720654008926339086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 96718788228421268288241712) (lf 3260687) (lf 9371981922920320254016)) (node (node (lf 10625612834976808796184) (lf 8191093047033168429088) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 6376054855) (lf 3408231) (lf 135800424333344)) (node (node (lf 33538393350157) (lf 7382859824) (lf 33538393350157) (lf 33538393350157)) (lf 8634112179769926238370) (lf 109964048818240) (lf 7231754255613330292744)))) (node (node (node (node (lf 1138823) (lf 7231817306008113594376) (lf 1138823) (lf 1138823)) (node (lf 104465350049934) (lf 999906878006476868) (lf 104465350049934) (lf 104465350049934)) (lf 1892521) (lf 13423149096)) (node (node (lf 1171471) (lf 720652914783420428) (lf 1171471) (lf 1171471)) (lf 35738222026797) (lf 17114816731) (lf 6862999535715749363752)) (node (node (lf 10537361549) (lf 7305793436785970806798) (lf 10537361549) (lf 10537361549)) (lf 1630279) (lf 3195179) (lf 738665109102297096)) (node (node (lf 88255274378863047984037892) (lf 891800695740088352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8255168603) (lf 3187075) (lf 135804584968240))) (node (node (node (lf 4630618117) (lf 882780298319101960) (lf 4630618117) (lf 4630618117)) (lf 11363716799950966136882) (lf 16779141346) (lf 125356003328046)) (node (node (lf 14295670931) (lf 7305757406889440149516) (lf 14295670931) (lf 14295670931)) (lf 106115557138605) (lf 140204243140798) (lf 9150449846254446313516)) (node (node (lf 88521357615255) (lf 6936696432321592819738) (lf 88521357615255) (lf 88521357615255)) (lf 1646729) (lf 3547567) (lf 720652909616037900)) (node (node (lf 15503581351) (lf 8191237164420267802660) (lf 15503581351) (lf 15503581351)) (lf 138553096568988) (lf 12080734260) (lf 135802303545404))) (node (node (node (lf 4764852231) (lf 891787500392595464) (lf 4764852231) (lf 4764852231)) (lf 1368215) (lf 2056403) (lf 136353669906516)) (node (node (lf 10671546503) (lf 999876091680899084) (lf 10671546503) (lf 10671546503)) (lf 17114341567) (lf 3227913) (lf 9298167915131978907694)) (node (node (lf 8191210140627843104918) (lf 846761399723458586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1843401) (lf 3342667) (lf 98415821029390)) (node (node (lf 3288703013) (lf 891820483057057840) (lf 3288703013) (lf 3288703013)) (lf 8657838175) (lf 17047249022) (lf 12013387884))) (node (node (node (lf 900812293645844612) (lf 639588121490604044) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953526425) (lf 1040503) (lf 9150548914451132366872)) (node (node (lf 120407194837147) (lf 8191075022739054264334) (lf 120407194837147) (lf 120407194837147)) (lf 106115624272032) (lf 3195163) (lf 1144031966519083094)) (node (node (lf 10625756967207516209176) (lf 846764694902800416) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1108003719927611542) (lf 3244397) (lf 882795694904606756)) (node (node (lf 59927477723149) (lf 882808888305942588) (lf 59927477723149) (lf 59927477723149)) (lf 59930162274341) (lf 86871619387416) (lf 630578722004631560))))) (node (node (node (node (node (lf 286725) (lf 6936615357632695353352) (lf 286725) (lf 286725)) (node (lf 103365704188044) (lf 891816088902877244) (lf 103365704188044) (lf 103365704188044)) (lf 15369543845) (lf 86871887822876)) (node (node (lf 1171595) (lf 8191048000041778364428) (lf 1171595) (lf 1171595)) (lf 9150449853405299277976) (lf 2023655) (lf 6862963500321660567580)) (node (node (lf 8043618172539877081226) (lf 846754799298150414) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1630403) (lf 3211553) (lf 8412724221582542372950)) (node (node (lf 1008911880453079196) (lf 87968312590368) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5839167513) (lf 3285391) (lf 90168543830052))) (node (node (node (lf 1335435) (lf 693629117995892744) (lf 1335435) (lf 1335435)) (node (lf 1369129474381414440) (lf 108859034009670) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 15369576617) (lf 102266124582956)) (node (node (lf 9961593105864873598982) (lf 738667311950757900) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 68723570860085) (lf 70926889492541) (lf 9150449844055423057960)) (node (node (lf 10805813389) (lf 8191246159524894654478) (lf 10805813389) (lf 10805813389)) (lf 1035937878814244998) (lf 3244337) (lf 882780298319126536)) (node (node (lf 8412526040113757855906) (lf 87969521041440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1794203) (lf 3359103) (lf 16576790576))) (node (node (node (lf 13221568645) (lf 7231970428395444469768) (lf 13221568645) (lf 13221568645)) (lf 93696104730989123072213014) (lf 69826438291535) (lf 138550545711156)) (node (node (lf 954862087519273106) (lf 7305793435686459179020) (lf 954862087519273106) (lf 954862087519273106)) (lf 103915996946589) (lf 70927023808577) (lf 7084360467899201519662)) (node (node (lf 122606352326807) (lf 720660610156855322) (lf 122606352326807) (lf 122606352326807)) (lf 1794243) (lf 3342661) (lf 882803942651101196)) (node (node (lf 10920724715757726105608) (lf 999889284478255140) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105784551419033653416149022) (lf 1638595) (lf 107764153057348))) (node (node (node (lf 13355835527) (lf 74775381508104) (lf 13355835527) (lf 13355835527)) (lf 3825639465) (lf 9224480056518695862450) (lf 139653010145376)) (node (node (lf 10805780617) (lf 693632411162066958) (lf 10805780617) (lf 10805780617)) (lf 17114325167) (lf 3244301) (lf 7084387492795500675124)) (node (node (lf 53328528793629) (lf 891797397205205018) (lf 53328528793629) (lf 53328528793629)) (lf 5704933445) (lf 3277151) (lf 98416625844250)) (node (node (lf 7315234853) (lf 999907975236206640) (lf 7315234853) (lf 7315234853)) (lf 15101321377) (lf 878307491996762156) (lf 16576938094)))) (node (node (node (node (lf 548883) (lf 639585921125171208) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 103361475870780) (lf 61026184060943) (lf 61026184060943)) (lf 13208400238163494748198) (lf 123155772080156)) (node (node (lf 147337511018500) (lf 720652909414711308) (lf 147337511018500) (lf 147337511018500)) (lf 138001394393243) (lf 8389615675) (lf 7084387479601361141788)) (node (node (lf 33537051025421) (lf 78072573722638) (lf 33537051025421) (lf 33537051025421)) (lf 1459212463387459588) (lf 3227941) (lf 9150621006130030886998)) (node (node (lf 319523) (lf 846764698124124192) (lf 319523) (lf 319523)) (lf 8120967253) (lf 3359091) (lf 135802302988336))) (node (node (node (lf 1597603) (lf 720650714552205320) (lf 1597603) (lf 1597603)) (lf 1482931) (lf 1925227) (lf 117659287601196)) (node (node (lf 783713206178758790) (lf 882782497342357516) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723839311925) (lf 139105000128700) (lf 9372062974519473537064)) (node (node (lf 1548445) (lf 999877189850349582) (lf 1548445) (lf 1548445)) (lf 110514274869385) (lf 3473717) (lf 98415418376200)) (node (node (lf 8412526040113757855876) (lf 891802890870849572) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16846119067) (lf 13087473688) (lf 891816092325429308))) (node (node (node (lf 1351813) (lf 846751505326768136) (lf 1351813) (lf 1351813)) (lf 1515671) (lf 13503584176538449985582) (lf 123158187999296)) (node (node (lf 2080579607) (lf 882782501369053196) (lf 2080579607) (lf 2080579607)) (lf 4362592315) (lf 14167680482238421270592) (lf 9150422825756193669166)) (node (node (lf 87421577519247) (lf 891797393312710682) (lf 87421577519247) (lf 87421577519247)) (lf 128657491771530) (lf 3260743) (lf 98415686975500)) (node (node (lf 3959808045) (lf 90168544296996) (lf 3959808045) (lf 3959808045)) (lf 140202699579551) (lf 15033524320) (lf 108863664685126))) (node (node (node (lf 1122313) (lf 639588116121894924) (lf 1122313) (lf 1122313)) (lf 3825541145) (lf 7852564565) (lf 7822194189957278826520)) (node (node (lf 1269787) (lf 693632415188598798) (lf 1269787) (lf 1269787)) (lf 70922862567473) (lf 3162383) (lf 9371810782835944980538)) (node (node (lf 35736342732825) (lf 84670986174490) (lf 35736342732825) (lf 35736342732825)) (lf 1745093) (lf 3514795) (lf 882793492458659872)) (node (node (lf 33538393350181) (lf 122053039210544) (lf 33538393350181) (lf 33538393350181)) (lf 15772459235) (lf 109964250431534) (lf 6051162634893771505672)))) (node (node (node (node (lf 1204357) (lf 6051225685288554807304) (lf 1204357) (lf 1204357)) (node (lf 12752117926) (lf 891820486949388356) (lf 12752117926) (lf 12752117926)) (lf 15504023721) (lf 94569274638376)) (node (node (lf 85771370446980) (lf 8191075021639542636556) (lf 85771370446980) (lf 85771370446980)) (lf 1126004372998078618) (lf 16980599003) (lf 7084333443002902364200)) (node (node (lf 10805813403) (lf 846754802519474190) (lf 10805813403) (lf 10805813403)) (lf 954873085387358340) (lf 3457321) (lf 806222407751811080)) (node (node (lf 55528357437477) (lf 882793496485330976) (lf 55528357437477) (lf 55528357437477)) (lf 1549291054145634328) (lf 3252619) (lf 108863664209968))) (node (node (node (lf 2483101701) (lf 738665112927502344) (lf 2483101701) (lf 2483101701)) (lf 1482805) (lf 7449960547) (lf 105564793733166)) (node (node (lf 10403111059) (lf 76973196312588) (lf 10403111059) (lf 10403111059)) (lf 103916399665325) (lf 140204511772894) (lf 7084387488397454164012)) (node (node (lf 52229017165851) (lf 78073916407822) (lf 52229017165851) (lf 52229017165851)) (lf 1646789) (lf 3522875) (lf 806222408020246540)) (node (node (lf 11745419427) (lf 846766897147379748) (lf 11745419427) (lf 11745419427)) (lf 138553499271380) (lf 13087637548) (lf 135802303381564))) (node (node (node (lf 1006706695) (lf 882780301137838088) (lf 1006706695) (lf 1006706695)) (lf 1466519) (lf 2007251) (lf 17047289982)) (node (node (lf 14429659287) (lf 891789700623810572) (lf 14429659287) (lf 14429659287)) (lf 12953575611) (lf 3383707) (lf 1008916279371497518)) (node (node (lf 122608365592719) (lf 84670985666586) (lf 122608365592719) (lf 122608365592719)) (lf 7449862223) (lf 3244363) (lf 846775145766289422)) (node (node (lf 1342130966965370924) (lf 103361341259824) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1144037465621446814) (lf 16912572540) (lf 122057804071006))) (node (node (node (lf 1188972293469052932) (lf 8190993956846249820172) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 12416622745) (lf 16980549845) (lf 8265096191712208519192)) (node (node (lf 10404368998033204142098) (lf 6936696425724523053070) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 869299194305118368) (lf 3293455) (lf 9372062987713613070400)) (node (node (lf 10625756950164884652056) (lf 738678307067035680) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 122609976631495) (lf 3457383) (lf 98417296932900)) (node (node (lf 59927477755949) (lf 8590819376) (lf 59927477755949) (lf 59927477755949)) (lf 1876069) (lf 1008911878976176192) (lf 7305541231908302716936)))) (node (node (node (node (lf 1204359) (lf 7305604282303086018568) (lf 1204359) (lf 1204359)) (node (lf 26941189365801) (lf 107759522381892) (lf 26941189365801) (lf 26941189365801)) (lf 2040037) (lf 123156577386536)) (node (node (lf 1215997190170861574) (lf 738667307924226060) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 35738222026781) (lf 17114816699) (lf 7084360464600666636328)) (node (node (lf 12684861595) (lf 8191237152325639897102) (lf 12684861595) (lf 12684861595)) (lf 12027664488512300269574) (lf 3309867) (lf 806234502379896840)) (node (node (lf 95119098552483) (lf 999887085454999584) (lf 95119098552483) (lf 95119098552483)) (lf 6376087579) (lf 3219847) (lf 12013371440))) (node (node (node (lf 4630814725) (lf 999873890375565320) (lf 4630814725) (lf 4630814725)) (lf 103916265447589) (lf 59930565189677) (lf 126455514972206)) (node (node (lf 14295474329) (lf 8191201122429109239820) (lf 14295474329) (lf 14295474329)) (lf 106115557138589) (lf 70927023841401) (lf 7896161321232462676012)) (node (node (lf 88521357615247) (lf 7231844337501482516506) (lf 88521357615247) (lf 88521357615247)) (lf 745551) (lf 3178821) (lf 720652914179440652)) (node (node (lf 1384489) (lf 882795694166409252) (lf 1384489) (lf 1384489)) (lf 138553499222172) (lf 12483387450) (lf 891820490371940420))) (node (node (node (lf 9597689991) (lf 999873891315466248) (lf 9597689991) (lf 9597689991)) (lf 2023591) (lf 2056371) (lf 123159664394326)) (node (node (lf 14429708439) (lf 76973196804108) (lf 14429708439) (lf 14429708439)) (lf 12819325103) (lf 3293449) (lf 9371954891426951331886)) (node (node (lf 8191210140627843104910) (lf 882790196608270362) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1835208) (lf 3178841) (lf 78073312411662)) (node (node (lf 4094042157) (lf 999906875724562480) (lf 4094042157) (lf 4094042157)) (lf 6510338081) (lf 783713205909569566) (lf 16576790636))) (node (node (node (lf 7379454317793297612932) (lf 5903651734897633214476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16711688377) (lf 974951) (lf 9150593950447406153752)) (node (node (lf 102815008776339) (lf 720654012952870926) (lf 102815008776339) (lf 102815008776339)) (lf 106115490054304) (lf 3277083) (lf 1144037464077221984)) (node (node (lf 88521357631641) (lf 882793492458635296) (lf 88521357631641) (lf 88521357631641)) (lf 1108007568553853078) (lf 3309933) (lf 891811143516471332)) (node (node (lf 103915460010125) (lf 882808888440160316) (lf 103915460010125) (lf 103915460010125)) (lf 13134604257418382426148) (lf 94568200896536) (lf 630578723212591112))))) (node (node (node (node (node (lf 155655) (lf 7231763262812585050120) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 999902478617788476) (lf 1433647) (lf 1433647)) (lf 134705543946405) (lf 92369446043676)) (node (node (lf 1269899) (lf 693631315811188748) (lf 1269899) (lf 1269899)) (lf 4094124059) (lf 2023639) (lf 7084324429206577840156)) (node (node (lf 1286173) (lf 882783596853985294) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 3244321) (lf 8486511197877514797142)) (node (node (lf 1008911880453062808) (lf 87969520549920) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 8120967255) (lf 3309935) (lf 98417297588260))) (node (node (node (lf 1597579) (lf 7231844327605877866504) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 108860241969222) (lf 1466419) (lf 1466419)) (lf 2040009) (lf 105564659515436)) (node (node (lf 86871016292486) (lf 738667312084975628) (lf 86871016292486) (lf 86871016292486)) (lf 33539064438813) (lf 14020102025499227619388) (lf 9298023796645367906344)) (node (node (lf 12684894365) (lf 891790798793261070) (lf 12684894365) (lf 12684894365)) (lf 1035945575395639430) (lf 3309873) (lf 882803942382665736)) (node (node (lf 8412490009117514285188) (lf 87969521057824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14967070931) (lf 3383707) (lf 12013535280))) (node (node (node (lf 1155205) (lf 8191201120230085984264) (lf 1155205) (lf 1155205)) (lf 1515699) (lf 69826438291503) (lf 105565599039546)) (node (node (lf 954862087250788484) (lf 8191237151226128269324) (lf 954862087250788484) (lf 954862087250788484)) (lf 139100905971885) (lf 70927023611969) (lf 9150395804158429397038)) (node (node (lf 105014166282383) (lf 720660611364814874) (lf 105014166282383) (lf 105014166282383)) (lf 1925315) (lf 3162439) (lf 98415686811660)) (node (node (lf 11342749833) (lf 999889284612472868) (lf 11342749833) (lf 11342749833)) (lf 105785658228184424664121374) (lf 14228217940) (lf 135802840416324))) (node (node (node (lf 13355901063) (lf 5682236762817187397644) (lf 13355901063) (lf 13355901063)) (lf 3825639449) (lf 8389599349) (lf 126459138850916)) (node (node (lf 12416458905) (lf 7231817309306648477710) (lf 12416458905) (lf 12416458905)) (lf 17114325151) (lf 3260685) (lf 9150449850652492824628)) (node (node (lf 35736342749209) (lf 999883787054333978) (lf 35736342749209) (lf 35736342749209)) (lf 7852433477) (lf 3293535) (lf 891811142845382682)) (node (node (lf 4094009357) (lf 108858899480624) (lf 4094009357) (lf 4094009357)) (lf 15101321377) (lf 109962706640940) (lf 5239505895649074839560)))) (node (node (node (node (lf 9518817198302440767492) (lf 639585921259388936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468943) (lf 103362683830332) (lf 7449468943) (lf 7449468943)) (lf 15504007367) (lf 105563719991326)) (node (node (lf 147337511141389) (lf 6936696424625011425292) (lf 147337511141389) (lf 147337511141389)) (lf 1126004373065261234) (lf 8523833435) (lf 900815593589293086)) (node (node (lf 33537319477261) (lf 78072707940366) (lf 33537319477261) (lf 33537319477261)) (lf 1459221259480481796) (lf 3309861) (lf 9372063005305799114848)) (node (node (lf 11208532131) (lf 846764698258341920) (lf 11208532131) (lf 11208532131)) (lf 6510256153) (lf 3391859) (lf 107756703342640))) (node (node (node (lf 7158066364012550996100) (lf 720650715760164872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1532083) (lf 7449976939) (lf 123156845821996)) (node (node (lf 1237139) (lf 891789696731316236) (lf 1237139) (lf 1237139)) (lf 35738221912093) (lf 2089087) (lf 900815594528817196)) (node (node (lf 12684861581) (lf 999877189984567310) (lf 12684861581) (lf 12684861581)) (lf 1646791) (lf 3506485) (lf 98415418392584)) (node (node (lf 3154452519) (lf 999889283538354212) (lf 3154452519) (lf 3154452519)) (lf 15101288605) (lf 10470121500) (lf 999902483382517820))) (node (node (node (lf 1613957) (lf 7305793433487435923464) (lf 1613957) (lf 1613957)) (lf 2023609) (lf 13503584176538181550126) (lf 138551351017536)) (node (node (lf 10268893331) (lf 8191246158425383026700) (lf 10268893331) (lf 10268893331)) (lf 8523358271) (lf 3162371) (lf 9297996778346138517550)) (node (node (lf 105014032031887) (lf 999883785980215322) (lf 105014032031887) (lf 105014032031887)) (lf 6375989319) (lf 3342663) (lf 135799082319884)) (node (node (lf 7181017123) (lf 882808885621522480) (lf 7181017123) (lf 7181017123)) (lf 1144037465621479638) (lf 15033983072) (lf 135802974634054))) (node (node (node (lf 1188963496369373188) (lf 6936615359831718608908) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 8120639529) (lf 16980582645) (lf 7895981166252251250712)) (node (node (lf 17044376608787) (lf 693632415322816526) (lf 17044376608787) (lf 17044376608787)) (lf 70922862567457) (lf 3211535) (lf 1008916280579457088)) (node (node (lf 53330676293661) (lf 738678303040503840) (lf 53330676293661) (lf 53330676293661)) (lf 2007253) (lf 3391845) (lf 882793495881351200)) (node (node (lf 26941055082509) (lf 122053173428272) (lf 26941055082509) (lf 26941055082509)) (lf 15772475619) (lf 109964250480692) (lf 630578717843881992)))) (node (node (node (node (lf 1335429) (lf 693629112627183624) (lf 1335429) (lf 1335429)) (node (lf 11745411214) (lf 999906876664299588) (lf 11745411214) (lf 11745411214)) (lf 2040039) (lf 98967321215016)) (node (node (lf 94567463469188) (lf 720652913441243148) (lf 94567463469188) (lf 94567463469188)) (lf 1548349) (lf 16980598971) (lf 9150368779262130241576)) (node (node (lf 12684861595) (lf 846754802653691918) (lf 12684861595) (lf 12684861595)) (lf 1026930679425286276) (lf 3522857) (lf 806229004821676040)) (node (node (lf 55528894341157) (lf 891800694397911072) (lf 55528894341157) (lf 55528894341157)) (lf 1794139) (lf 3408249) (lf 135802974158896))) (node (node (node (lf 4630585349) (lf 738665113061720072) (lf 4630585349) (lf 4630585349)) (lf 11363464596172608782372) (lf 8255299691) (lf 13423198254)) (node (node (lf 12147957907) (lf 76974404272140) (lf 12147957907) (lf 12147957907)) (lf 139100906021045) (lf 140204511772862) (lf 900825490133614636)) (node (node (lf 52229017165839) (lf 6051252716781923729434) (lf 52229017165839) (lf 52229017165839)) (lf 13490495625) (lf 3350935) (lf 806229005090111500)) (node (node (lf 15503515811) (lf 846766898489557028) (lf 15503515811) (lf 15503515811)) (lf 123159933780124) (lf 11678081070) (lf 103366106398780))) (node (node (node (lf 4764803079) (lf 882780302345797640) (lf 4764803079) (lf 4764803079)) (lf 1564839) (lf 2007219) (lf 117661971955796)) (node (node (lf 10671546515) (lf 999876090338721804) (lf 10671546515) (lf 10671546515)) (lf 12953575599) (lf 3178761) (lf 8412724199592309817390)) (node (node (lf 7010483411371519295630) (lf 8191201130125690634266) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6375989263) (lf 3260747) (lf 882803942785318926)) (node (node (lf 1342130966965354530) (lf 103361475477552) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1144036915530088606) (lf 16913031292) (lf 122057804218462))) (node (node (node (lf 756688309476966532) (lf 639588120148426764) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711622837) (lf 16980549813) (lf 9150539907251877609496)) (node (node (lf 10404369013426501156891) (lf 7231844330904412749838) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115624304824) (lf 3326223) (lf 9372081002112122585152)) (node (node (lf 10625756967207516225564) (lf 738678307201253408) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1108007568553951430) (lf 3178861) (lf 882795691481915428)) (node (node (lf 59926672416781) (lf 8590835760) (lf 59926672416781) (lf 59926672416781)) (lf 59930162520133) (lf 123158725222496) (lf 8190984947447971807240)))) (node (node (node (node (lf 1335431) (lf 8191047997842755108872) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 107760730341444) (lf 35737416622121) (lf 35737416622121)) (lf 1876169) (lf 125355600674856)) (node (node (lf 1216014782356905990) (lf 7231862344203410636812) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 68723839311931) (lf 16846250171) (lf 9297969753449839362088)) (node (node (lf 10805813389) (lf 882783599538503694) (lf 10805813389) (lf 10805813389)) (lf 12027736550504384708614) (lf 3326251) (lf 738665113665699848)) (node (node (lf 99517413499043) (lf 999887085589217312) (lf 99517413499043) (lf 99517413499043)) (lf 1827035) (lf 3375485) (lf 16576774192))) (node (node (node (lf 9463472261) (lf 74774038839304) (lf 9463472261) (lf 9463472261)) (lf 12685090997) (lf 1639370194860933164) (lf 136351119769646)) (node (node (lf 12147957893) (lf 846753703007846412) (lf 12147957893) (lf 12147957893)) (lf 139101174472885) (lf 70927023841377) (lf 9150539918246993887276)) (node (node (lf 105014166282395) (lf 7305631313796454940698) (lf 105014166282395) (lf 105014166282395)) (lf 876623) (lf 3195205) (lf 806234502648332300)) (node (node (lf 26940786663433) (lf 8191246171619522560036) (lf 26940786663433) (lf 26940786663433)) (lf 1826911) (lf 12886040640) (lf 107764152893508))) (node (node (node (lf 13355786375) (lf 999873891449683976) (lf 13355786375) (lf 13355786375)) (lf 2023575) (lf 1859795) (lf 136353804124246)) (node (node (lf 1253401) (lf 76974404763660) (lf 1253401) (lf 1253401)) (lf 12819325087) (lf 3326217) (lf 9150620984139798331438)) (node (node (lf 8191210140627843072142) (lf 882790196742488090) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14430150867) (lf 3211609) (lf 98415821045774)) (node (node (lf 3288702989) (lf 107759387836464) (lf 3288702989) (lf 3288702989)) (lf 70925010329633) (lf 1116979578335592478) (lf 12013535340))) (node (node (node (lf 900812294652502150) (lf 693631311650439180) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524441) (lf 974935) (lf 9371657643955939688476)) (node (node (lf 120409073901723) (lf 720654013087088654) (lf 120409073901723) (lf 120409073901723)) (lf 565315) (lf 3293467) (lf 8265105231896812109908)) (node (node (lf 106113677910169) (lf 891800691847594016) (lf 106113677910169) (lf 106113677910169)) (lf 9076798001593970114710) (lf 3342701) (lf 90167201652772)) (node (node (lf 12617883812) (lf 882808889648119868) (lf 12617883812) (lf 12617883812)) (lf 15369789605) (lf 105563317338136) (lf 5682236760618164142088))))) (node (node (node (node (node (lf 286727) (lf 7305550239107557474312) (lf 286727) (lf 286727)) (node (lf 3288719375) (lf 999902478752006204) (lf 3288719375) (lf 3288719375)) (lf 1892455) (lf 94568469331996)) (node (node (lf 1155085) (lf 693631317019148300) (lf 1155085) (lf 1155085)) (lf 8254873627) (lf 13872528070710259515448) (lf 6862999529118679597084)) (node (node (lf 18143888236557) (lf 891790796242944014) (lf 18143888236557) (lf 18143888236557)) (lf 1859779) (lf 3277089) (lf 9150593984532266614870)) (node (node (lf 1335331) (lf 7231970441589584003104) (lf 1335331) (lf 1335331)) (lf 6510272537) (lf 3342703) (lf 90168544387108))) (node (node (node (lf 1335443) (lf 8191075019440519381000) (lf 1335443) (lf 1335443)) (node (lf 434227) (lf 122053173543006) (lf 434227) (lf 434227)) (lf 2039977) (lf 13423181868)) (node (node (lf 95667109314694) (lf 738667313292935180) (lf 95667109314694) (lf 95667109314694)) (lf 35738221977645) (lf 16980598973) (lf 9371810772940340330536)) (node (node (lf 12684861581) (lf 891790798927478798) (lf 12684861581) (lf 12684861581)) (lf 13490512069) (lf 3326257) (lf 882780301741817864)) (node (node (lf 8412526037914533249156) (lf 846766893926055972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16846151899) (lf 3309953) (lf 8590909488))) (node (node (node (lf 11074117765) (lf 846751503984590856) (lf 11074117765) (lf 11074117765)) (lf 1564857) (lf 13503584176538450182222) (lf 138550948364346)) (node (node (lf 954862087519223940) (lf 882782500026875916) (lf 954862087519223940) (lf 954862087519223940)) (lf 7084401006900703232156) (lf 70926889590881) (lf 9297969756748374245422)) (node (node (lf 122606352326799) (lf 846761396367917082) (lf 122606352326799) (lf 122606352326799)) (lf 1925339) (lf 3211591) (lf 135799082156044)) (node (node (lf 12416524425) (lf 999889285820432420) (lf 12416524425) (lf 12416524425)) (lf 105785658228184424395685918) (lf 14362435670) (lf 108863664521286))) (node (node (node (lf 13356032135) (lf 5903597691702104670220) (lf 13356032135) (lf 13356032135)) (lf 8120639541) (lf 8121131061) (lf 139653278580836)) (node (node (lf 12416393353) (lf 7305604285601620901902) (lf 12416393353) (lf 12416393353)) (lf 1581121) (lf 3293453) (lf 9371810779537410097204)) (node (node (lf 53328528793625) (lf 84669778198554) (lf 53328528793625) (lf 53328528793625)) (lf 1745107) (lf 3318163) (lf 98416626352154)) (node (node (lf 7315365933) (lf 108859033698352) (lf 7315365933) (lf 7315365933)) (lf 1843361) (lf 878307492130979886) (lf 5682227753418909384712)))) (node (node (node (node (lf 1106053) (lf 639585922467348488) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 103362683846716) (lf 61026049777679) (lf 61026049777679)) (lf 1108012517094375590) (lf 13423067166)) (node (node (lf 1206988891270258692) (lf 7231844329804901122060) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 9224227824150620029082) (lf 17114833147) (lf 9371954882630858309662)) (node (node (lf 1279055281669775386) (lf 78073915899918) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 11953940565910645915652) (lf 3326245) (lf 806221308240166920)) (node (node (lf 15235063971) (lf 882793495143153696) (lf 15235063971) (lf 15235063971)) (lf 8120868889) (lf 3473779) (lf 107764152565808))) (node (node (node (lf 1089541) (lf 738665108900970504) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 8255283307) (lf 136350985551916)) (node (node (lf 1269907) (lf 999876089398820876) (lf 1269907) (lf 1269907)) (lf 33538661785629) (lf 70927023726687) (lf 6862999537914772619308)) (node (node (lf 1302559) (lf 999877191192526862) (lf 1302559) (lf 1302559)) (lf 13490512009) (lf 3359031) (lf 98415418540040)) (node (node (lf 6912548903) (lf 90167201628196) (lf 6912548903) (lf 6912548903)) (lf 16980386005) (lf 10604339230) (lf 1112511166368432188))) (node (node (node (lf 13221798021) (lf 8191237149027105013768) (lf 13221798021) (lf 13221798021)) (lf 1564851) (lf 111830139851395718072385586) (lf 14362935382)) (node (node (lf 10671562903) (lf 891789699281633292) (lf 10671562903) (lf 10671562903)) (lf 4228243487) (lf 3252619) (lf 8486367060699206123566)) (node (node (lf 122606218076303) (lf 84669643489306) (lf 122606218076303) (lf 122606218076303)) (lf 7449731143) (lf 3162443) (lf 806234502782550030)) (node (node (lf 1342104577880981538) (lf 891816085010481200) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1008928926708973726) (lf 16644137080) (lf 122053039210547))) (node (node (node (lf 1188972292462395396) (lf 7231763265011608305676) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 12953526453) (lf 16712114389) (lf 9150359763266782461976)) (node (node (lf 50029859676187) (lf 6051252710184853962766) (lf 50029859676187) (lf 50029859676187)) (lf 70922862469153) (lf 3244303) (lf 9150593972437638709312)) (node (node (lf 53330676293657) (lf 7231862355198526914592) (lf 53330676293657) (lf 53330676293657)) (lf 1761367) (lf 3457381) (lf 98417028988960)) (node (node (lf 59926672416805) (lf 122054381387824) (lf 59926672416805) (lf 59926672416805)) (lf 15772442787) (lf 1026927929907249210) (lf 6936606350433440595976)))) (node (node (node (node (lf 1597573) (lf 6936669400828223897608) (lf 1597573) (lf 1597573)) (node (lf 12752117902) (lf 999906876798517316) (lf 12752117902) (lf 12752117902)) (lf 1892553) (lf 105564391079976)) (node (node (lf 94568470126730) (lf 720652913575460876) (lf 94568470126730) (lf 94568470126730)) (lf 35738222026805) (lf 17114816747) (lf 9297942731852075089960)) (node (node (lf 1286299) (lf 846754803861651470) (lf 1286299) (lf 1286299)) (lf 1026937276495052932) (lf 3162411) (lf 1112473779482869768)) (node (node (lf 88253503491431971867082756) (lf 891800694532128800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6376087635) (lf 3539321) (lf 122057803939888))) (node (node (node (lf 2483134469) (lf 846751500763267080) (lf 2483134469) (lf 2483134469)) (lf 93091568025198314593337380) (lf 909419) (lf 123156980039726)) (node (node (lf 12147990675) (lf 7231970430594467725324) (lf 12147990675) (lf 12147990675)) (lf 139100906021037) (lf 1148555360443547838) (lf 7896071249239915102252)) (node (node (lf 52228882915343) (lf 720660605996105754) (lf 52228882915343) (lf 52228882915343)) (lf 13490495625) (lf 3375425) (lf 1112473779751305228)) (node (node (lf 11745419399) (lf 7305793448880598712356) (lf 11745419399) (lf 11745419399)) (lf 138553499271324) (lf 13087653934) (lf 103366106546236))) (node (node (node (lf 1543626759) (lf 8191246156226359771144) (lf 1543626759) (lf 1543626759)) (lf 1564823) (lf 2023651) (lf 123159530176596)) (node (node (lf 14429642899) (lf 999876090472939532) (lf 14429642899) (lf 14429642899)) (lf 12953575583) (lf 3211529) (lf 9150593962542034059310)) (node (node (lf 8191075032088930599054) (lf 846761399589240858) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7449731087) (lf 3293515) (lf 78072573747214)) (node (node (lf 1417261) (lf 103362683437104) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 17046790270) (lf 135804585246814))) (node (node (node (lf 900803497552822404) (lf 639588120282644492) (lf 900803497552822404) (lf 900803497552822404)) (lf 12953526441) (lf 991351) (lf 8265105198911463276568)) (node (node (lf 10404369013426366930962) (lf 7305631307199385174030) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115624304800) (lf 3162395) (lf 1008923977697722454)) (node (node (lf 10625756967207516225560) (lf 738678308409212960) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1108007568553951382) (lf 3195245) (lf 882803944261713956)) (node (node (lf 59926403915789) (lf 8191237177614407335996) (lf 59926403915789) (lf 59926403915789)) (lf 64328745918533) (lf 136352865214584) (lf 630578721870413832)))) (node (node (node (node (lf 1597575) (lf 693629116653715464) (lf 1597575) (lf 1597575)) (node (lf 1369121227842879528) (lf 999907976310145094) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1876137) (lf 95669054717996)) (node (node (lf 1216014783430647814) (lf 7305649320498383061004) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 33539064504365) (lf 16846119099) (lf 7084387486198430908456)) (node (node (lf 12684894365) (lf 882783599672721422) (lf 12684894365) (lf 12684894365)) (lf 1035945575462789314) (lf 3178801) (lf 98415417884680)) (node (node (lf 95119098552453) (lf 999887086797176864) (lf 95119098552453) (lf 95119098552453)) (lf 1794259) (lf 3416479) (lf 7382392880))) (node (node (node (lf 1122437) (lf 74774173057032) (lf 1122437) (lf 1122437)) (lf 12416622757) (lf 1639378441399517228) (lf 139649654702126)) (node (node (lf 810733705035399300) (lf 846753703142064140) (lf 810733705035399300) (lf 810733705035399300)) (lf 106115557073053) (lf 70927023841345) (lf 9150548925446248644652)) (node (node (lf 122606352326811) (lf 8191075029336124031002) (lf 122606352326811) (lf 122606352326811)) (lf 876635) (lf 3227973) (lf 98415686320140)) (node (node (lf 26940786647049) (lf 891802893555384356) (lf 26940786647049) (lf 26940786647049)) (lf 69825364418591) (lf 13087801408) (lf 135802840252484))) (node (node (node (lf 10134610055) (lf 999873892657643528) (lf 10134610055) (lf 10134610055)) (lf 9076653869361316282518) (lf 1859763) (lf 139652339056726)) (node (node (lf 2214797321) (lf 76974404780044) (lf 2214797321) (lf 2214797321)) (lf 17114325179) (lf 3178765) (lf 9298194936729743179822)) (node (node (lf 8191210140077751713934) (lf 882790197950447642) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14430134419) (lf 3211615) (lf 135799216390158)) (node (node (lf 7315267629) (lf 107759522054192) (lf 7315267629) (lf 7315267629)) (lf 8657838113) (lf 1134993976845107230) (lf 16576938092))) (node (node (node (lf 900812294652502148) (lf 7231817308207136849932) (lf 900812294652502148) (lf 900812294652502148)) (lf 16711622825) (lf 2040055) (lf 6420241642551826022428)) (node (node (lf 8043492070650799079562) (lf 720654014295048206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 581699) (lf 3490077) (lf 9150548947436481200212)) (node (node (lf 1008894837821505688) (lf 999887084515098656) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6510272597) (lf 3162479) (lf 98417297424420)) (node (node (lf 11611177100) (lf 8191246184813662093372) (lf 11611177100) (lf 11611177100)) (lf 125909316706469) (lf 13423018008) (lf 5903597689503081414664))))))
set_option maxRecDepth 524288 in
private def p17243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4609080e30309133e01c81f707f2133a135c1e90115070629e806d04d60702547c30d151b293c21e44dd870601b20a2c301028901fe29a84dc80fb01f4007807e8357015429e41a380aa29e200ac1ab002a068a545c14b04bd2a261cf8462950f002407b4a858072133a27cc59b09f10c4e18083128af7020c1d4814f0af52a0e26b84e18b361382540c301009e0c5253fc39d076915ee07f801b014904ee09d857a949329241104a6584f229940744a7d8bbe0eda53bc2d714ee0572147c22d05ba0a3a53dc08d00aa00c4270859b09ae29e606f806c94ef092c1794a7585d20882293c5350a4d16362c6844e94e700740d24a7187e610f2537c301062d29b61778a6b86b21922534c0df00e1299e09983db01be05ca26cc01f069501ce2c984d900e301cc000807094cb095c179467b810219ea530c48514c10de61e6848501b60de22d7c1b104250f5604183d5079e02941ae85ae8b7302342dc84e0851b08b41464a5f80b6029a149c39d052519d6242867494770ba40ba47a7834e08fc12f452589ce159c292820904411a860ef843e8d3b0f9c1ad45f380520d2a2f8c0dd018117861f18a548bbf125414645dd860e118a2ebc3db01be05e22e9c6a1052e1a722e7c5170ae9171e07180768b8b06fc44f45bd86020cd40a245b98b36140c2dc44e98a6a13a22ddc0dd00d916e606f81708a0f160c28345b18a4208822d7c05f06f116b624283788b530e741e845a588e612aa2d1c0850af702bc52b45778106016c05241238106048c04945598062022a1eac48509020f5229ec03100dd08ee11d81a689f7160c27d453789d6022a289c231045e00b2275c70b087d05be06e816f00f606ec11144b78ace1492258c147079d071e0e380e700f50516026836b062505060a0814504bd067e0d7819e8913159c2bd447f84fa03a2228c347079d035e06b83768797120425b42cd813a0b0603682bd89d6166426a429387c60eda144c05304c3022c270859b09ae01b20b2c5590681058e1f383b6804711fc24440218b261362008c0110046058413085ae8023008c1448161002200840b285ad02c6174c2e583af05ee0af4063416580460a240b085d305820bda0aac59b0aed008e14485d302ca05840aa802302be144c140c47f1475059601185bd02be0a241a4829307960f542eb84c3090a05942e782810ba50a4e2f085df0986177423f828102c9008e166815f07be008c2f94281850228ea144c2930512172a149c3df02bd0a2614483e107950a2614985ae845308a4144429382c20a4c13083590be1055604280830496091c0aa4261810a020c13042cd86b21702149c3e105260b341e5c08501060f2c4a6813112110f2e0428083026604d447142cd82be12fc26485e10bba12040b2828109121144259429382c2021404183e102ad0a1e1cd813701e5084612b82f8839714a4045415f8106243c0af85b5041a27d20bdc59b0a79057e0e585af02f6021404182e1042209640aa83e302bd072e04289530106243c09b89ef026226141f1808512a6020c487813713de04c44c2812f0692297c1e882930b760a1408f89d682f7020c042817b039616f4130c2d705f2092c0aa41cb8796020c487817b130a16b40428157077a1e9c4a983490046175c1e682cd01b6055416e82e10b7616d41438285041a072c25889d70b62168c16185a50b7214dc130417b94be05ec1e58081116a1ea42e585a9070e0e342e385c501b60d74531837913c20ca42e04a6385fa14be01c852f0111298606d867494bf0f2c2d6467586ba0de21e5c08512a6020445a8349020a041c4c28a55076a0f2c4f989e106c207a42cac2fd011614be185852989d214d42a143cb810222d41a4803914aa27820b4c35100b20234517809c8047058404280250046004400c808302d2055c1e582e502aa19d42e5816f0b5105a62d781690b9505962d781650b51144e2de85cf0986175a11cc15b0471144616b82f885bf020410041c18382090c297851085270b7c1494239844e08e224dc5890a250a4e042822d09360a4a0adc5290b29055e0ab825702b529760b9858b89c2166c28145738b1215ca269c4d30b16113a294c59f0a510b1604080230022069c0d282c50401296e0f081e3116129664d781e9113509560f48431087d085e24784b4842b085412a821694af0e8c07f42fb890a034c1ae837685ef0bec12382f694ab0484529c36b0769047608e8a51810201140494a4f8af214fe2c9853e8cf7011409480928abb14f42cd855c8cf3012418a432386060c8a33bc67704ae12e233bc48106ee11642594675819e03341e78349005919ce33986750cf20dfc33d46738ce219dc1c086728ce30e141c58670814f020c0534a4d806e07b40458a4b843e2926270859b0a41025604080948a2f166428b44cf8116138c267853f0619146e17e83f900760c32268c4d10a35291e2a0850d8ace143228cc59b0a31291602c8a438416027a520c09f145728ac28c4a3f807606fc02a806e947b10dc10481d0947711b424445458b32151251cc431087914be2d2852e946f145c2cc84de946b016404f4a33838a01e2518c33d03a128be26f8a2d8b3213aa27bc59909ed28ae2cd84ec8e1715ec2b384e68a17164c285447d81a60dda178c47b08fa1c2a130c261052e0bc20cfc3e90811066e0cd819f0059) (ReplayFast.packedGroup 6 0xc8a37fc04b017d1bf61108b3d146919ce3398477070f1bf41c383830e011bf637f838d0e0d11de1c7847707121bf259bc04b018603041158b3696df0dc44574b6d83ea10fa5b5c12f079d2da626f826a8b3f167c079421b843615625b3c2e104252d9611085210a3e1384516808b0002026a58dc20b16352d8e08381f50119036606c80cf00ed2d8625783c489d713ac0474b5f8226295a5aec205014d086e018805314fa027429e806d059e032c10d81ad038108f6073823d017d2d6e21881d496b3015418d4493807202220d9c02d0a2606cc12f44918922124c1a54b57801e00740d44b558412074a542c2fd15092d4e03180a696a30b8c10b43cb891e0f2a188c32d06220c4c208800f06452d3e1ce834a969b00dc0fb808a96970ed41dd839509422d262668575087d114622883cd05ca12d2295c49b0a552c865908aa8968f044c1d183b4958b0d1c1da4045808a025209fcac509a90446088813f15512d1610280a88a1f143c2be4199831206625a1c15508792d06018843d167f1c2c0454b3d945a147a59dc207145a145c52180071651177e0ef83510bbd2ce6276817b06152cde056825e955b2ab42984b2f800e01ba51fc035147d14ce1028532948f291c0cc415182a2029251fcb2f147d2cd601d83f9061d2cce02c835101392cc62a485508be300d4185806d06c217c2597c4d707f205ec1864b2d89ea2bca595c20b01412ca621881df03a12c9e21881d094870d5c5214b2584ce0c72591c25904252c1e5838a5688e70edc1da84730922118a590c2dd02012c7e2768b1d82aa2c4258dc13106ae02842248b198b0a13ca58bc403034d2c561fc8b109627036c1bd4b11885a10f22aec30b0aba0e4a587c39b06a61332586c107073604cc1e1855f0ac213e42a480f3000a0c6a585c38302e52c2608b80af02012a9e55381a29483068c02a834d06e22902583c14d160b0d2c080849d05192c0e1ce83b2954f135c2708aa68a6704bc055444f8a66113a580c24702b12bfe099839b01e52bf621b81d0951705345454535815e2aa4080814d0a692bee00e81a695f304bc04e4af78a0e13c257ac4d5145a2bce1aa813501392bc602c83510262041c577c09d145e0222576c20d014114d629a83b895d70b7429a4ae981be2aaa573c03d012516360f6808a88e300e42c6423388e208ca572c3b7027a14d2571c355026e0282570c08b15bf14a4186458d8b1a022a56ac37106352ace0f0843703122aca569c257042d14362a7855e87e30d545694275831e10341f8423384ea008a0d5cad50355065e2748ad8819300c40f681bf0ab2139c271850d004214fc29e80710616001c06e8361032e08cc061c0c90026030a56ec1ed037e1564541853c8acf077404543fb8ae2159c1fd4adb8096069401380c095b307742ac4ad783da28fc56aca830ab12b4e09b809c95a307842b9c55909be28b42b9458d8b1a137a2c7c4e709be1344516858e953313b4270808c8adf137c047455387f615bc2a9457386ae2a62121c57304852b3e51b81d0956f0d5c55b4acd86360c2c565c5450a752b262b1854a851f127c1474ac781aa03640164ac5945a0272561c395076a0d841854ac18312074255fc05d00592af6276809e948313542a2831a8bbf081c52085de957713342ba4a8f85fa0fe45474ab98092024a55bc05314852ad60888aa8956708340e84ab180c608140554405831a00b21ffc3ff080a118a072c04b01c92abe1068aad8b0a1122555c05300d92aa605780fe954f00c40444aa5809a29be1b58a6e954700e41854aa186e2166254fc32902892a76029809c953707d42ac4a9980a62a5e106809e94fb014c04f467780c602aa338c39f07420ffc23145df8862081c0e945a7841628d2143c137050e167e002809c8b3710b4105844a8b33016418d459380c602922c8c05309be28b404f458f813e001c0e8458d945a16261038a348aff081c04f41c1806207022b5c22d14f9133e17e84ce838f00fc0e3419f88f6067a29cc1d914b5121e240867688ef0e44338440b88f6102a204c47b08110c2e17e830a861f0bf4187430d85fa0c3218ec477090d08d617f831c844f089c11a4237844e08da18dc2ff063504ee088813a8a6b08b42ef45338a7214ca28ac5390a29147629a851c8a1f14d428744f58a6a13d22a7c59b0a9d13fe2b584fe8adf16242b7456d8b3e16322b3c59f0ad9155e2b385a68a93164c2a444cd8b321332006c599001915562cc857e889f164422745538b1e113a1a0c555068115462a983408a9f15441a045318aae0d02266c54f0681090e2988242801b13340064a95810a020c0ab4a3586a228d21afc0430629035e1af80d6842f120410b4a57810a295a080c0850201040e0428102864b0c0c192431f86060c7a055c083015512ce24084b2852308b414844b5890212d207fc08501fd025e04080968123020404844b9890212e2207c483081d0c86181832087e30c1c1f8431186020c4218ac301062902a604180a8814b020c05240938102024a23ec48508f90dd6242837486fb12141be4377890a0dda1bdc48506f50c5e180831685e311dc1784679860219e22c1c3610769158e2c1856281cb097c072823f017d0da60bd84d6862f013c1b48405062d2a261d08a888277020c09d45858ace1612549c4af089512c61ce83e30961)) (q (ReplayFast.packedGroup 6 0xe8c08983b694130bbc1104a0385aa08624fec49d0871163602585f0838f07742c641b5864200fc1818085015e0e8c52b8101005a036c16e81b5038e097a4ebc39d07c70f8c1da491780962e422c1caa30b06124a2d1c1170b45230602a8b7a909707bc58a47b98746046c1dc47b787b60dc41a683c28b8f0174197803f0b8d080e101884b06721ee43db803f1182036448b48c19412275c101884b067219ec460814513fa00e404584e70b0a2834501805d0646283c2038357041629442244a0d8cf623044eb84711413275c33d81dd118126d601c85668637137418d470186a62ab22eec3610b3b07a42ca40b5816a00b22c6c3610b29148e0298af289a70b7458244a589a616742524203941a19ec460820313fa00d4291808b09be283c21682fd0b1a0e541ce84cd06a628222c6c67b1182080c4fe8a0d0a4616541b08a0f006a022c21684e7091210fc25083b306b2080431345238cf607a4460450b860a1772202c54300fe068a08cc05315ea29e2009c119074602040498013002e2c1a201c0af0be1080e4eb8203141a0ccc18a8679136a0fcc01981ef037e283c1048199043e142c29143158666100a101c8c10666080c5018315136a100e2018a80862b0ccc507834f141a10b401881f70116139c26f8489145a10f44eb83f3148a06fc5268315122e081400780a684072304199831113ae1c04202841908222a044da82030b191c0618f870106ba2e341bb411187520442147c0550c6503f607e828e948f291c1864a51885a2832518c355013928561b08aa292b7081c518857e8f7f0ccc0a247bd86ba0dd22c6c1bf0c2510160fa8a0c81b3016c2bb80d914bd056e2c6815b1649019e1818067080918ce1a68ad48c37122c252431d84da0c722e5c24103511636233823683a723cc14288e0839f145c27b81d3039e0cfc54343d186ae2e5a1a4c349057f0f9c1da40e78b9a172c016406f8f7a1efc0378851057e247402d857714be0f4419c80d985c201dc03c80d901ce06c412f43d180de00fc42842bf93ba0f444c78a1d05de01bc4288099040e1634463803d0126025415f82150c6516364ee820707a2263c50e82ef03ba2d94110812f026204d4290895b142a13841d4808d020a2aa21e8c3d10d3915a627a856887a301bc19c8850857f0afc17b40a181422cf4110423b843e09a4110407580ee10a403a4185831228f20a4c0370b1901c6254846280df186c4ee867b118e1efc50d8a1d00de24740298ab704160d5c276851900e20bac17789f9131e0f9c092821503ba10dc559821f172e26ec0dd84ad095e130c2628a150dae0e741e88143083605245c74141873a0f42037c06f13f2287450d89dd0cf6231c01881dd0ace01c427384e305ce0bbc2688021131e28f409283e7000e0612037c06f143a186c4ee867b118e07c41758b5d044101be50e89dd0f7a1efc007801d00c229444fc807105ce0bbc4c7812507ce0d6c0c1806f083a10a411d8140844706fc0f6822280e3186c4ee867b118e07740384a51943a186c4ee867b118e07c417580708c3b018c191461b8a4213844ee867b15b2231a30bc3b7076a0d2c25484a706ce17721e8c3e107a1181655b820b0c0912e61aa84b88c2b15fc302cb3d043d136e0938a508137081c04d41eb808e07ec04a4195886e2d52038c9dd0442082450d406f8c3610a420e89bb00e2231c4ee8033037e163452684e3040a0084037805100a6029c48e407193ba06fc08e898f0c3a2e7c03884db096e065430b82e902da27e40938604832b2774173822303ae07ac0ca809713f20aec30a4b9f81be263a30dc429137627740df83590c35147621b818903c2112428e81d0972f2e5c04f4b9d80ba01e203ec0e300f92e6e46381e513f116ee2578652830b16ec0c243c586ae04d425783c515e52e6610686d294e7003c5394b9789e616142254b958892147628e858697270cbc02e83228cc30d643304a97807a0252223c4d5145a2a5a1e2c4f309e216142b183c5078e0cfc1b78447080e0c7a19dc1dd118d03ce08c8ae6813704c40ba85030a0213e451680a101360cec00280f2827302cc09c80fe972309040d0440b835e102a5c7c04b0482069c013822f031a0392205c3e9081517ce04283ab051617ca2ccc3510b312dae21684350aa514c621881e7050a0d0429884fb09a203dc0048b5a965b2a8402c8b2d0a992d160978b4486bf0cdc1af45998a8a28b402c8599013a0dbc5b54b8d87c20d6a5c5c1f501152e261778b7c970f29e426b84e102f602241858583820a160a5c2c35d01b60dda5c1c32706252bee0a38592953b2bec54e4b8180aa01b25bfc03515d12bee1768afa96fb0f7c0bc428d829a0a3257dc2eb13012a764c582ef13a51b8e181834a8d67041c24946b180c60c82357c0d30b5917ce2f981008d0b003c57d426180a600c4130468386de1a061a8859880e701cc27144b9826e2a72157c12b01850ab617284b8825b04b404842a5855a0abc15286e285431a0c14d8681052e1a1214dc68305360a84358413f80a604fc03746838d061abc15486b296df2dbc4564b7b806a01b25bcc03901150b0602982c1013d2dde01a80330eed0a1e27b8a2d06aa0a1a5bac05300b21fca5b9c62d0c560e143174b7180a6026a051c05906a2028a592c4671649165601c85948e0f014c037470180ca) (ReplayFast.packedGroup 6 0xf262c9835b07921ac215ac12b076d0a9e018808e854304c4599429f825602bc15a8b08853713245db4237846e14ac0e1419f88f60fa40cf429985420a6c14f868705321a2214fc2a7053e1a2a068c04b0b95033e06780d101492ed65da84ec989307a45934c47814e0b840524a3180a628c2622c0031479310e117822b0096069a620c1dd164d30fe0898ad4987b0dc42e445138106144a61dc1dd0e8930e610482070eb92b0617485be8bc70ba42f1464594562b02320c22d0456190432282a30c9930de39681bf0f012cf659e80fa8ca30fe43284abf810200f455f4b17845e08ac58b4abf845e08c41818abe8a27016c2894c1782362b52311c2010c452b561d18ad48017041c0054bad982e2282005c4f7161e002c57f428b815e0a2c5d64c3583f2300a5d3cba70fcd30ce09583b8986309e4074440587e610141864c2f805627f41a54c2d80422a02615c03314f130a60f2808e984f12843dc4c25869e0dc414784af1847152c2b183c0984302bc5d64b3196620a3a60fc4970871307614788d88a270c04021851298370d3c25783d906e20f1a05dcab9007e01dc05d85a0972b15d421e4af5886e2e5457a4c1980860cd406c40fd83c607a444e40d581aa03f4582473788b212aa069c0d306f506660f181988e6b10dc587425f8e6e1cd412f4c17895e229a3b8c7d90fb6097a3b7c4af0cc50cfe3b7877104bd0756067815880e3129c03840f586ce02c406040f181e203d4004833f03a930561ef817497d32fa44ab810d12810b0e185836107c5039609080e4818b0b0c0624c13974a0f8426f853b0b052ce61b08b3898230f845fc4c0f80ba0cbc19041b7836606dc12f4c0d83ca080a5d2c3e117490f8e1ce812107c5302e1b8870987b212bc3844b27886e2c9a269c303010a02bc58481170746134c2d14c0986aa0b3253fc3e114fd301e1a8835513fd0ad615a80c68d030e0c3404b6186ae0e6c09b8b6085bb0b740ae453586c214d2593c039164d1e9e1ca8bf488df08ac11781a085030a04011846f0771007602580e1003a017c3d34aeb8b462c245758b8e82b712ec0ad4c0588720d2a601c4a30ad92cfe59f843c859b014c1664bc584822f12600cbf909d92c6658c8a8c97ff08ac11682c680fb0ce403e4bc5978a245a5d2c39d0b312ad601c853682730fe45d240e5874604e4090804b010a0e8c55a80af01c92b861f98ae097fb12842754bfb83d21562065c35700a6137c2718a2d0042027404f80cb00d92cfe01c8b3e973b151c5284b2786ae163e106856f8b1e022a167c08b09ce137c2688a2d059d11d627784018a922942167cb27013d083e1988b9c8383100423a80148197032c167820f0381073e142810b039e15ba5fcc4e102f6160a5fbc10702662e425fac03907660edc1b081050a512fce01f80d897e32bf40318303010600fc28980d896cb09045b24a3380b628ca29ac117074614d218dc05506352e3e08b8b8e96070f845814073837e01cc0a444dd95e6015426e4bef87b62eaa585c37f16152fb60fa8a8482e7041c0b94a37946e2d6a5f5c433161d2fa6085810713150eee09083ba97cf0d3456c4be585720bda5f1cb1117c315f45efc4e917152a2e545867697bb15f4274814897b70c1c0c7802c97b30f741778176886b10d41cc84cc9497292c5c54bd7853a08825b5c125077510ce2198b6a94670104519470187361c025eac06306462d4c0dc8b14964f001c5934bd386a62d22556c42d1559030e11f80c297a3153c2c04bcf8a8a0a3a5e6c4a107752f2e09785a297930d7423e80be8997128c2654bc789f22bfa5e2c0270dfd2f0e216834f09992cbe216834f0a9d291e01a851b07f207bc0df8543148e01fc5974bc1893a0a42094c12907692efe52786a188621a825b3c20916cd2ef60dd81a68ae30bbc25784ca8adb10b421f4409834e009c06343fb87d20fec204419f8ada15c40cf4ba19742146a5ddcb9f0a812e865d0854097730ba40848ba3071a05c21e1c39b0a1a0f0a591c25716452ede155815a976b14645934bb380760fe40f78a4c81c308ac11781a6815b00fc07080ad01812ec62d1887c975f0db42314bad822a04025d5c371078529d6067825e81f707cc53a40d581aa03ea5d4c12b07692b0621881e315812e9e54585a2974b10b452642db85b6084a5b3c1db16cd2ac6110812f15610abe12082ae9747042451d4ba187f22e7e2448a3983be28e25a4c42d16912e5e06780b314ad2e4617783dd02e92e3e1d183b88b9f08240ef85ce878704cc1cd83c296f705542904b6785d204241428221039e147a5b2c0af022a1bfa5aec5630785173e57a85cf10952d561fc81ef08792cb6239834a962b164c5b38b5281f70b7407d8158961b04340ba4b0987462c22583c22b045e06a20a8c05f02a12bf6241848500c60c92294c08f0a520c2a57ac18915f92bce1a78b5895b30e6c2664ad5846208b40804ab3815e04540258241018d2a8601c8adf1369053e0a785a2827b0d8406140e5827a019c0724a93828e02a2546c3531525291e01d8a46950f0d3458643d58b260f52152c35116590a6e152829a8bbf01642ef4a81806a29e20adc26702b529461a88aa088ef037423b423d807e08f24fec3ef13f92936546830c8b43012418940d7890a035a24dc49b0b41291604283a30dc5283e067815c941b))) (q (q (ReplayFast.packedGroup 6 0xcb4101890300a62e344ea82df002504a60718129002521164e78129908a27341f0839d117a22a41b58128917b21144e683e1073a00c40d184d709c202240828a52908b01541f0839d006a19ec42248b595022e9426a4845970e22a2420c03500aa1edc4bc83e1073a2e1a3dbc3e1073a051c549814107aa2d445814561825e168c4a34401826a306c20085608f530e7460947a595b6269a39ac2a51205164e17e85c712f20044009832f00ba0c841b789d504060d4c21683dd078602cc4a3450f806a2b7c2ac44d9826a134a258c49709650dee2c980a500be0dea1e9c32d17a90b765288acb0a3506d61ed839b02660d345d587b70abe00145e34199866619e20afc4d9014d03a603580e881ab06642878a3880eb19ec3d287a901aa01d452b884080eb1efc4f0815f00ea27bc06a83e1073a22d401c8bf909ae27a403a89ef034612c44c2415f80ea27bc06a814f12a60e7445a87bf13c200e40af830315f60d2c4c2842b020e298c1b08b030d0e1284606853713e5035603a89ef07c20e7445a87bf13c200e448780d5130a06d44208053170d06d606a898500ea27bc1f0839d116a1efc4f0803902be06d41b08b0307561a1c1da84a112a630340828af113d20c0c1a5842b108906d616e88b501aa261403a89ef073a1efc4f087a91826298c4f48105020e01745c981b512a50b7645a807513de0e743df89e1065e304c4f440d580ea27bc1f18361116a1efc4f080391546150c27488bc80eb03544c2807513ee27a206ac0d513e901962d18b09022e019416e4287820e0a1a06ac3d301a90a1e14384df0d650f4e0af83bd00ea27a40b089130166254c54f89e105fa1acc39a84de81670c0c58483a3022e01941a580b3093a0f4c191491380ea27a454f89e106a60ef41978841006a037c1ed867b116a08f44a985a3025e0b344878063029627fa11ec1330367041c52e86b280eb01d406ac67b116901d618c83bd02be1ea41b88075130a0f6c0718841007e0a94543890f12a615dc52f805b015e0534589814b0b9206cc5848117047a0352071c031148101d603a87bf13c101d61a682ff00720f9c03a854709c205ec5fc808b061a0e542a7843b13e501d614786331082014401f80e300e922f613589f2908f28545a3484589d627ca1e9c3ed08710b8e1e783d3074e0b8a11cc46704722c923d9ca5b14b11ec6124825901d10cae021832b00ba01ea30bc1e51089179617f8be688ef0cbc5f8438788ee0e1a2cdc3570b3506160ec81848ad702bc590404f809e2c5a297c339146506d656a81b489e304ac30b4473810a2c121e2c34708e50b7e1ee83c482ff104430e414582fe27e40a2817f066627e201ecb93007a083e20c820e82ff05fc4c589d30cf622f401c84f112ae2fa424984df09c600842b58a01060614bc489828715d2004c423839d065e2e4c3d8834b05be21142f247b1880e10ac58d8a0a8a5f15ac500817f1316274c33d88bd05fa13c45f4852f0926139428384e300420d844ab87b30f62020c4ad884701be29a453380730376004c4d98b031896070610081c092b70cbc5f9456b8cf622f40bf898b09e22fa424984e30042255c01c87b30f622bc40d1891314ae211a278c17f0cf622f4278810513120e8c5848b210ad605fc10182f7153a29aa278c17f1316274c33d88bd05fa124c29784e506c2141c1d585a307c204bc0098b91040505fe4ad83e702fe244c5028847006a0484503836107c60eac1da801312ae0e541aa813709720b34278838d07062d72503c17f12262814423805313a62a8c29d8a2d1486282a502c3390d3905fe34e817f0672211a0bfc69d065a28040bf8013096305440a38a93096216b40a0845905c527fe5a9830301062c540dc832506ee116422e839f180927de196869c93a30cb43584989815e2fa20bfc17f0062256e33d88bc82ff0154319854d00fe0dc418c83bd148201b44c580dd07ce048434e817f084a2c4c32d83910cb925561ec839b184924462168353089122ee17f8bc2908b07a40ee89d28f5f0004001895a8437151c2a684e100fe13d40a4821a8f5b075c2ca453585de080a089c42d16d9004e089801313120f9c1ad811d1176048419989f713a2281c50282fd03ea10b42ca83611695044e009898907ce0d6c1968a07069e27fa009c67b00261efc4fb40139176044c488801312aa04c4083849309be28b450389d109a70d5c59541138026255408387af0f5a044c4fb8c1906d601344228b8300622a9c4ff41138f5e1eb40898a571089044e0098955020e124c272850713a2080c079c2ef01be2df2009c0f312221efc4fb8013117600e426989ff02262624572884500aa29e426b817b0a6a2a8a572c7af0f5a295e19c8bf281e7134c4ff87bf13ee044c1d1809914ae211407988bb0072168c0578117164204bc0ae8b33167202b252bc4d3180e1efc4fb8113131200d406f8bcb0599163e0f4858e8167006c03182dd14ad019603280b30642036c52b411382262b92625c303092212aa572c3a307ce168c5728b08985b137c5c54c11806e022a171c2e309692ede6238212975307dc0fa89a8959330b427743ab8746045c1da428b87560a2a3dbc63315921eda345c29f0f711a261768178859f07d410382ce8bc30e742f0468787c22ea22e5c3351719032e26f8a2d156e032a295c39d1821) (ReplayFast.packedGroup 6 0x1472093c1270e921e043e083f90889049e1058357085a11242c084e102aa163c39e884b0e8503562088417080e01a406a872d0e5e1cac1058357085a11240d685810e1e05542b086790e36212c39240d5849e116c25a806904a208640ad80d50e92156426f8a2d04ce29f40948b7081ab093c1298251048a1dc420884170ac219e461b878116ee03543e0404f809e01a4128824f0432091409381fd083a0ccc17a826d04361cb4105819a8437115422d84ab02b615443f041fd824e0d64027806904a2093c10c846104a610741968333084a16b4178826d03fa1cac0ad87d883fb0944127821903fa1cb43978725041610b40d68bb30e1e07ac38d41fd84a611842d6815b0f921f045b981fd148e07ec3c041fd8f8200d41a882250e92165410d86810511056e029820b0886056c11081bf03f909b63ae87590eaa10b45d9826398861d3a11bc5cf0ea906b621681ad062a312439241fd956e13b427984e102aa16142ac81fd0f0a1dfc177859b0ed213141f3863683fb07f4216859b046e1d2c5388560846f12fc2b641fd8fba1d141758047028a07ec23741ad8e3600dc29b8c1109ce12dc2c28221097e166a0cdc72b0e5e116c22a824f048a1c8417a84ab0335056e029824f08b612d428f8a2d156e2dc404f8129825e0d540a087d2824f093c128821904ce18d2027c04f04ce093c12882190c3e07fc0fe812715cd013e035806901c2013c0c88251049e086422d8455048a08b4115841b05ea12ac094815b0d261b0c36486cf0da2098c23481ac82b708b4115826d04d208dc36386cd0dc21b7c14b846702b508de134822d04560a6c36e86cb0d8a06bc14e8469046d0a6e116822b09920a6c101829d0d8109b6348869505361a5a094c129043a0aac3da820b0ea504a6127845b096a08b411581290de61b9c37a86eb0de21a9c1368465035b0a8c0adc1af046d04a60ad864d035a08b411581290dca1ba41318469054608da094c465025212ec28a85970639056e116822b0d361a7c35186a50546056a027c06901c2010423783f3032207ec18a85170eba1d640278733086e2cfa28bc4450e921d1421b8b3b1729111628b87d9164e01ba133cc390f4208343a84069883206ec22d8455049e091420f842904ce071403487a10fc21cb422282f5095615462a887b4888b1e8419187490ab2139c25b8c39043d0c8e02381fb160d066e17584a30da101a620c841f0852099c18a822b00d20c8c5ab819b0aba07ec222455d8aba1e6a213c4390dc5066e20c8427085201a419180510376094412782190335110e10583570c29066e127845b096a30e410f863d0c7618fc290844302aa18543ac876109761a82034c419083e10a413381c5062a0944127821904a608c403485eb187216dc2da819b0c3d17ae128825300d208c43a88445041a02042f5819b0d5912f625d84bd0dad11163a8878f164e1cfa133c251048a07245c9835f049e116c25a81bb0432094c31c82670ee21e0432887c084cf1114321864507f21d3c133877a8c8b1d5413387ba8c871d6413387c68c731e843b9878f0f360fe4222c6650c72111433340d587f20352320c74f10961d52070c04101c1174e098868c8b971dcc1fc878e8b2722ec26f426780b20d4410586148473099c11c42ab845a08ac2e9822d04560a7415586988abb01d422d8455049e0914116822b05ea12ac3c484a30aba19022c7cb8b182200e43bb4517947215d42be8a2d0a2e13a43d78b8a8b072dec10f42b587c20e7415a4561808e0382027c755009e1d3a2aec643052e191a2a8c2eb0c810cde10386450b110c3e27381cb09120d845e6844085bf077c0f488aa839700e40e5830e84d70b5417c41cf83be1eca0e6c1dd0f65032e065826a832700340ef8144825309b40d681c2822305140ed88b081b307940e740bd831a069205ac357085a163a059c1e7116d027605e80b4801b00343df89cc801b04a404380b3106e02744bc800d013a25e41f3835b065a0362076c3d90edd036606c8013013a25e409d8947073605144e782fd01b2004c0598837051e03b42a340d9816620dc04e897901b2273408e88a9022202744bc811d01b22734059800d106d044657d8841139d036604e85e112f102ce04e8a0512f1027633d88a9013a27343c587890166004c06c89cf01c620dc60c873481b3027454f89cc81672e342e58327108a20da04ec09d016620da04ec129013a240c3c587890672051406c84cf0082269a077c3391719027604c8161016620dc33d809d115103b659789d481770cdc02d80ba813b027400980ed054a273a076c979120602742c98144813b00443c58789073a0f843d489cf065e2e4c371805d0642101c21583ed06e627541e28357020a124c55784e6801b22a401a800d05be15744a3400d915200d404581d709260414481800d0026027426a853b15561c1c185830d01ba06ec1b083f303261e9204eca2d09721584518400d892600d404583e705fa240c029839d0b062fe429d853f09da04444a3800d06ae2752006c09d01da03bc00681cd0aa1157648184df09c628b429f84b90586004a16fc3e709c614fc42341b3826a3022059c0b3025319ec45440b38022058401a8129139e0cb406f820307be0b7c358836f0aba0d840598947047a06cc009812f160619dc45ecb51028102ce0a780b285bf)) (q (ReplayFast.packedGroup 6 0x2441f988f1012a2a84433409591e2025404883f3060223d447d810303f623bc5dd851a8207025400b812c812b0bdc04a409191e20c0447a88fb012223bc28d854103422e7a048c09511e2040c04882b903f608bc4334103802e00ac04a81a502060bca0d2c26f04ee069a081c1a1012a0d0c01482d305ae17bc08181d2812323ec04a802b002e06a415d809110ce077c11841a1860223d447d83f911de02540d088f105ee077c0d581ea834302540158017034a2f940d3409583420254477830111ea23ec28d8541091210c40f1843c83430c0447a809511de0fe447d409583b202540d0823510ce0c0447a80390449068604a83f3060223d40228867007208b4186409583b206844338095046b23c40fd8234812b005c04a41a1834200ac00b88f10356069c120823591e60bac47f41ab860606ac47b4231860623dc015801703560692117c30311ee00ac00b81a9034e075c0d5c1bb038a06ac3ff422d8a8613a40d0808a83d707ac43341d991e223f410a82090bcd05fe0ec817e817706fc01980ba845712442d2422583ae2b8207fc3a901fd088e0fa8b110aea15f451684e9148600045c5421b822e0e8c2d1856b02b901ee02e833100f508660f781bf0c09076e02381db0289011e0eb81dd112a07644b98047025902c6058804b025609041b380c6837b0e941a54049809224dc0ef8940830b311c0ac417f84122bd2024c049126a08640bf893d030a204402a8049126e00d433d887b0b2a06ac04581bd09be138c2a280210a7e01b4186846b04360e0c26e83fb0469086e33d887b030a204401a808b02fe24f4271802109be15142ca836106360a3c19e893f14fe2c0c0828bfc830b012449a818502fe24f449b852f152e23840fd821b1286250449c84ed09e610b410485df02aa12dc5eb843e8437162449b4185809224d443d818504330c5449d41858072022c26f8a2d009224d40bf893d126e14bc2c488e082ff012449a818512860c54297803d127605fc4704185865a06145ea88e0830b2504408894300a624dc2168ab704160f4427684f302aa12dc21f8221097e2512024c049128105fe593887a8177014c38382bd14850126024893b07f2146c2a084891622250a024c0bb102224dc0df818510f601241998a6f083e186205dc18510f605fc05d88e082ff05fc49e8337126d05fe0c2887b02fe00f4408417f830a21ec1948679126e06fc4a1817f0c0a23820c2c943126e0864408855909ce13440c24219928600dc10c893b008624dc53783f317c5086601b893717c2212a0fec585151906b60ee8c450acd06860f488fa83370904025840883330b8453a417d874e0f320b2c003011d057e1ec8c2482b710b41ab8164828f07845934129841a00dc0f0856e824f28bc5184123945a12e207cc1070262180a070c52b09ad013e07c879b009e075c070877303d2079c39f800d008e0c8c20f846e81c303e4070879a81f3013c0ef80f9009e07643bf40f9809e048c04380f88247013c0eb822f0456049c20f81230351049e02781d7045e08ac0d08123808e077c3a240f983ea30ea070c1e3009d03562c8855880d3084c054404f809e116c127846104a603543ec8069096a1f744fb80e1028e2a4c1f285ad05c503863e3846104a61f441be8093895e0dc432f406981aa1f6403480930e8a093c1298251048a0cfc3ee82ef0f7e01bc01c852501150356027824f04a2084c58a8a5f08b6117c21c809300d2020c122825302be0e541d180d50ece1c5412f87650b262a6a06ac093009e093c12882130152116c22f84390106057c06a83a304a60e740ac869d014e003c58a8a5f00d208ac11880e102fa02fa070c431045e08ac0708bff03fe107421481a681c308b4115820105321c843a080130f562a6c2f284de81ab093c1d18253073a04840ac4093809e020c22f845b04a2093c12982130872029c054815f001e024c07c812301a901a60278251049e0384027812700d21cfc094871f0f36056c3b98033033229343c74199824e01a439f8ab9066616841d8835a82b71e6c3d0808308be116c128824f008e07ac1098439162a024c3c480a902be1e4c082839501f20bfc1a785310ec504a6041845f08b6094412783f30f3604a433c835b0f1e0fe43b98047042610e404983ad02bd04a61f98429066615842e54127886e1e82034c04f04a2093c03480e18426297a034c0690e3e2d043cd40698f36013c03485130a5e172a034c3f300d2310c3b983f9154a1e3a06ac39d02b101a638f804f03761064214861d03561e4a027c069009e1e843a880d50e3e038409385730e7d049e1f9879b0ac21dcc1fc81990f1d0386027875101aa1c7c02987a10f3610b41ab8267013e2d0c27640d584ce013c3d0879b085a1d441ab8069049e116c25a80d50f262e4c2038411089203841af85810ee61e3c1fc8b1c81ab01d43cd842d01aa1e3c0938575087a0fcc1fc80e10ee5049e2168a2d0aaa028c546812f02821e5a06ac0590f360d5c1af83f3163a2af2027c04f00d20944127845f08b6105c2078415082212d406a875d0ec21d6409387130252158433c82370e9d04a63ae842d0e6600c42ac853709ce12dc13181bf044612fc26486aa824f2afc070835f0e661d3c5ee864081ab094422f840f0822101c03480d5157e03841af81270fb2081c3a2877f06ae) (ReplayFast.packedGroup 6 0x82459441a585d214d200bc017034904b600b812c8457005c1154299802e2b1a0dbc017036d027600b809c852f005c2484291802e2d3a144c01708e509d600b834a805b005c01641ad89c214640d6424588ea1622114c49f0521076e0188035111d073e21b820917a22a32021cc0f17260d7c021841305f60caa08ac3690a3504061d883af0591039e0838a99054100ae041821480532cd45278b54804b122c1658228803f07cc0ed40178056005c00f8029004a04540738245091e12041838305009e118c2368100804b176401281150b99009601284c1039e1742122c2450ba909be1a38450837b0c140de426d869a2fba133c39d0d0d098e01c830c84bf0ff413a4043866a010a129c2d9042d0076030801c81cb30fc072425186a610d2127c2ff165d091601281cf022a00ac00b801f0052174426380e6846f04dc024422f88622aec35041fb85be0cec4ee40b3973607a405941cf884a170a0bec2e5042d02460fd820d04122412012c30102fa28740be8237039e0244012802b048a218c4d18075045e2b5c14a89cb01a2245c1208423084217b411c85f6848b05f433d88dc82fb08dc0e7867b004a0c0412288cb11321fec01a84050cf6091411b8075039e1fec18088cb147e229c0ef8091005619ec012889901a205f2122c07503ea02442d9423780ea0c0c33d88d3046e07d4512423786062894181867b11a60c045098025133208bc048802b046e0fcc1fc80d1138108de181867b11a60c045428a12846b0d440e640f1850a03c2117cc0d02fb01d4048802502fa080a0e7c115046105f617b85e2822b0d642e14101860a0c0c2e88391070a16ac35785c88183082c21683d0812305f4095867b012205f418383050e9a1d2c0388343076e0c0c1f08375060619ec46983e1187a2362048c17d012203041b08343002e00a461081150566031a060c7ad02010246048810103ae16542e1836101820ce441140c1846e075c0808b7909c6008401c817d002e00a4117409183ae04045bc84e30a7e28540eb810116f2138c29f8aa3020200e40eb8b7909c6008411b8017005205f406080dd170202440838343060e0c140e787310e5e08d20e7c017005205f406081cf0122075c0808b7909ca141c18283030d5e15dc0978b0b0b9108de18187cd0f96075c080817d06860c1c182859506c208d60388c32839f075c080859506c20c0c11a89290f9a1f2c048817d060e0c1403887b91606073a11ac075046a02440eb810116f2138c01080390b860ce40d1880e846b075c23881008123075c0808b7909be08d40128303133228b40488074846b0094181899903ae04045bc84e3134605f40108039002e00a42ca84cf06c225dc297882d045f015403680dd01810406180817d020219ec465802513260c0c50981d70b860ce453d885482030c0433d88cb0f8a00944c987c3020e08bc4af850b02020db43dc422f860219ec465802513260d1408281070be6257a112c031058105f603a82030cf6009417b817d158222620bec02505ee080c180817d1582264a0bec1d700722de426f84e30a8a00842ca85c30406009417b85bf05d205f44d2833909ba20b2048c0250122169c4d2417d84060094181899905ee2b0403a4025804a04841174101860e0c0418287c30f8a01c2012c12107ce04740be8a05068a0d0c18080250606058c1b682350f86284c42a87c5006213c42858203143a123c08081f9011e089426f8bcf143108d61a18163023a05f41b08237094e08d211bc361023a05f401c830b0a8212241b6834302c61284027850b00ea1f7c08987e2846b080c080820300720c2c2a184e9185105f60908301119628143fd80350606234c3a6874b06c20d141a1802507ce058c1b684f10956123c185853b0a8a05f460e423186720d6a117c343057d0406014834302160a54117810102c60f9c24a85a5076908be1a1830112be00e41f383b506c22a8c2a1896917be01d2108c24b042108b6229873682fb05040be81430ce908961f0814114c205f20fdc9df040e247a0f5c1f50886082c0008a4a833309f40cc41d983be222a023c0471301074e16b82d5015107461ce83b6839f28841438962839b07d410382cf0862000c00081d1145615fa0e5c1d7152e06a60e781cd0a72228a0c9c1e70325010e0218312819b04140d480cc8293139c0a44199836206620d5c04d06660c4a0d4c3e70352204c0d5881906d62a7c2f0881b103a207c17f834d03ee10c45a541ab8352204c1f3881503da06ac1dd84a1103e0fe45ee8440835706a440f8361102620540f683f9039506a640f81a9102e20540f887150e2e0f9c0d588190072074c0b184a1104210b429b41d3872a0e7440e882105fa0d4c5a484a3104506ae5528a55062e19c20d4c815103e0f9c21881a902c60eec149839506d6207440c82fd007230b42668353104106a638b8715103e12842538255035215f440c84e9034300e45c540cd820a012408688170342207c06687bf10322fb440a40cd8f7e206406683610b3a207a0c3c187177903361f9824100960abc063819b019a11fa0d0c7bf1032204c0d083f9103d06863df881900720c342a184e9034106a655280b107fd06961d08491077106860a48814825b2a245964103890a120c18f40c58496091c0ae40c1818a030204ac04d06d61a2a048c30111ea)))) (q (q (q (ReplayFast.packedGroup 6 0x10403d8c0f0672058407d820b005611f422c839f042a10e413a8085152a0282015c40d080e0f84015820b06ae0a4421584490b0e13d4269812f183e16a207dc0c117261034020807b181e004407d847d08b20e7c21340fb80ea0f7c008840d07c20a4420a82150872083414b8497046d030619c80c104160c540b081150286233c46188cd09b2090c279839b096e220407d82991171050e10581610656235415080130532055c44182150ba50456015820b02c20e741f082750856045446982ef07be1bb413586d2822b01641298a3481830ce445680750182100445740c180ea0f7c1f08215173102862ed8135047500ae008802b041617a2019c007028605fc050805300660cb45c680c10f7e045408c88ab0432231a060c8a311362eb406040338142037c0298183006606043df81b30229060e0c181818302076e1998b8c81430d5c3fb87ed0fd607bc10581db065a2e343fd87f505de02820edc7f70fe61efc0ed41b9918a06e4465423f83660b3411dc131110508ae2238a80822b231446a81151141060e155889e83032dd41f0839d0302060c2cc87f3119e230c08ac1151501060e26a853b18561fdc28d87f083032dd43f5889d116a227a0a1c007028605fe435887510d2173c3df886e8287050c0c08b93080e05fc0c141cb9412232a0c1c20b06ae228c453842d0892161c29381cb141106060a183390f7e2e340c18181119e0cac46a418183de076c46688c307f206020edc1ef085a082c51a86fd09da0bbc0aa8b551195060e44f832b1141060658f84d882870ce40b088b1113606045c98143115601d417e83f907be060c1f08411042a083436a4183915e0194181887c8303226c45888ad0f7e22ac28d82dd0a762e9445740ad874602b205dc3e103a1001e05d800682c70f8453f822b03a1001e33d889502c6219c21681811132001c3f480531116082c5c683d1095e224a003c42d06ae2e4c203888b041611242c085870a3213d40038a428303224443387bf111e0bf4445832b0476224c1ca83e10651058e3df888f06720cb43f4889103b6222c18b84ed09de05ec01085490645050e1af8411172502ee08e8a0501761f9443a87bf10de04b4439873302420f9c216886b176621a4025814310e20cb443c8019095e0f641a48330828700d402a828f06e2151c2a6817b00fe0c2c2f888c106c2035c1c68387084a1bda096c1210285040e5df830a8177281405d81628033012c09083670032031c17d8377047e090412b80db05ea060200cc10306420c7c00c840d025905f616783ce81770f9c090814302fa27dc18e80bb0656233c44f815b062a230a0bec17d03060c54462431d8242050c4fb835707ce22b45b78b590a96158c03a88af07b2306c18e865a860b1c2446e4163824227dc3f9814301471fd4528854d09ea1fb410580a3025e04dc182414393ee0e740b18142866b0f642fa833185ae1bea195c4750b4d0ca6216820b00b2169c129c3d109de12b42a486830799060e457815b11a905f645780bb1141058e1f3816302fa094c0c1432587360bfc21682e282b700d455b84ed02f62b0c0ad432389ba0c2a18ec12f115e035c09b8b5f10f90c0e1ab83d906050b3e0be83cc82870f841ce8141079a050c33a85ad059e08b4581426b84d6092450142e5810a0b92181c39b06050c6e43581f310d905ce0988172862f219c55b889686270ea413a40ff8036014457c80fe819b041c066430f956205c2183c3070866153c2258449091a0fa42a9430788f211ec22643058b461f9a181c42d0a1a2d82144c3a3022e0a22180c10b019907865918184831307840c48acf16f10b3e09289d6825304a4430409f976a027a0dcc2cf10fd06de591806315fa020c109824903720c9406b81b6825320cc21b812885e706ec5e242e785ce1bf2175c1f705d50bc61ae83b282930fe45cf814880af07d404584e700ae137a176c1f1149202320bfc35702fd0bae1fc82ea85a3082c1ab843703ba06b42b784ed05a102b608b80ac823300d408c42eb861e2de202bc4b70b0a28b402b42e5815e2f6c15941098212168a061c3db01850a661d1811b0b4615ac5078b6482130e8c042804b022e15ac14c40c386aa0e6c08480c280f7071403d40c381862e8a014c42d005102b6554856b015a0572171c34d16610b460008a4282b70bf40ad8ab684870bf40ad84d88477056c2d3422396260dea063c0d71792031a0f5c0df04c106be0988ba2825b0db41b3812c80af07d4216820b06ae088c0f58a430b36169c269823b089206bc205805705a2090a0adc4f502b50b8617781e5841207740d685b081e3079407842df97ee162c35942d997962c3216bc4b10966126413a42d581ba01ea0e7c353039d0b4e2b183c6824f049c2ac42cf897215a45b042cb810a09d2160cafd15150ace60b82b2857f02e447a813311c90af61c78628846f1b6425e86da831f00e42944185830a0292061c5030a0213e4516859e814304d405040b9826a08da05bc05908ea0fc204ec18f0096020c00e8bdb034e027405b80b901850ae60ee883c85372edc0534007800e0a6a146c5a3051a2c22159c0b115660a2c5d7409586d60254575429985320572061c0c3166d0abe17b82a30c910aae15288a08137042404d42a3834a01d4176800c851302bc2b582888543169c1058b3c8537) (ReplayFast.packedGroup 6 0x235c1f080d10c962994300409b81be0f6c09a852315ee05da02ec0cb018a00b400080c3007e16f404d81dd01b60ba408680f512ce286c09886b302d2139c2728a23096e141c197805d035e05bc0b840f5821a0ba4000808d09ce12dc07a80f902ce0e340b4833914c6284402e816e81f3043404684e50a0e139c2ab82e9000206bc0ba812f028225ac25684ca81eb02342728507000205c45c4813112d5036e0008959028a04c40838b6309ca141c0d28c150405026e0008885117e026c068c3df11bd026e174809a8187032c062802d0002039c2de80c303ba0344174810d011a13942838a3b02e20f6c1c68a63142d03464ac8013050e27ea061c001110a22fc06188d681970a24062c4db0132031406881570002039c09580db01f2032c4b240db91ae032e1ed80ca81a304ac13380bb06ce03041ce83e102fa01f45698674818b04ac04c8b090b460344158851101760312068c28b1612021409580db07c20c4c05d843913fa0adc1f580d10352181c316816d0c49036e0168099042a04ac1d1856b0b460a6410d8a0f018a06a40ff80db050203d407f816b040e19fa07fc6b707121ae207ac099042a081c33440e7826204d44b2405780d618345328056818704c406140d583d207cc3f740d3838e099a065c60f06b2184205ac37501a603d2058c521043d01f61f0839d00f70de40a0402d8cf600b400088b280e304ac05880710175015e06f85f8806702c4038402d805a00044f8402d805a00e402b80330d662bc42728507000201d44f383df172600fc0b9841905a900ce03d802d0002254401989e7054a1ea44f64033805a015c1d180010f46004402780391726303c371840d085601d403e83e106e60f1409c803280fb0264050407b805a000426789b080af00b400080570d66138c0108b7f107d015e016800112a220fc1d180531502046426b8bf907c227b2016c02d0002277c2de8a9f03d200040f5882101ce2162019c11b001900b6000809513bd001e5408a830d6500060008099000e015c03e8315005a31041ab81cd131d00b603e8001013207bc003400181320004043807a8003000405a8099188200aa000c67b013200ac05a80cb07c20e74600801101960e7413a8001006600fc1ab802d129e04c457640cb800202640158033016a01f44f58287129e0e8c2d181170ad6057406d8c0f054a2792000c099000200aa016c3571612045c05789fd01fe00b2019c0b5006606cc3f640b58196026401582d10cf602d2065c087019502d604c802b02b600cc00085bd107900ce01980b506ae026410580d5000d02d60198099016a021c00340b5825201f40198981006a02d44454033806604a6065807d06ae050c094814712f507be000898082b700044ee414381be0d5c0ad4139821a07e404fc4a309d5000e0868a5d014500061ab820d016a07a40018001013d04a604c8138821317fc1ac86008197026403d407d8212058404c8057032207bc03e800706ae032c0948c410f3a20f41f38121027e253c1d180e517f22e744f2413f80a600e409b812715de050c09f81d7021603740dd8bc5028904a642d87cf025227aa0f7c1090132058462480068213058404c813900de07bc0b08099027201f408441ef82c20264003410982120b4441c40cb823a032a094c03905fa082c1ab8ab709da13cc0bd858502520c320dcc42d0891032e04c802b05a202640b0802b0196015c0dc8053039700e41f2839d02420f8c5fc836109ae1654036853d03ae185c06e82f28373026401580cb00fa06ce624883c819701f40b0809900ae04e401581910f221e3441c80cb13b901f60b0809900f9060e17f82e281e3042c078418187ba15c204ec457013901f602b81c500f9056e1068224819700c40654139862a015a01bc03703ee04e20a3c20b01ab077406a4109806202d202bc057000e04240a38182822b10ac14841098f7e25bc01b818080af001c02b83e702421efc568803106ae045417e810904162adc0ad84ed09e61df40bd858504c604a6551836306ca0c1a084cc49135d015e50283e702421efc1ab8109006e015c175812880af20e4391872700ae2142084c10907ce26a441889bb0416171c5488ba905ce26da0c1cc4112d906063b6876b131e015c4bd417f87462fe42a34109807204220a1c031059902e609785a3017104563bc87751352015c4dd4109905e20cc38e871900ad028e0fc808e80f719ec015403386ae014c115402b800e00cc015807b0fca028c439831510de00d45208871065a170443c80fb85ae16ea051c7e510d6058406f83e110f20bbc1ef864b0c020844618407b805601ec0608315065a0d6c1eb80a30fee1fb43fa87fb085a082c58c84d881830cb45c640a381be0d5c0b080a1047e00d40dc40a1810a0e8c0848c2f161101ee015831516ea028403d80a3054a22bc4628ac90b4d02865ba87f3115a230c5648ab680f700ac1f0839d062a2dd403d85990a3e1354540809103f6072c455407b8fee0ca43f6402b862a00ac43782fd008221d421680c1181e2e4c03d840d06de21e41ef80a110e611f41a983c308b20e7c43284390595030618a802b10de21d421682fd10d60ce40b08871069e028443983db06e20f0c43282990b4621b418d820114ee0ba435a40a1805621ac19c83e110f20f7c10a82090da500ae0608b93081a)) (q (ReplayFast.packedGroup 6 0x214c005867b0fe1002e09a800b103204ec017400b8086210c41c81350016213c3db8b6701f5002e428842d1072023407d8b630016137a046c043108621442168855186a27dc2ba85e51099010e428813500861edc09d884f103227dc42a839b109a022e12780d080872144216883901f600bc40c8b6309be010c005884e808703ec4288839005e2064083804309420ad2017c83903ba04d402b80fb0e5221440b584e7011a022c5a6810d005e20c42d1884316ca09040a582e5056611fc1f5868482d703ec25b883904120884177885481f703ec1ac882b02a605ac4138083105a0b5c07640fb82a6209c415816b010603ec41641538cf61fa40b581cd08560f841ce8153020a076c4128039105207a45fe8bf482a719ec3f48b8d07c20e740b5815114fe02ec1b083d50942054c414821704aa0f342bc86750a7e0c9c551882483df198c1ac865283d714341e0415f93be20e40af89d883c327944a7883d12aa27c20e8c34d06a6279a065c34d019505660f080a680d30a6c02f815900d102060408083005505761ed83df023100ae015815c838312a40e041cd81060a42016c1df00590006000875a839700043ab41c78002202a0dec001101906ce0008924835f000448e41a58002242a0cbc00111f5061e0008800830b00044934183800224520bfc00111d905f600088e282ef00043fe41758002239a0b9c00111d105be000880682db0004401416b80021ffa0b4c00111fd059e00088f082cb000447a415d800221da0adc00111d5051e000892c828700044864141800224ca09fc00111f904e60008920826f000448f413580022012099c001120904c60008922825300044844127800223e2091c00110110476000891a823700044954119800224ba08ac001120d03fe000891881f3000447b40f5800224c2078c0011201039e00088ee81cb000440740db80021d7a06cc0010eb902fe06c853301e1006e00d866d0d7e0e3c35d401b803619ac1c486bc80370e0c1c0866e801f006c00780be80bb13f427d84d109ca05945ad404383ea017201ec0db171a01d40008909095e0d4c1ec80e5007a303c2e3804310d60dbc243890505fa019400088f1002224240ab88e3020e04cc1e1867d0d1e10ac1d6827481cb000448483d9095e0d4c483837101ca168c471839b0782157c127890a81cb0004484890706e212bc1568b130df1036e02d857714be2e3434e812f040a01d406d825d15fa1e543cc81851836015c2b2842b03f9036e0278bf281a3157c2c08c1b168a0212065c371184618ca062c3590df102e605c8274818715b4527830a817309bc05c83cc80f711641d3807b01730e9c24b8274816f117421c81bc810b10b4546405d811a1c2c08940598736060a029c205058100b61048489096e1344588821f147a0fcc0c340198f061e1c25240018f7e000408e802c8003016405b80010032014c42980311436128404c40538002014c02e8a2313e221843d480c3144d0176016812100020f9c02e81a103ea137c2ca854506c229fc5a380db01ce09843408a1e80bb000401684cf07ce20fc04289ed00ba05fc0734053800200b405c89f110c2014c56e89c90396289c1aa80010fb600b4090813f01ca259a05cc4a10072026205bca050059017600089e714a227b202cc00111b6232401688b30172234402c8a050ff10166000802d006a291c45281210096016402e88d680b3000402c8a51016e151c2a6888502f601fc20140b993ee00b200cc0b9003203140378001019603e450840cb80de00b40008a0d0b8e2574429803113be2e2c26f8a2d0972032c50b40c5803202e4062802d000203442e380f514450346000802d141a259c01c8861077604841b082930616289c091853a818b006405c80c48033000400c88d10172034401640198002236c46480b9000222cc027802d0b8e1fe4523832d114a0eec0908293003103e611a89de81eb00b40008a0d0f52259c05b8a2681cf000407381a103ea137c0938545026e0a3c4b040e78002279c05b895081b7000442c8821016e2172068ca0d110a02dc46b80cb82420742062c02d0bba0eea061c1970a9a294205cc3e70059026e5e0822904e9026621881e90a6d021602987a9039626aa02ecba50a760b0a016c67b00ba076c02e8001005a225c4c887a90182265a02ec02d00022674000802d112e017441580b9024e07744c1405d800200b402e8085000200b444b80990f52265a04cc8971726104420c8983136a139c24481dd13420f841ce84cf17ea25d425082c5022a10fa042c001005a26744c180851322010c1228996810b00040168897133a260c0ee8355007226d426f8a2d0a8a29444cb820715c615bc024842b148901762de899080af02141d18274805b19ec01680c501360774065805d0002030c174810d00ae259c43081310b71015e04d802d018a0174061810d03ba0234272850700ae0e745c6843101a1015e01682e90136032c04c805d018a00040ab80e7161a015c1ed885c81970214016805d018a00041d1809b03ba030c08680cb06262e3421580d103d62182068c3e1000202340f584e709be12245d2843f10b212841938bf510a5032e04d802d018a0174061810d05d20774000808d09ca141c16c83db03d62172061c1dd000207ac424409b805a017406280010ff222fc06f82e90136) (ReplayFast.packedGroup 6 0x281400580010052077401f802f041e2e4a017c339007e08c41eb802f0b2a0abc2e0836102560b5c05680b50c1207bc0ab864f020e183c1df8172805f0bf409f819702d203e4093834f0b9e10b4257837101ce07ac050839b0091002e0778001805200240ee855909ce122426f859506c60d941b0850f05fa0044005802f00ce0f9c09080c9009a0eec25081130396000408d8beb02b501361f38b4706c20132033c03905fa049c0cb89b503ba0d4c21684df0b2a14dc56c8361094201765c78048805f002c00880290012037c0b0802f022e086c5cb815d021100be06f803900ba046c0b981f51536041c2ca84df09c613942a280210a0e13745c4802f0261017606f816100720bf41ed8a4106a608f40ad817503ea2a6c216832d0b2a137c29b8361099a128415783951865000e004811901be000a026c59503d207740d24033807a050a015c165025a0472008c7bf025a002c004867b005600cc099816700220f841ce8b8d01722fe4196836f0a8e2bcc08a40338012002c019867b005600c4096842d153607d42718537004212841f0839d171a0cb45fa8165034603fa019c12d0012065c0d783e1073a037c33d802b17f20d6c26b832d118206ca005c00b005319ec015400b828600a4005813e805300a40a38009006229040c280f515361394283832d028205840a38bf700ca05fa014c0090066135c2708028806704b409f8031034603040c24029953603d2005c3e7025a051c00487bf026e002c0c181f10b2a0d840908b47028205fc1ec810b0c15002e07a811f019203c4096814701b6036454d81f509be16542a28361051e2dac562803304be0612004c04d001605b433d802b038e061c0fa8071024600a4575817706020e6c142808100ba03dc08c8009146e028a005c04d038e10c433d802b030e07d4014806701f60f9c5b584a1087e15f4274808116f2002a033c067001601340b08071012a05ba033c04d0cf600ac0c381c700e2048c014803901ca0b7c04c8c2702ed0136026807b005201c4033883d10b6218410484370f7e002c17e8b790312137c4198b0f0096023c40f4067809a019c41f87bf0232159c0338029086220fc3df800b011620d4025808f104201c442e84df0bca0f4c42c408b82920132033c029035610c4005808b00160bf40268119086200a403883f900ce20ec417804b011e20545878b6880cf002c1fb83f9009a046403d806701f602c40f28b79013209a417482ef09ce134451e81950316186c24d81c280cf002c17e804d023210c403d802900e20f9c03389f7024a2d2c1a9834f10ad022e026807b167d0136038867b0fea00a4026808f0fce0e6c045831100160bf43f687fb039e1fe2047c68b0511022e33d804d0fee10c401487f30116023c3f3829f0511023e33d87f708621fcc04584a100e21fd41a682ff0fda0e6c117408b80e219ec3fa834d05fe00a45c787e707360d042b1826d01f60f9c1dd404d8cf61fdc3f6804b009a1fac5d0800a810300a40d540678276020417e8071085a019c00980430602027a033c42d07ce00a41a98066810301c433d87f70fea1fb43f787e70736020425187fa81030bf433d87f70ff203545e9406782422d2a029caa30a76030c45d84a10f4d00a60da80cd0cf61fe403887f5010200a43f987bd06e21fec16b84af018a302a014c1b50052155433d87f900e21fd41a987f7085a1c3c01582fd161e1f9c196861d0d62101c1ae83770372092c12c8052805319ec01480fb0d3a019c19687f280cf01c433d87f5005604ec3f3839b0ff219ec01580710fea1fdc04587fa8053156c33d87f900e21fd41a987f7085a00ac047836107b60dac00582fd00521fac03387f306e20e4c1e180dd0fce015c5848b65093a0a32033c67b06c21fdc04787f906d6002c01487eb05fa01c43fa83db06a610b4015836713a2012c038867b0fea1c3c388802b01020dbc06b83770786019c1258ba6811f0d841b5800b0cf6023c3f640cd86c2023e2ca807b83d20ae2038c67b00f61fb43fc8209035a077c047802b025a054c0e6842b0e1e1c440a7804b0fce2d9c3f7812b00e2090405d83eb07de069c25081bb0b0610fa047c16b0cf601ec3f681ad0fd6173c3fc407b835a07a40d68b8d0666002c03d81a10b2a139c1b08489011e099c06881bc811f2e34199800b0b2a0d840d68119039a2c0c21584a10a6d01ee0968153030e01ec082857b019901ee0968153171a0ccc005839d07c22fd4008832d00f60464047818f09ca0d842838a7f025601d425582a305ee0f7c23686ef071e05e20dac36b001506b60968153107a19ec3fb81c707c20e740a7881f019a076c0058bf914c6140c1b08a7f025605141748bb9168a0bb20b7c177024619ec01580fb019a06d454f816e82d71efc00540b183ba08240584135865e0f22058c1ad0161046601c8031001501f61ce807d017104361ce80b9065a01f603d80b700f903460728c0302d901f62d6807d04ae12d2046c22d05e101ce01a8acc80db01d40a184af0251010e08c87d70faa010c52b885e808701d40178a21145219ec46c803100aa046454d81f515ba138c4e38021062a068c0368a19133e03742ca869d07ce0d8411184250ce500be4fb811900c6311c5a9899f08ee217c06f802f0cf62362017c075023211dc42f87d500e6271c02581b68017))) (q (q (ReplayFast.packedGroup 6 0x7e2ca8016803316541b08087003204b406282010182007c3134019852a000c5bc84e30042139c25b802b037e06ec28783f30b2a0d84019802f0006143c1fa812d01022de4271802109ce12dc01581bf09be1514244859506c60d9401a82fd007e0a3c01d803903de094408983d9003100fe09689c509ba27dc4de403b8a8a000c147803904a212bc00c8112807327dc4df4033825a020408f819b1396272403689c28057087c29e820500a2025200bc011000600940158033006a0bf401c803b007e173c2168b0f0a760c2c186836107e627dc44f869d07ce10a400b403f93ee234201dc9f7119d00e64fb80a3110100ce019802b8056235c1a6805506321a741f380810852107446f80c107b20dc4354807301220d8400b402b814600ac46a85cf005e2282015c081063200ac46e8325110d009601288948057030404940258022224c0128891086200ec444834d00aa0dc402c807300920d845598288804b1ce400888930e760bf4001832d112e02b41a984370412101c44a801512222ab438085810b0e0e641cb81550a32149c3508b11032a01a41fb83f5089e0092008c02b002100b60258241005900ce06288cc805f1a7433d8429083a00fa00fc425008d00560eb8045002a06a40ee801e802b0054017812d07ce27dc060803303be2354467837111b602041824015802a00ce0d4801f800600f200ac1a9007a077c00a88d50f7e07ec01a8a41119e00e40d4804b048204ac063832d014d0056096802f03ae06a40278039003e02ec1f087471162003419680ad11ba1064208803305de0f7c00a82bb0dd9010613c80e8807f012c0038083033a021201ec04100ca017c01e400980b600fc04c8095007a066400440698412077c110404d80d60722004c04d001100f601e800880cb0714004405f8672002201fc03f00110106020800880b7016c004404786b2011a029c08b000500be0178038804b0a74012404d80b601da01ec05b00f100ee0f1803b08622a3a01bc27705f100ce1f683c48007031400140078096020c0d382410401000e001867b000e22bc006c0a900e20f841ce80330cea099c0464007800619ec4598075115a015425783d900be023c0978bb08007001c001869d01460f9c096800b006a030420b8429083a01d40408037012600344a840378d3a107421483e7025a021c00589eb13da00dc4d6801706c207a402940178242005c1dd819b038212aa006c055001600d4035834d06e20f6404981e100b22b3438286a90e061e7c217846b06c6067a003c0030d3a028c1f3812d001600d417e89e312960e6c03a808101820f6421289e513ce074421684af0e121334386853b07020c2a001c06b00160c24003879512fa279426789ab007a252c01585a300ae01344f1812f0142000c0068b6505661ec423f83eb013900f6005800712fa041c3598a6309ca0d842838a6713c6099c01440078016015401e8065000e002c01a8a41034603844a64065807a00ac00580351482068c03289ea807b0154005806901d6045c057803d13020a3c26785470a9a25b40bd807f0b1901a64c18981085a002c0248059002225fa01ec03d025a00ac024403d92fe028c4a6400b8f7e01a44ef803d0012032c4bd80c513b2038c4ed83e100162e3201ec3390079032e03a812d13b6028c4a4839b0d3a031419c815e80070f6c00140698cf622aa000c069000103260ac8000818b0f4c00040c385360002005c00b021903061118000817f02fc00040bd8016058a05dc00b052102e61878000813b027400040178016005a05bc1d3000102d61bd80008163033c00040ad8c3a0002055cc47000102a60a88000803b007400040a78d620002052cb150001028e09d800081430534000409f8156000202dc05b0001026e0548000813302940004095814e0002031c063000102460488095037e22bc03a80931165025645288a10126229a048c5c51159023e1cd80ca806700040198222808f011c32d865507161972041c0830001022e0f68612810b00040d38685031a0a6a041c0bd14e60a6a030c00100c206c4053408180160b5a03ec97b03ba223a03dc3df0d1101c600583e1073a02e2036c3e701d9019e1258b0080cb2a0c5fd405f869a0a3c1b882d30a950136000805f02960292023c359008e19841bf8658808f0e041c286568073185c0c98110806705442d6402f808e07a40ec402b829e0002014c001001605445c683e1073a0cb405c808d0b590046008800100160f84096867b00520d84015812b0176128403e8135001200bc445859d130100be01a812d01a6040c44a402b911a16740a2402980020734215812d1606099c53f84a1111a0514082803903d213aa00fc00b08b202da008c00b025a012414a82850136004433d86228023079c00f89808017020c000c7bf0052000400583390065002e0058001001200ac0178011025100be0b380df077a038c1ed8115047a0cb4032817c8057069409683e7025200ac08a832d00ea01b419a402b825a04a41f3800900720154147834d06e22b342a3836109c205ec1d5826302fa016421d8558801704cc000c029000206bc0ee800b001204642ac84e709c613942c280210a0e00bc0b0802b026e04e40488084805f00240b280df034603fc1968b8d0272047403282bf17b1002e5028165026e0b8409c40018002) (ReplayFast.packedGroup 5 0x2322007c00d0012002c00081050f7e021c007801101660a9c272850701e62872008c12b0001003e000812b0016002454d84e50a0e138c0108031001a000408287bf001e068c0798a12801f002c0048a9b09ca141c27384b703ea0004082800b001a002406f82a30171003600c800d0f7e19ec03e8009004a263c2ac84e7091200044c88993180604ac4c3400d803200340248009006a0004082800f00c6004433d80250112139c26f84d109ee04ac05f81448023002400c80110cf60092008c00f0012000c00b8001020a002401a808909be13dc27384d100c600640068049025602fc4c6400f8032002401a80030002041433d80250112004c26f8545001e005c4cb8545051e0022007c01900120a3c4ca400d822e0002003c3df07b6010a000c0190012001c05880e90492091c006802905120002006c00d000e002400c80b101d209f4139824900820b1c0048003002a1894309821d05b6187a006c0070cf6003c0ff8009003202c4074827d048e09241268213014a030c00e809b001a075402b83eb0565003e33d8200800f004400c867b03fe08045b28241001e1bfc04a80ab0192009c2d78b8d083a001a00bc0390025004600480030f7e006404b8011003617ec05981dd002e0bdc15185fc8037004400480190006025c3df802b03ba181c017801b0c420bdc31282a9130e04f400f401b8012006400180970056077401787bf05ee02f41198625010218bc31884c313260e3c00f4011812e00b400a8023001200640158033005e189c120800900061efc00c896f0022007c19683610466030400d4033800606440df805300c209c402640238012006404b802d0056000c00a82950c42008c0c881bf00a60184019804d0c4a0b24123827f0c5e08e41c884c30c5a18c41f083ca804700b400a8607005e188414a8265044e14b427f810f01d600dc16484a90076008c31783910c5a040415e403b803200ec309827f0c5e0e241c8862b0c5a0f8403380b4807706ec14184250c4d00de00c803704f618bc1c88389071e18b4315862907c22e1405a402f81be0022016c0150bf500ae06f8024803300bc00c87bf00de19ec07e802b119204b446289f70182230c0408093119500ae0048003025a2a6c27384df09c612dc2a28021005606fc4dc89f7051e26da004c05b009e017c061825b001100963df8025111d004e0088019008625fc0ee899b133a173c2168971007600f42518559002600b4273403b803225fc0ee8ab4807300644da84e7091207742b684a1085a16541b084df05fa2c3c02e401f802e077400f4037816e0be2019c0b7006d006634e805f02c219ec00b80150031)) (q (ReplayFast.packedGroup 2 0x2c0c45e809e800b00340148007001a002400180df0cf600a4005801905ee0a8c000810502f2140c28284f900422a04002800f001a00040828043022e2bfc443400f854629b4325400380060022005c00102560034004800f000204143df867b118e037c00587bf005222dc46588c500f6128c28485570302) (ReplayFast.packedGroup 1 0x204ac00680090006002c00081050546037c0028a6309260d8427184e50042141c54080f30bae05c40288043025e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17243 : (runProg 6 (evenMask 217) (s17243,get4 s17243 0) p17243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h102 h103 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6736 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),(R Z7702 u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,(R u116 Z2582 116),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6923,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1430 91),(R u121 (R u91 Z3038 91) 121),Z5089⟩,⟨⟨Z669,(R Z7093 u119 119),Z669,Z669⟩,(R u101 (R u65 Z1692 65) 101),Z3469,Z5799⟩,⟨⟨Z826,(R (R Z7431 u88 88) u118 118),Z826,Z826⟩,(R u44 Z2226 44),Z3820,(R Z6394 u119 119)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6777 u119 119),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z7790 u128 128),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u116 Z2688 116),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6954,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1506,Z3158,Z5361⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R Z7136 u128 128),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,(R Z1813 u103 103),Z3546,Z5986⟩,⟨⟨Z930,(R (R Z7486 u118 118) u119 119),Z930,Z930⟩,(R u110 (R u101 Z2310 101) 110),Z3877,(R (R Z6486 u88 88) u119 119)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6828 u88 88) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u74 Z1350 74),(R (R Z2779 u38 38) u56 56),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u74 Z507 74),(R Z6991 u128 128),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1542,Z3270,Z5509⟩,⟨⟨Z755,(R Z7304 u118 118),Z755,Z755⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3639,Z6058⟩,⟨⟨(R Z1011 u52 52),(R Z7538 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2403,(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z6562 u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6881 u118 118) u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1395 27),(R u121 Z2944 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u74 Z593 74),Z7053,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u91 Z1596 91),Z3373,Z5584⟩,⟨⟨Z777,(R Z7368 u119 119),Z777,Z777⟩,Z2117,Z3753,(R Z6166 u128 128)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7651 u88 88) u128 128),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u110 (R u104 Z2463 104) 110),Z4250,(R (R Z6710 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6743,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1152 21),(R Z7726 u128 128),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2616 u52 52),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6932,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1470,(R (R Z3101 u108 108) u128 128),Z5116⟩,⟨⟨Z674,(R Z7113 u88 88),Z674,Z674⟩,Z1712,Z3473,Z5822⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7439,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u44 Z2233 44),Z3830,(R Z6450 u88 88)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6790 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7847 u118 118) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u120 (R u116 Z2692 116) 120),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z6971 u88 88),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1512,(R u110 Z3203 110),Z5390⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z7144 u128 128),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,(R u116 Z1847 116),Z3564,Z5992⟩,⟨⟨Z934,(R Z7502 u88 88),Z934,Z934⟩,(R u101 Z2317 101),(R (R Z3974 u8 8) u72 72),(R (R Z6492 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6837 u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1380 91),(R Z2829 u56 56),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R u74 Z511 74),(R Z6999 u119 119),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1552,Z3277,Z5521⟩,⟨⟨Z760,(R Z7333 u88 88),Z760,Z760⟩,(R u101 Z1902 101),Z3645,(R Z6094 u119 119)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7564 u118 118) u119 119),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2415,(R (R Z4020 u8 8) u72 72),(R Z6594 u119 119)⟩⟩,⟨⟨⟨Z139,Z6887,Z139,Z139⟩,(R u27 Z1399 27),(R u57 Z2953 57),Z4952⟩,⟨⟨(R Z616 u108 108),Z7063,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1620,Z3380,Z5660⟩,⟨⟨Z787,(R (R Z7396 u118 118) u128 128),Z787,Z787⟩,(R u110 Z2160 110),Z3757,Z6294⟩,⟨⟨(R u21 Z1105 21),(R (R Z7659 u88 88) u128 128),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u57 Z2490 57),(R Z4382 u36 36),Z6716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z7739 u119 119),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R u120 (R u116 Z2674 116) 120),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z294 u72 72),Z6937,(R Z294 u72 72),(R Z294 u72 72)⟩,(R Z1498 u85 85),(R u121 Z3136 121),Z5327⟩,⟨⟨(R u74 Z698 74),Z7123,(R u74 Z698 74),(R u74 Z698 74)⟩,(R Z1759 u102 102),Z3508,Z5956⟩,⟨⟨Z883,(R Z7451 u119 119),Z883,Z883⟩,(R u44 Z2242 44),Z3841,(R Z6455 u88 88)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6796,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u37 (R u21 Z2710 21) 37),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6979 u88 88) u118 118),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1530,Z3232,Z5432⟩,⟨⟨Z726,(R (R Z7170 u118 118) u119 119),Z726,Z726⟩,(R u116 Z1854 116),Z3577,(R Z6028 u128 128)⟩,⟨⟨(R u91 Z967 91),(R (R Z7510 u88 88) u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u110 Z2368 110),(R (R Z3990 u8 8) u72 72),(R Z6522 u118 118)⟩⟩,⟨⟨⟨Z88,(R Z6845 u118 118),Z88,Z88⟩,(R u91 Z1384 91),(R u121 Z2931 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z546 91),(R Z7007 u119 119),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1572 27),Z3326,Z5540⟩,⟨⟨Z768,(R (R Z7341 u88 88) u119 119),Z768,Z768⟩,(R u37 Z1971 37),Z3663,(R Z6122 u88 88)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7638 u88 88),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R Z2432 u103 103),(R (R Z4040 u8 8) u72 72),(R Z6678 u118 118)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6892,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u91 Z1422 91),(R u121 Z2976 121),Z5021⟩,⟨⟨(R Z639 u5 5),(R Z7070 u88 88),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1628,Z3386,Z5746⟩,⟨⟨(R Z798 u8 8),Z7406,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u44 Z2175 44),Z3786,(R Z6340 u118 118)⟩,⟨⟨Z1109,(R (R (R Z7685 u88 88) u118 118) u119 119),Z1109,Z1109⟩,Z2537,(R Z4514 u36 36),Z6721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z7762 u128 128),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u120 (R u116 Z2680 116) 120),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z300,(R Z6945 u128 128),Z300,Z300⟩,Z1502,(R u121 Z3143 121),Z5340⟩,⟨⟨(R u110 Z706 110),Z7128,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1765,Z3519,Z5973⟩,⟨⟨Z906,(R Z7460 u128 128),Z906,Z906⟩,(R u37 Z2290 37),Z3866,(R Z6476 u88 88)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6819 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1330 u10 10),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u74 Z495 74),Z6983,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1537,(R (R Z3262 u119 119) u128 128),Z5461⟩,⟨⟨Z751,Z7296,Z751,Z751⟩,(R u116 (R u104 Z1863 104) 116),Z3620,Z6041⟩,⟨⟨(R u91 Z980 91),Z7526,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u110 (R Z2380 u102 102) 110),(R (R Z3998 u8 8) u72 72),(R Z6532 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6854 u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1390 91),(R u121 Z2940 121),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R Z7030 u128 128),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1586 91),Z3353,Z5570⟩,⟨⟨Z773,(R Z7351 u119 119),Z773,Z773⟩,(R u120 (R u104 Z2054 104) 120),Z3670,(R Z6158 u118 118)⟩,⟨⟨(R u21 Z1096 21),(R Z7643 u88 88),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2441 44),(R (R Z4048 u8 8) u72 72),(R (R Z6702 u118 118) u119 119)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6900 u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1426 91),(R u57 (R u27 Z3012 27) 57),Z5033⟩,⟨⟨Z648,Z7077,Z648,Z648⟩,(R (R Z1657 u88 88) u128 128),Z3443,(R Z5767 u36 36)⟩,⟨⟨(R Z803 u8 8),(R Z7423 u88 88),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z2220 u108 108),Z3813,Z6363⟩,⟨⟨Z1115,(R Z7694 u118 118),Z1115,Z1115⟩,Z2560,(R (R Z4734 u8 8) u72 72),(R Z6729 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z7704 u128 128),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R u116 Z2583 116),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z6927,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1446,(R u121 (R u91 Z3040 91) 121),Z5090⟩,⟨⟨Z670,(R Z7107 u88 88),Z670,Z670⟩,(R u101 (R u65 Z1698 65) 101),Z3470,Z5817⟩,⟨⟨(R Z827 u72 72),(R (R Z7432 u88 88) u119 119),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u44 Z2227 44),Z3823,(R Z6397 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6778 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7794 u118 118) u119 119),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u116 Z2689 116),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z326 u5 5),(R Z6956 u118 118),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1507,Z3173,Z5370⟩,⟨⟨(R u110 Z712 110),Z7140,(R u110 Z712 110),(R u110 Z712 110)⟩,(R Z1814 u103 103),Z3547,Z5989⟩,⟨⟨Z931,(R (R Z7487 u118 118) u128 128),Z931,Z931⟩,(R u110 (R u101 Z2311 101) 110),Z3880,(R (R Z6488 u88 88) u119 119)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6829,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1377 27),Z2823,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u74 Z508 74),Z6992,(R u74 Z508 74),(R u74 Z508 74)⟩,Z1543,Z3271,Z5510⟩,⟨⟨Z757,(R Z7305 u119 119),Z757,Z757⟩,(R u101 Z1898 101),Z3641,Z6062⟩,⟨⟨(R Z1013 u52 52),(R Z7558 u118 118),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z2404,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z6566 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6882 u118 118) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1396 27),(R u121 Z2945 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u74 Z602 74),(R Z7056 u88 88),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u91 Z1597 91),Z3375,Z5587⟩,⟨⟨Z781,(R Z7369 u128 128),Z781,Z781⟩,(R u44 Z2119 44),Z3754,(R Z6246 u88 88)⟩,⟨⟨(R u21 Z1102 21),(R Z7655 u88 88),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u110 Z2465 110),Z4328,(R (R Z6712 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6745 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,(R (R Z7730 u118 118) u119 119),Z1158,Z1158⟩,(R Z2618 u52 52),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6934 u88 88),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1483,(R u57 Z3112 57),Z5127⟩,⟨⟨Z679,(R (R Z7115 u88 88) u118 118),Z679,Z679⟩,(R (R Z1734 u36 36) u38 38),Z3491,Z5829⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7441 u118 118),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u44 Z2235 44),Z3833,(R Z6452 u88 88)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6791 u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2700,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),(R Z6972 u88 88),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1513,(R (R Z3206 u118 118) u128 128),Z5416⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z7164 u118 118),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,Z1848,Z3568,(R Z6018 u118 118)⟩,⟨⟨Z935,(R Z7503 u88 88),Z935,Z935⟩,(R u101 Z2322 101),(R (R Z3976 u8 8) u72 72),Z6498⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6838 u128 128),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u91 Z1381 91),(R Z2830 u56 56),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R Z7000 u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1554 27),(R Z3288 u56 56),Z5529⟩,⟨⟨Z761,(R Z7334 u88 88),Z761,Z761⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z3647,(R Z6098 u128 128)⟩,⟨⟨(R u21 Z1044 21),(R (R Z7565 u118 118) u128 128),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2427,(R (R Z4022 u8 8) u72 72),(R Z6598 u128 128)⟩⟩,⟨⟨⟨Z141,(R Z6889 u88 88),Z141,Z141⟩,(R u27 Z1402 27),(R u57 Z2954 57),Z4957⟩,⟨⟨Z618,(R Z7065 u118 118),Z618,Z618⟩,Z1621,Z3382,Z5662⟩,⟨⟨Z789,(R (R Z7397 u119 119) u128 128),Z789,Z789⟩,(R u110 (R u74 Z2161 74) 110),Z3763,Z6309⟩,⟨⟨Z1106,(R (R Z7679 u88 88) u118 118),Z1106,Z1106⟩,(R u121 Z2519 121),(R Z4384 u36 36),Z6717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R Z7740 u128 128),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,(R u116 Z2677 116),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6941,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R Z1499 u85 85),(R u121 Z3137 121),Z5329⟩,⟨⟨(R u110 Z701 110),(R Z7125 u118 118),(R u110 Z701 110),(R u110 Z701 110)⟩,(R Z1760 u102 102),Z3512,Z5958⟩,⟨⟨Z896,(R Z7452 u128 128),Z896,Z896⟩,(R u44 (R Z2245 u36 36) 44),Z3854,(R Z6458 u88 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6803 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1307,(R u37 Z2712 37),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R (R Z6980 u88 88) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1531,(R (R Z3258 u119 119) u128 128),Z5443⟩,⟨⟨Z728,(R (R Z7172 u119 119) u128 128),Z728,Z728⟩,(R u116 (R u104 Z1856 104) 116),Z3596,Z6030⟩,⟨⟨(R u91 Z973 91),(R Z7519 u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u110 (R Z2376 u102 102) 110),(R (R Z3992 u8 8) u72 72),(R Z6524 u118 118)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6846 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1385 91),(R u121 Z2933 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z548 91),(R Z7008 u128 128),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1580 91),Z3341,(R Z5544 u36 36)⟩,⟨⟨Z770,(R (R Z7342 u88 88) u128 128),Z770,Z770⟩,(R u37 Z1972 37),Z3665,Z6126⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7640 u88 88) u118 118),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R Z2433 u103 103),(R (R Z4042 u8 8) u72 72),(R Z6682 u119 119)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6896,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1423 91),(R u121 Z2978 121),Z5022⟩,⟨⟨(R Z640 u5 5),Z7071,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1653 u88 88),Z3388,Z5751⟩,⟨⟨(R Z799 u8 8),(R Z7408 u118 118),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2207,Z3789,(R Z6354 u88 88)⟩,⟨⟨Z1110,(R (R (R Z7686 u88 88) u118 118) u128 128),Z1110,Z1110⟩,Z2541,Z4526,Z6722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1202,(R (R Z7766 u118 118) u119 119),Z1202,Z1202⟩,(R u120 (R u116 Z2684 116) 120),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z6947 u88 88),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1503,(R u121 Z3144 121),Z5341⟩,⟨⟨(R u110 Z707 110),Z7132,(R u110 Z707 110),(R u110 Z707 110)⟩,(R Z1787 u36 36),Z3524,Z5974⟩,⟨⟨Z910,(R Z7480 u118 118),Z910,Z910⟩,(R u37 Z2291 37),Z3868,(R (R Z6482 u88 88) u118 118)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6824 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1344,Z2760,(R (R Z4821 u8 8) u72 72)⟩,⟨⟨(R u74 Z498 74),Z6987,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1538,Z3265,Z5473⟩,⟨⟨Z752,Z7297,Z752,Z752⟩,(R u37 Z1879 37),Z3632,Z6043⟩,⟨⟨Z989,(R Z7528 u118 118),Z989,Z989⟩,(R u110 (R Z2381 u102 102) 110),(R (R Z4002 u8 8) u72 72),Z6534⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6875 u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1391 91),(R u121 Z2941 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7034 u118 118) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1590 91),Z3357,Z5571⟩,⟨⟨Z774,(R Z7359 u118 118),Z774,Z774⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z3725,(R Z6159 u118 118)⟩,⟨⟨(R u21 Z1097 21),(R Z7647 u88 88),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2442 44),Z4198,(R (R Z6704 u118 118) u119 119)⟩⟩,⟨⟨⟨Z191,Z6917,Z191,Z191⟩,(R u91 Z1427 91),(R u57 (R u27 Z3014 27) 57),Z5039⟩,⟨⟨Z656,(R Z7079 u118 118),Z656,Z656⟩,(R (R Z1658 u88 88) u128 128),Z3446,(R Z5773 u36 36)⟩,⟨⟨Z804,(R Z7424 u88 88),Z804,Z804⟩,(R Z2221 u108 108),Z3816,Z6366⟩,⟨⟨Z1138,(R Z7695 u119 119),Z1138,Z1138⟩,(R Z2563 u52 52),(R (R Z4736 u8 8) u72 72),(R Z6730 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R Z7724 u118 118),Z1148,Z1148⟩,Z2587,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6930 u119 119),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u21 Z1455 21),(R u121 (R u91 Z3041 91) 121),Z5091⟩,⟨⟨Z671,(R Z7108 u88 88),Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z3471,Z5818⟩,⟨⟨(R Z829 u72 72),(R (R Z7433 u88 88) u128 128),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u44 Z2229 44),Z3824,(R Z6398 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R Z7795 u118 118) u128 128),Z1254,Z1254⟩,(R u120 (R u116 Z2690 116) 120),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z6957 u119 119),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1508,(R Z3181 u46 46),Z5371⟩,⟨⟨(R u110 Z713 110),(R Z7142 u118 118),(R u110 Z713 110),(R u110 Z713 110)⟩,(R Z1817 u103 103),Z3550,Z5990⟩,⟨⟨Z932,(R (R Z7488 u119 119) u128 128),Z932,Z932⟩,(R u101 Z2313 101),Z3881,(R (R Z6490 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6834,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u91 Z1378 91),Z2824,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u74 Z509 74),Z6996,(R u74 Z509 74),(R u74 Z509 74)⟩,Z1544,Z3274,Z5518⟩,⟨⟨Z758,(R Z7306 u128 128),Z758,Z758⟩,(R u101 Z1899 101),Z3642,(R Z6090 u118 118)⟩,⟨⟨(R u116 Z1031 116),(R Z7559 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2406,(R (R Z4014 u8 8) u72 72),(R Z6568 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6885,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1397 27),(R u57 Z2947 57),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u74 Z603 74),Z7058,(R u74 Z603 74),(R u74 Z603 74)⟩,(R u91 Z1598 91),Z3376,Z5605⟩,⟨⟨Z783,(R Z7390 u119 119),Z783,Z783⟩,(R u44 Z2131 44),Z3755,Z6258⟩,⟨⟨(R u21 Z1103 21),(R (R Z7657 u88 88) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u104 Z2470 104),(R Z4330 u36 36),Z6713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6746 u119 119),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1164 21),(R (R Z7731 u118 118) u128 128),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u116 Z2623 116),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6935,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R Z1495 u85 85),(R u57 Z3117 57),(R Z5225 u36 36)⟩,⟨⟨Z685,(R (R Z7116 u88 88) u119 119),Z685,Z685⟩,(R (R Z1735 u36 36) u38 38),Z3495,Z5851⟩,⟨⟨(R u65 Z859 65),(R Z7442 u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2236 44),Z3835,(R Z6453 u88 88)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6792 u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u37 Z2703 37),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6973 u88 88),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1514,Z3211,(R Z5421 u36 36)⟩,⟨⟨(R u110 Z717 110),(R Z7165 u119 119),(R u110 Z717 110),(R u110 Z717 110)⟩,(R u116 (R u104 Z1850 104) 116),Z3569,(R Z6022 u119 119)⟩,⟨⟨(R u27 Z941 27),(R Z7507 u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u110 Z2359 110),(R (R Z3978 u8 8) u72 72),Z6514⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6839,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u91 Z1382 91),(R Z2831 u56 56),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),Z7004,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u27 Z1560 27),Z3317,Z5530⟩,⟨⟨Z764,(R Z7338 u88 88),Z764,Z764⟩,(R u37 Z1969 37),Z3651,(R Z6100 u128 128)⟩,⟨⟨(R u21 Z1049 21),(R Z7633 u88 88),(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R Z2429 u103 103),(R (R Z4024 u8 8) u72 72),(R Z6600 u128 128)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6890,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u27 Z1403 27),(R u121 Z2973 121),Z4958⟩,⟨⟨Z619,(R Z7066 u119 119),Z619,Z619⟩,Z1622,Z3384,(R Z5710 u36 36)⟩,⟨⟨Z793,(R Z7399 u88 88),Z793,Z793⟩,(R u110 (R u74 Z2162 74) 110),Z3776,Z6311⟩,⟨⟨Z1107,(R (R Z7680 u88 88) u119 119),Z1107,Z1107⟩,(R u121 Z2525 121),(R Z4432 u36 36),(R Z6719 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6767 u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R Z7760 u118 118),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,(R u120 (R u116 Z2678 116) 120),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z6943 u118 118),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1500,(R u121 Z3138 121),Z5337⟩,⟨⟨(R u74 Z703 74),(R Z7126 u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1761 u102 102),Z3515,Z5966⟩,⟨⟨Z901,(R Z7458 u118 118),Z901,Z901⟩,Z2276,Z3859,(R Z6460 u88 88)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6804 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1328 u10 10),(R u37 Z2714 37),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R u74 Z488 74),(R (R Z6981 u88 88) u128 128),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1533,(R (R Z3259 u119 119) u128 128),(R Z5454 u36 36)⟩,⟨⟨Z733,Z7293,Z733,Z733⟩,(R u104 Z1857 104),Z3613,Z6038⟩,⟨⟨(R u91 Z977 91),(R Z7521 u128 128),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u110 (R Z2377 u102 102) 110),(R (R Z3994 u8 8) u72 72),(R Z6526 u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6847 u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1387 91),(R u121 Z2934 121),(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z7028 u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1584 91),Z3351,Z5566⟩,⟨⟨Z771,Z7348,Z771,Z771⟩,(R u37 Z1973 37),Z3666,Z6130⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7641 u88 88) u119 119),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2434 u103 103),(R (R Z4044 u8 8) u72 72),(R Z6686 u128 128)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6898 u118 118),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1424 91),(R u121 Z2979 121),Z5026⟩,⟨⟨(R Z642 u5 5),Z7072,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1654 u88 88) u128 128),Z3390,Z5752⟩,⟨⟨(R Z801 u8 8),(R Z7409 u119 119),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z2217 u108 108),Z3810,Z6361⟩,⟨⟨Z1111,(R (R (R Z7687 u88 88) u119 119) u128 128),Z1111,Z1111⟩,Z2547,(R Z4562 u36 36),Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R (R Z7767 u118 118) u128 128),Z1206,Z1206⟩,(R u120 (R u116 Z2685 116) 120),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6949,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1504,(R u121 Z3149 121),Z5350⟩,⟨⟨(R u74 Z708 74),(R Z7134 u118 118),(R u74 Z708 74),(R u74 Z708 74)⟩,(R Z1789 u36 36),Z3525,Z5975⟩,⟨⟨Z914,(R Z7481 u119 119),Z914,Z914⟩,(R u110 (R u101 Z2304 101) 110),Z3873,(R (R Z6484 u88 88) u118 118)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6826 u88 88) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u74 Z1345 74),(R (R Z2776 u38 38) u56 56),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u74 Z499 74),(R Z6989 u118 118),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1539,Z3267,Z5478⟩,⟨⟨Z753,Z7298,Z753,Z753⟩,(R u37 Z1880 37),Z3633,Z6046⟩,⟨⟨Z995,Z7534,Z995,Z995⟩,Z2382,(R (R Z4006 u8 8) u72 72),(R Z6558 u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6876 u119 119),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1392 91),(R u121 Z2942 121),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z7035 u118 118) u128 128),Z565,Z565⟩,(R u91 Z1591 91),Z3359,Z5578⟩,⟨⟨Z775,(R Z7360 u119 119),Z775,Z775⟩,(R u121 Z2093 121),Z3726,(R Z6162 u119 119)⟩,⟨⟨(R u21 Z1098 21),(R (R Z7649 u88 88) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2445,Z4242,(R (R Z6706 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6920 u88 88),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1428 91),(R u57 (R u27 Z3015 27) 57),Z5072⟩,⟨⟨Z660,(R Z7080 u119 119),Z660,Z660⟩,(R u37 (R u1 Z1666 1) 37),Z3447,Z5789⟩,⟨⟨Z809,(R Z7425 u88 88),Z809,Z809⟩,Z2222,Z3817,(R Z6389 u118 118)⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R Z7696 u128 128),(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,(R u116 Z2571 116),(R (R Z4740 u8 8) u72 72),Z6732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1151 21),(R Z7725 u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2594,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z247,(R Z6931 u128 128),Z247,Z247⟩,(R u21 Z1467 21),(R Z3074 u52 52),Z5115⟩,⟨⟨Z673,(R Z7109 u88 88),Z673,Z673⟩,(R u101 (R u65 Z1704 65) 101),Z3472,Z5820⟩,⟨⟨Z830,Z7434,Z830,Z830⟩,(R u44 Z2230 44),Z3825,(R Z6399 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7846 u118 118) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u120 (R u116 Z2691 116) 120),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6958 u128 128),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1511,(R u110 Z3194 110),Z5372⟩,⟨⟨(R u74 Z714 74),(R Z7143 u119 119),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u104 Z1845 104),Z3551,Z5991⟩,⟨⟨Z933,(R Z7501 u88 88),Z933,Z933⟩,(R u101 Z2316 101),Z3891,(R (R Z6491 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6836 u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1379 91),(R Z2827 u56 56),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u74 Z510 74),(R Z6998 u118 118),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1547,Z3276,Z5519⟩,⟨⟨Z759,(R Z7332 u88 88),Z759,Z759⟩,(R u101 Z1901 101),Z3644,(R Z6092 u118 118)⟩,⟨⟨(R u116 Z1035 116),(R Z7560 u128 128),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2407,(R (R Z4018 u8 8) u72 72),(R Z6590 u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1398 27),(R u57 Z2950 57),(R (R Z4893 u8 8) u72 72)⟩,⟨⟨(R u74 Z605 74),Z7059,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1606,Z3378,Z5607⟩,⟨⟨Z784,(R (R Z7395 u118 118) u119 119),Z784,Z784⟩,(R u110 (R u74 Z2150 74) 110),Z3756,(R Z6286 u119 119)⟩,⟨⟨(R u21 Z1104 21),(R (R Z7658 u88 88) u119 119),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u110 (R u104 Z2476 104) 110),Z4380,Z6715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6747 u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z7732 u119 119) u128 128),Z1167,Z1167⟩,(R Z2646 u119 119),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z6936,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1496,(R u121 Z3132 121),Z5297⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z7117 u88 88) u128 128),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,(R Z1737 u38 38),Z3496,Z5954⟩,⟨⟨(R u65 Z866 65),(R Z7450 u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 Z2239 44),Z3839,(R Z6454 u88 88)⟩⟩,⟨⟨⟨Z35,(R Z6794 u88 88),Z35,Z35⟩,(R u121 (R u91 Z1295 91) 121),(R u37 Z2708 37),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6977 u88 88),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1517,Z3219,Z5431⟩,⟨⟨Z724,(R Z7166 u128 128),Z724,Z724⟩,(R u104 Z1851 104),Z3572,(R Z6026 u128 128)⟩,⟨⟨(R u27 Z945 27),(R (R Z7509 u88 88) u118 118),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u110 Z2367 110),(R (R Z3982 u8 8) u72 72),Z6516⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6843,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1383 91),(R u57 Z2929 57),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z544 91),(R Z7006 u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1570 27),Z3322,Z5537⟩,⟨⟨Z765,(R (R Z7340 u88 88) u118 118),Z765,Z765⟩,(R u37 Z1970 37),Z3661,Z6114⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7634 u88 88),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R Z2430 u103 103),(R (R Z4038 u8 8) u72 72),(R Z6677 u118 118)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6891,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1421 91),(R u121 Z2975 121),Z4963⟩,⟨⟨Z622,Z7068,Z622,Z622⟩,Z1626,Z3385,Z5735⟩,⟨⟨Z796,Z7401,Z796,Z796⟩,Z2170,Z3780,(R Z6338 u118 118)⟩,⟨⟨Z1108,(R (R Z7681 u88 88) u128 128),Z1108,Z1108⟩,(R u121 Z2532 121),Z4492,Z6720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R Z7761 u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,(R u120 (R u116 Z2679 116) 120),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z6944 u119 119),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,Z1501,(R u121 Z3142 121),Z5338⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z7127 u128 128),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,(R Z1763 u102 102),Z3517,Z5968⟩,⟨⟨Z904,(R Z7459 u119 119),Z904,Z904⟩,(R u37 Z2287 37),Z3864,(R Z6474 u88 88)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6818 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1329,(R u37 (R u21 Z2716 21) 37),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u74 Z491 74),Z6982,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1535,(R Z3260 u128 128),Z5456⟩,⟨⟨Z739,(R Z7295 u88 88),Z739,Z739⟩,(R u116 Z1860 116),Z3614,Z6040⟩,⟨⟨(R u91 Z979 91),Z7522,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u110 (R Z2379 u102 102) 110),(R (R Z3996 u8 8) u72 72),(R Z6530 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6851,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1388 91),(R u121 Z2936 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z7029 u119 119),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1585 91),Z3352,Z5569⟩,⟨⟨Z772,(R Z7350 u118 118),Z772,Z772⟩,(R u37 Z1974 37),Z3668,(R Z6157 u118 118)⟩,⟨⟨Z1095,(R (R Z7642 u88 88) u128 128),Z1095,Z1095⟩,Z2435,(R (R Z4046 u8 8) u72 72),(R Z6688 u128 128)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6899 u119 119),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1425 91),(R u57 (R u27 Z3003 27) 57),Z5029⟩,⟨⟨(R Z643 u5 5),Z7073,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1656 u88 88) u128 128),Z3441,(R Z5761 u36 36)⟩,⟨⟨(R Z802 u8 8),(R Z7410 u128 128),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2219 u108 108),Z3811,Z6362⟩,⟨⟨Z1114,Z7692,Z1114,Z1114⟩,Z2558,(R Z4580 u36 36),(R Z6728 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6776 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z7789 u119 119),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u120 (R u116 Z2686 116) 120),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6950,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1505,(R u121 Z3150 121),Z5352⟩,⟨⟨(R u74 Z709 74),(R Z7135 u119 119),(R u74 Z709 74),(R u74 Z709 74)⟩,(R Z1812 u103 103),Z3545,(R Z5982 u88 88)⟩,⟨⟨Z921,(R Z7482 u128 128),Z921,Z921⟩,(R u110 (R u101 Z2307 101) 110),Z3875,(R (R Z6485 u88 88) u119 119)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6827 u88 88) u119 119),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u74 Z1347 74),(R (R Z2777 u38 38) u56 56),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u74 Z506 74),(R Z6990 u119 119),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1540,Z3268,Z5485⟩,⟨⟨Z754,Z7302,Z754,Z754⟩,(R u37 Z1885 37),Z3635,(R Z6054 u88 88)⟩,⟨⟨Z1001,(R Z7537 u119 119),Z1001,Z1001⟩,Z2401,(R (R Z4008 u8 8) u72 72),(R Z6560 u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6877 u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1393 91),(R u121 Z2943 121),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R (R Z7036 u119 119) u128 128),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u91 Z1592 91),Z3372,Z5579⟩,⟨⟨Z776,(R Z7361 u128 128),Z776,Z776⟩,(R u121 Z2106 121),Z3752,(R Z6164 u119 119)⟩,⟨⟨(R u21 Z1099 21),(R (R Z7650 u88 88) u119 119),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u44 Z2454 44),Z4246,(R (R Z6708 u118 118) u128 128)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6922,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1429 91),(R u121 (R u91 Z3029 91) 121),Z5088⟩,⟨⟨Z666,(R Z7081 u128 128),Z666,Z666⟩,(R u37 (R u1 Z1672 1) 37),Z3456,Z5793⟩,⟨⟨(R Z825 u72 72),(R Z7429 u88 88),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u44 Z2224 44),Z3818,(R Z6390 u118 118)⟩,⟨⟨(R (R (R Z1144 u85 85) u88 88) u118 118),Z7700,(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,Z2577,(R (R (R Z4741 u8 8) u36 36) u72 72),Z6733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17243 ok17243)
