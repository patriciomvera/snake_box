import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s17989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962877084827676) (lf 57349) (lf 57349)) (node (lf 68723570860061) (lf 999907975236206604) (lf 68723570860061) (lf 68723570860061)) (lf 1099008066820260036) (lf 3326235)) (node (node (lf 14429642899) (lf 1008908582655574060) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 122059079008326) (lf 565315) (lf 565315)) (lf 139104396091597) (lf 3359079)) (node (node (lf 1368103) (lf 1466487) (lf 1368103) (lf 1368103)) (lf 1958095) (lf 16712114405) (lf 131954482937896)) (node (node (lf 1466531) (lf 98312) (lf 1466531) (lf 1466531)) (lf 123709890928845) (lf 139104664395965) (lf 125359359549540))) (node (node (node (lf 1335443) (lf 1144037461124431900) (lf 1335443) (lf 1335443)) (node (lf 106115557138605) (lf 10335158298) (lf 106115557138605) (lf 106115557138605)) (lf 9076870067985174806694) (lf 3473717)) (node (node (lf 981886983818403986) (lf 1135030262943416364) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8412670170696942895236) (lf 130856782774366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538449985582) (lf 3473779)) (node (node (lf 12349415590) (lf 12013142028) (lf 12349415590) (lf 12349415590)) (lf 5704933445) (lf 2023655) (lf 878304193596047406)) (node (node (lf 1466535) (lf 107756703318024) (lf 1466535) (lf 1466535)) (lf 12913288357382577569822) (lf 140204578824415) (lf 136355549569144))) (node (node (node (lf 13355901063) (lf 9298194927933650157598) (lf 13355901063) (lf 13355901063)) (node (lf 4362592315) (lf 990876586591518746) (lf 4362592315) (lf 4362592315)) (lf 132506789388489) (lf 3522881)) (node (node (lf 14832607389) (lf 9297996781644673400884) (lf 14832607389) (lf 14832607389)) (node (lf 15570903238) (lf 1071978764487606320) (lf 15570903238) (lf 15570903238)) (lf 9372022478413690945710) (lf 3309953)) (node (node (lf 7315365933) (lf 1466448) (lf 7315365933) (lf 7315365933)) (lf 1108007568553951430) (lf 8523833403) (lf 109964250529850)) (node (node (lf 8120639529) (lf 84667764260876) (lf 8120639529) (lf 8120639529)) (lf 141302345490653) (lf 141304358969537) (lf 6862972505321892069400))) (node (node (node (lf 12147957907) (lf 123158725460008) (lf 12147957907) (lf 12147957907)) (node (lf 17114325179) (lf 17180917808) (lf 17114325179) (lf 17114325179)) (lf 15906726115) (lf 3211601)) (node (node (lf 15100797081) (lf 136354475868280) (lf 15100797081) (lf 15100797081)) (node (lf 1053962173398220994) (lf 8781650087062056714310) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2056419) (lf 123158389817372)) (node (node (lf 130854635823270) (lf 1112496872717058108) (lf 130854635823270) (lf 130854635823270)) (lf 14967070931) (lf 70926889361469) (lf 117661167542358)) (node (node (lf 94905178124558541550665754) (lf 108856349163532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 107598678076773038304280644) (lf 3252619) (lf 1008893188418813980)))) (node (node (node (node (lf 155655) (lf 1080966175619760156) (lf 155655) (lf 155655)) (node (lf 35738221912093) (lf 122052099571724) (lf 35738221912093) (lf 35738221912093)) (lf 108203214782563847118798886) (lf 3440927)) (node (node (lf 1253401) (lf 9150449846254446313516) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 140750776959046) (lf 1728707) (lf 1728707)) (lf 139104127590573) (lf 3539303)) (node (node (lf 11342766243) (lf 107764152565768) (lf 11342766243) (lf 11342766243)) (lf 22549241934) (lf 16980549845) (lf 878297596391964716)) (node (node (lf 1387172460663054386) (lf 10334978056) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 139103322218653) (lf 9445872513900345000124) (lf 136354475827320))) (node (node (node (lf 1089541) (lf 1135039057962696732) (lf 1089541) (lf 1089541)) (node (lf 139101174472877) (lf 10335420442) (lf 139101174472877) (lf 139101174472877)) (lf 66527500754985) (lf 3424567)) (node (node (lf 51129237069837) (lf 9298276000423524368428) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512300269574) (lf 882808885621522480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192058031) (lf 3408249)) (node (node (lf 15570763945) (lf 129754385448972) (lf 15570763945) (lf 15570763945)) (lf 14832804051) (lf 113643749955258445950943288) (lf 131954482987054)) (node (node (lf 2023615) (lf 107757508788232) (lf 2023615) (lf 2023615)) (lf 140202833862871) (lf 9445881521099733975230) (lf 1144050657881211000))) (node (node (node (lf 1188972293469052934) (lf 7084324435803647606824) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4228341807) (lf 1153006175592775706) (lf 4228341807) (lf 4228341807)) (lf 136905372803273) (lf 3227973)) (node (node (lf 1288081174635470870) (lf 9298023806540972556346) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 876635) (lf 8707746011679214305340) (lf 876635) (lf 876635)) (lf 141303419347177) (lf 109964250251288)) (node (node (lf 59926672416781) (lf 14899634270) (lf 59926672416781) (lf 59926672416781)) (lf 8120885333) (lf 16980598971) (lf 1144021520219095098)) (node (node (lf 12416622745) (lf 393228) (lf 12416622745) (lf 12416622745)) (lf 140752589668572) (lf 141304224751809) (lf 8412553050711841521688))) (node (node (node (lf 14295670941) (lf 1035951070872649768) (lf 14295670941) (lf 14295670941)) (node (lf 70922862583857) (lf 127555966140476) (lf 70922862583857) (lf 70922862583857)) (lf 1126030764565946594) (lf 3342673)) (node (node (lf 15100780697) (lf 1008923978502946900) (lf 15100780697) (lf 15100780697)) (node (lf 1695823) (lf 1153042459476590672) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 1144021518205829148)) (node (node (lf 35737416605737) (lf 1112516664463523908) (lf 35737416605737) (lf 35737416605737)) (lf 16846119067) (lf 114852675792889672658419772) (lf 16107765955)) (node (node (lf 1126003273486450842) (lf 130849266073612) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13134604257418583777348) (lf 3178761) (lf 6641602571436743295004)))) (node (node (node (node (lf 548899) (lf 9298023790048298139676) (lf 548899) (lf 548899)) (node (lf 68723570810925) (lf 999920069864292364) (lf 68723570810925) (lf 68723570810925)) (lf 131407277777095) (lf 3309867)) (node (node (lf 1515673) (lf 131954818514988) (lf 1515673) (lf 1515673)) (node (lf 1459221259480481796) (lf 15838576720) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9298240007368015970476) (lf 3309933)) (node (node (lf 11745419427) (lf 127555362160648) (lf 11745419427) (lf 11745419427)) (lf 6107603027) (lf 16443416757) (lf 109964250415148)) (node (node (lf 466983) (lf 13288128520) (lf 466983) (lf 466983)) (lf 9298167940976811344028) (lf 2089087) (lf 131956697751652))) (node (node (node (lf 1613957) (lf 1008900885134540830) (lf 1613957) (lf 1613957)) (node (lf 139100905971869) (lf 891797393312710682) (lf 139100905971869) (lf 139100905971869)) (lf 132506789404901) (lf 3359035)) (node (node (lf 1279072875734867980) (lf 1008908582789791790) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 127008023044231) (lf 108857020432432) (lf 127008023044231) (lf 127008023044231)) (lf 140203773485231) (lf 3187075)) (node (node (lf 1342130966160048162) (lf 135800021450778) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16443482325) (lf 1153058410315284664) (lf 878307492533633076)) (node (node (lf 1515577) (lf 999907975236206600) (lf 1515577) (lf 1515577)) (lf 140202699612375) (lf 70927023841401) (lf 6862963498122637312024))) (node (node (node (lf 147337511141389) (lf 8486276985408123666472) (lf 147337511141389) (lf 147337511141389)) (node (lf 8523341871) (lf 13153894448) (lf 8523341871) (lf 8523341871)) (lf 9150666052579048063144) (lf 3227975)) (node (node (lf 1564831) (lf 131956429242426) (lf 1564831) (lf 1564831)) (node (lf 1794253) (lf 9445624786226239815748) (lf 1794253) (lf 1794253)) (lf 140753663525096) (lf 1116999920173121560)) (node (node (lf 1933485) (lf 15839158380) (lf 1933485) (lf 1933485)) (lf 1794139) (lf 16846250171) (lf 123158390112320)) (node (node (lf 16711688377) (lf 655372) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 141303956250817) (lf 1026943870544150552))) (node (node (node (lf 954862087250788484) (lf 1144037461929738280) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11806492703664705601592) (lf 13153992772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1639370194860933164) (lf 3162463)) (node (node (lf 1581209) (lf 136355549806712) (lf 1581209) (lf 1581209)) (node (lf 6375989319) (lf 1062977062656868432) (lf 6375989319) (lf 6375989319)) (lf 8121131061) (lf 1116999920575774750)) (node (node (lf 1369129474381430824) (lf 1044943977214443590) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 68725718605853) (lf 139105067180221) (lf 123159530987604)) (node (node (lf 35738222026797) (lf 107757508788236) (lf 35738222026797) (lf 35738222026797)) (lf 134706081112293) (lf 3178765) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 1035951070067343388) (lf 1597573) (lf 1597573)) (node (lf 106115557187757) (lf 1071978764487606284) (lf 106115557187757) (lf 106115557187757)) (lf 9076870068535266394310) (lf 3309873)) (node (node (lf 10404369013426366930962) (lf 9150539918246993887276) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 117111747289221) (lf 127558113624156) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291503) (lf 3309935)) (node (node (lf 15503515783) (lf 12012879884) (lf 15503515783) (lf 15503515783)) (lf 14698602707) (lf 974951) (lf 131954482970668)) (node (node (lf 1515687) (lf 15570108424) (lf 1515687) (lf 1515687)) (lf 1826911) (lf 115457138711701987074490430) (lf 131956831969382))) (node (node (node (lf 4764803079) (lf 9150422816960100646942) (lf 4764803079) (lf 4764803079)) (node (lf 9298023808194401697948) (lf 1071941381091885082) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 132506789404873) (lf 3375425)) (node (node (lf 12684861595) (lf 9298194936729743179822) (lf 12684861595) (lf 12684861595)) (node (lf 128106595147973) (lf 130849266335792) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762366017710) (lf 3359103)) (node (node (lf 4094042157) (lf 16577495108) (lf 4094042157) (lf 4094042157)) (lf 6376054855) (lf 8523849851) (lf 131954483036212)) (node (node (lf 8120639541) (lf 10334978060) (lf 8120639541) (lf 8120639541)) (lf 9371954918371161194654) (lf 1729453183866994752) (lf 7895981166252251250712))) (node (node (node (lf 113261375897734) (lf 9371720700947792756776) (lf 113261375897734) (lf 113261375897734)) (node (lf 12953575583) (lf 14898937904) (lf 12953575583) (lf 12953575583)) (lf 7449960547) (lf 3162443)) (node (node (lf 14966841503) (lf 1135039060378615872) (lf 14966841503) (lf 14966841503)) (node (lf 1925327) (lf 8781650085962545086532) (lf 1925327) (lf 1925327)) (lf 2007267) (lf 878307490923020316)) (node (node (lf 4228259887) (lf 107764152565808) (lf 4228259887) (lf 4228259887)) (lf 14967087323) (lf 70926889607277) (lf 1116999922857476160)) (node (node (lf 1531963) (lf 15838576652) (lf 1531963) (lf 1531963)) (lf 8634112179769926238370) (lf 9482770506747171569856) (lf 8486529178191163850776))) (node (node (node (lf 2080579607) (lf 7084360466799689891884) (lf 2080579607) (lf 2080579607)) (node (lf 17248559293) (lf 129755526299716) (lf 17248559293) (lf 17248559293)) (lf 139104127639781) (lf 3375461)) (node (node (lf 1008911880251736216) (lf 1135043461646352504) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 16040714439) (lf 7852564565) (lf 878307491728326696)) (node (node (lf 483379) (lf 129754385449040) (lf 483379) (lf 483379)) (lf 1567320846287716380) (lf 141304224653501) (lf 123159665205334)) (node (node (lf 33539064504349) (lf 1062957271447273484) (lf 33539064504349) (lf 33539064504349)) (lf 9003074085041039229124) (lf 3293453) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 155653) (lf 9297969746852769595420) (lf 155653) (lf 155653)) (node (lf 35738221977645) (lf 1062958370958917644) (lf 35738221977645) (lf 35738221977645)) (lf 1099008067021611204) (lf 3375389)) (node (node (lf 14429708439) (lf 1080966176693501996) (lf 14429708439) (lf 14429708439)) (node (lf 581699) (lf 127556637229126) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3408231)) (node (node (lf 3154452519) (lf 12012584968) (lf 3154452519) (lf 3154452519)) (lf 22549241934) (lf 16712114389) (lf 1116999921246863400)) (node (node (lf 1466515) (lf 5368807432) (lf 1466515) (lf 1466515)) (lf 139103322218709) (lf 139104127525053) (lf 126458871177318))) (node (node (node (lf 1597587) (lf 8486529180390187106332) (lf 1597587) (lf 1597587)) (node (lf 106115557138589) (lf 103364428267546) (lf 106115557138589) (lf 106115557138589)) (lf 1908841) (lf 3522869)) (node (node (lf 981886983952621714) (lf 1144037462198173740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8412670172895966150788) (lf 140752387571806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503584176538181550126) (lf 3539315)) (node (node (lf 127555698237606) (lf 16576544780) (lf 127555698237606) (lf 127555698237606)) (lf 6241820741) (lf 2023639) (lf 878307492130979886)) (node (node (lf 1466519) (lf 108856349163528) (lf 1466519) (lf 1466519)) (lf 12913288357382309134366) (lf 140203773386943) (lf 138554572824700))) (node (node (node (lf 13356032135) (lf 1135039058096914462) (lf 13356032135) (lf 13356032135)) (node (lf 4362592303) (lf 999883785980477466) (lf 4362592303) (lf 4362592303)) (lf 132506789388457) (lf 3547567)) (node (node (lf 14832607389) (lf 9298023803242437673012) (lf 14832607389) (lf 14832607389)) (node (lf 15570903236) (lf 1071984262045827120) (lf 15570903236) (lf 15570903236)) (lf 132507192107241) (lf 878287699444989976)) (node (node (lf 7315234829) (lf 974928) (lf 7315234829) (lf 7315234829)) (lf 1108007568553951382) (lf 17114833147) (lf 123158390063162)) (node (node (lf 8120639513) (lf 999883785980035084) (lf 8120639513) (lf 8120639513)) (lf 15101321437) (lf 141304358904033) (lf 7896017195049270280216))) (node (node (node (lf 14295441555) (lf 131954818482216) (lf 14295441555) (lf 14295441555)) (node (lf 17114325167) (lf 107764756545596) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3244369)) (node (node (lf 1581215) (lf 136355549610104) (lf 1581215) (lf 1581215)) (node (lf 14832738501) (lf 1044956066809086032) (lf 14832738501) (lf 14832738501)) (lf 2056403) (lf 131954482839580)) (node (node (lf 26941189365801) (lf 891820490371940420) (lf 26941189365801) (lf 26941189365801)) (lf 16846151899) (lf 68727329366109) (lf 15034024131)) (node (node (lf 855787295844221082) (lf 5369102348) (lf 855787295844221082) (lf 855787295844221082)) (lf 13134604257418583777378) (lf 3318163) (lf 6346436651858344083484)))) (node (node (node (node (lf 286727) (lf 9150422815860589019164) (lf 286727) (lf 286727)) (node (lf 68723839311917) (lf 127550328799244) (lf 68723839311917) (lf 68723839311917)) (lf 108203214755541699262988326) (lf 3490079)) (node (node (lf 1677910025) (lf 9298023798844391161900) (lf 1677910025) (lf 1677910025)) (node (lf 1859779) (lf 14764703824) (lf 1859779) (lf 1859779)) (lf 9298240007368016167116) (lf 3309929)) (node (node (lf 11745435815) (lf 108863664209928) (lf 11745435815) (lf 11745435815)) (lf 22549241934) (lf 16980549813) (lf 878300894926897196)) (node (node (lf 12685090997) (lf 393224) (lf 12685090997) (lf 12685090997)) (lf 139103053717661) (lf 9445872513899808129212) (lf 138553499082876))) (node (node (node (lf 872488965) (lf 9298275991627431346204) (lf 872488965) (lf 872488965)) (node (lf 139101174472861) (lf 122056126218266) (lf 139101174472861) (lf 139101174472861)) (lf 66527500738601) (lf 3473719)) (node (node (lf 51131384569883) (lf 9372062976718496792620) (lf 51131384569883) (lf 51131384569883)) (node (lf 12027736546106338197510) (lf 107757508788272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203907735759) (lf 3424633)) (node (node (lf 3959808045) (lf 135805524606988) (lf 3959808045) (lf 3959808045)) (lf 14295916741) (lf 141303956185273) (lf 1116999921649516590)) (node (node (lf 1368215) (lf 990899676335603720) (lf 1368215) (lf 1368215)) (lf 123710025162911) (lf 9445881518900173848766) (lf 1144052856904466556))) (node (node (node (lf 1188972293469052932) (lf 900814494748737576) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4228341791) (lf 8781650062872800903194) (lf 4228341791) (lf 4228341791)) (lf 136905372803241) (lf 3342661)) (node (node (lf 1302683) (lf 123158725607482) (lf 1302683) (lf 1302683)) (node (lf 1486246157188972610) (lf 891820483728162884) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507124990184) (lf 123158389784600)) (node (node (lf 59927477723149) (lf 16577708126) (lf 59927477723149) (lf 59927477723149)) (lf 5839167513) (lf 17114816747) (lf 109964250579008)) (node (node (lf 16711622837) (lf 12616957964) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 141304224686305) (lf 123158725328920))) (node (node (node (lf 810733705035399300) (lf 131956429094952) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 70922862567473) (lf 129754989428796) (lf 70922862567473) (lf 70922862567473)) (lf 1941613) (lf 3195229)) (node (node (lf 1581213) (lf 1117015867118256212) (lf 1581213) (lf 1581213)) (node (lf 5436465223) (lf 1044957166320730192) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 878307491057238046)) (node (node (lf 11215908654132681343016) (lf 1071964475467087940) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9224371956933029675162) (lf 114852675792889672658288700) (lf 136352865214584)) (node (node (lf 1126004372998078618) (lf 140746078683148) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307766132963) (lf 3211529) (lf 6862963500321660567580)))) (node (node (node (node (lf 1106053) (lf 963880281889751068) (lf 1106053) (lf 1106053)) (node (lf 68723570810909) (lf 1062970465587003404) (lf 68723570810909) (lf 68723570810909)) (lf 128108608413863) (lf 3326251)) (node (node (lf 32437673631771) (lf 1117002670294368300) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 15972810832) (lf 117111747322053) (lf 117111747322053)) (lf 9298226494919463764140) (lf 3342701)) (node (node (lf 15503515811) (lf 140749501890568) (lf 15503515811) (lf 15503515811)) (lf 6107619411) (lf 9298276040562678857908) (lf 123158389948460)) (node (node (lf 93696104730989123072213014) (lf 655368) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9298167940976811278492) (lf 70927023726687) (lf 1117018065000661092))) (node (node (node (lf 1105927) (lf 6862999530218191224862) (lf 1105927) (lf 1105927)) (node (lf 139100905906333) (lf 84667764441114) (lf 139100905906333) (lf 139100905906333)) (lf 136904835916005) (lf 3440955)) (node (node (lf 1286299) (lf 1035951071275302958) (lf 1286299) (lf 1286299)) (node (lf 7896134315035445444742) (lf 1071965570347876400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203773452463) (lf 3219847)) (node (node (lf 1342130966965370924) (lf 1466416) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16443416773) (lf 1121531563521933496) (lf 109964250480692)) (node (node (lf 4362543157) (lf 999920069864292360) (lf 4362543157) (lf 4362543157)) (lf 122610245099679) (lf 70927023841345) (lf 7084324427007554584600))) (node (node (node (lf 1206988891270258692) (lf 1080958479843557416) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8523341855) (lf 13288128560) (lf 8523341855) (lf 8523341855)) (lf 1925227) (lf 3260743)) (node (node (lf 1826975) (lf 131954818678848) (lf 1826975) (lf 1826975)) (node (lf 1925325) (lf 1062957271447371844) (lf 1925325) (lf 1925325)) (lf 958563) (lf 1135014318682636312)) (node (node (lf 15839232173) (lf 15973376110) (lf 15839232173) (lf 15839232173)) (lf 6376104027) (lf 16846119099) (lf 1026927930309902400)) (node (node (lf 16711622825) (lf 14764703756) (lf 16711622825) (lf 16711622825)) (lf 15772475619) (lf 141303956119745) (lf 1035951069798907928))) (node (node (node (lf 954862087519223940) (lf 1117024660258488360) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953575613) (lf 120959433146436) (lf 12953575613) (lf 12953575613)) (lf 1639378441399517228) (lf 3277151)) (node (node (lf 1843353) (lf 138554573062268) (lf 1843353) (lf 1843353)) (node (lf 7449731143) (lf 1153051255569743952) (lf 7449731143) (lf 7449731143)) (lf 8389566565) (lf 1135014319085289502)) (node (node (lf 1369129474381414440) (lf 120958292295760) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 68725718556701) (lf 139105067049149) (lf 1035944475614822484)) (node (node (lf 35738222026781) (lf 990899676335603724) (lf 35738222026781) (lf 35738222026781)) (lf 130307766132933) (lf 3195149) (lf 1008900885000323100)))) (node (node (node (node (lf 1204359) (lf 131956428996636) (lf 1204359) (lf 1204359)) (node (lf 139101174472891) (lf 1062977062656868364) (lf 139101174472891) (lf 139101174472891)) (lf 9076870068535266394278) (lf 3375413)) (node (node (lf 837756402579759250) (lf 9150548925446248644652) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8412670172896167502018) (lf 129757136912476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503584176538450182222) (lf 3482023)) (node (node (lf 1384489) (lf 103366105989132) (lf 1384489) (lf 1384489)) (lf 14430134419) (lf 974935) (lf 1116999921515298860)) (node (node (lf 1515671) (lf 15838576648) (lf 1515671) (lf 1515671)) (lf 69825364418591) (lf 141304358985951) (lf 1117019164512288870))) (node (node (node (lf 1237127) (lf 1026943870946803742) (lf 1237127) (lf 1237127)) (node (lf 9298023808194401632412) (lf 7231970438291049119770) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 132506789404841) (lf 3408193)) (node (node (lf 14832345243) (lf 7084387492795500675124) (lf 14832345243) (lf 14832345243)) (node (lf 127556839325892) (lf 999920069864292400) (lf 127556839325892) (lf 127556839325892)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 3288702989) (lf 13289021510) (lf 3288702989) (lf 3288702989)) (lf 47834326425623) (lf 8389615707) (lf 1116999922052169780)) (node (node (lf 4362543145) (lf 84665616777228) (lf 4362543145) (lf 4362543145)) (lf 9371954918371161129118) (lf 141304359002361) (lf 1008900884731887640))) (node (node (node (lf 1237139) (lf 1008901985317273640) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 15570108464) (lf 17114341567) (lf 17114341567)) (lf 8255299691) (lf 3195211)) (node (node (lf 1302685) (lf 1144046259633373248) (lf 1302685) (lf 1302685)) (node (lf 1794243) (lf 990900775847329862) (lf 1794243) (lf 1794243)) (lf 2007251) (lf 109964250284060)) (node (node (lf 7449485359) (lf 135802839924784) (lf 7449485359) (lf 7449485359)) (lf 14832853203) (lf 70926889558125) (lf 1135014321366990912)) (node (node (lf 4094124059) (lf 15972810764) (lf 4094124059) (lf 4094124059)) (lf 1876069) (lf 9482770506746634698944) (lf 9150620972045170425880))) (node (node (node (lf 5838675991) (lf 1080962878158569516) (lf 5838675991) (lf 5838675991)) (node (lf 17248559289) (lf 130855037943876) (lf 17248559289) (lf 17248559289)) (lf 139104127639725) (lf 3391845)) (node (node (lf 1335331) (lf 1144050660901109880) (lf 1335331) (lf 1335331)) (lf 1695943) (lf 7852564533) (lf 109964250382376)) (node (node (lf 417827) (lf 135805524607056) (lf 417827) (lf 417827)) (lf 12839492372788973043740) (lf 141304224522429) (lf 1035945575126450262)) (node (node (lf 68723570860085) (lf 1071964470836232204) (lf 68723570860085) (lf 68723570860085)) (lf 1099008067021611234) (lf 3326221) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 286725) (lf 7084387479601361141788) (lf 286725) (lf 286725)) (node (lf 35738221977629) (lf 1071965570347876364) (lf 35738221977629) (lf 35738221977629)) (lf 1892455) (lf 3490077)) (node (node (lf 14429642887) (lf 9297996777246626889772) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 129755660517446) (lf 1614019) (lf 1614019)) (lf 132507057627309) (lf 3424615)) (node (node (lf 6912548903) (lf 1466376) (lf 6912548903) (lf 6912548903)) (lf 22549241934) (lf 16712114357) (lf 1135014319756378152)) (node (node (lf 1482805) (lf 120952453169160) (lf 1482805) (lf 1482805)) (lf 123709890928797) (lf 9445872513900345131228) (lf 16107962435))) (node (node (node (lf 1597603) (lf 9150620974244193681436) (lf 1597603) (lf 1597603)) (node (lf 139101174472885) (lf 107762474844186) (lf 139101174472885) (lf 139101174472885)) (lf 66527500755045) (lf 3359031)) (node (node (lf 1286173) (lf 1080989266438029356) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 129757942218856) (lf 1630279) (lf 1630279)) (lf 140203907735787) (lf 3252619)) (node (node (lf 15570641062) (lf 122053777408012) (lf 15570641062) (lf 15570641062)) (lf 7852433477) (lf 2039929) (lf 109964250431534)) (node (node (lf 1564839) (lf 120952453464072) (lf 1564839) (lf 1564839)) (lf 123710025195735) (lf 9445881521099734106334) (lf 139654084452478))) (node (node (node (lf 1188963496369373188) (lf 6641602578033813061672) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362592287) (lf 1044919782925271066) (lf 4362592287) (lf 4362592287)) (lf 136904835899593) (lf 3178821)) (node (node (lf 1302559) (lf 131956429193268) (lf 1302559) (lf 1302559)) (node (lf 745551) (lf 1071986461069115440) (lf 745551) (lf 745551)) (lf 141303419363565) (lf 878304192119652376)) (node (node (lf 33538393350157) (lf 2023504) (lf 33538393350157) (lf 33538393350157)) (lf 1108003719927611542) (lf 16980599019) (lf 1116999922454822970)) (node (node (lf 12953526453) (lf 1062934181702746124) (lf 12953526453) (lf 12953526453)) (lf 17248821471) (lf 141304358904001) (lf 8486313005409049673752))) (node (node (node (lf 14295670931) (lf 1008922876038512680) (lf 14295670931) (lf 14295670931)) (node (lf 17114325151) (lf 12617121852) (lf 17114325151) (lf 17114325151)) (lf 16040943843) (lf 3260753)) (node (node (lf 1843359) (lf 138554572865660) (lf 1843359) (lf 1843359)) (node (lf 15906480325) (lf 1062970465587003472) (lf 15906480325) (lf 15906480325)) (lf 2056371) (lf 1116999920441557020)) (node (node (lf 35737416622125) (lf 107764152664132) (lf 35737416622125) (lf 35737416622125)) (lf 14967070875) (lf 68726792364093) (lf 125357748936804)) (node (node (lf 1126004373065261234) (lf 122052099309580) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13134568226422340206660) (lf 3547567) (lf 1008898685977034780)))) (node (node (node (node (lf 548871) (lf 9297996768450533867548) (lf 548871) (lf 548871)) (node (lf 68723839311901) (lf 130849266335756) (lf 68723839311901) (lf 68723839311901)) (lf 131407277777123) (lf 3162411)) (node (node (lf 3825410057) (lf 9371810775139363586092) (lf 3825410057) (lf 3825410057)) (node (lf 1613893) (lf 14898937936) (lf 1613893) (lf 1613893)) (lf 9298240007368016167084) (lf 3195245)) (node (node (lf 11342766215) (lf 12013142024) (lf 11342766215) (lf 11342766215)) (lf 2752593) (lf 16443547861) (lf 878304193461829676)) (node (node (lf 16443220149) (lf 12616957960) (lf 16443220149) (lf 16443220149)) (lf 9298167940976811344076) (lf 9335178535360133824700) (lf 139653010710654))) (node (node (node (lf 4630585349) (lf 6346436652957855711262) (lf 4630585349) (lf 4630585349)) (node (lf 103915996946589) (lf 127553684439066) (lf 103915996946589) (lf 103915996946589)) (lf 1621353597059760168) (lf 3506487)) (node (node (lf 51131384569869) (lf 9372080991117006307372) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 999906875724562480) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203907735727) (lf 3449251)) (node (node (lf 7181131821) (lf 846761400327438362) (lf 7181131821) (lf 7181131821)) (lf 134705007206597) (lf 1153058410315284712) (lf 1135014320159031342)) (node (node (lf 2023591) (lf 999906875724562440) (lf 2023591) (lf 2023591)) (lf 140202833862863) (lf 9408965512754617893054) (lf 6346436649659320827928))) (node (node (node (lf 147336437276676) (lf 1008900885805629480) (lf 147336437276676) (lf 147336437276676)) (node (lf 8523341883) (lf 8707908122574102265882) (lf 8523341883) (lf 8523341883)) (lf 132506789159081) (lf 3162439)) (node (node (lf 14966579355) (lf 1026943872825851962) (lf 14966579355) (lf 14966579355)) (node (lf 1695949) (lf 8191246189211708604484) (lf 1695949) (lf 1695949)) (lf 140753663541484) (lf 1035935126880305176)) (node (node (lf 1540269) (lf 15570722920) (lf 1540269) (lf 1540269)) (lf 8120885273) (lf 17114816731) (lf 954870336271843392)) (node (node (lf 12953526441) (lf 13153894412) (lf 12953526441) (lf 12953526441)) (lf 15504023779) (lf 141304224686273) (lf 1008922874964770840))) (node (node (node (lf 954848893111255172) (lf 1117015864165466152) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11806208975238779568176) (lf 140750105870396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68726792478765) (lf 3277149)) (node (node (lf 1843357) (lf 1117015867252473942) (lf 1843357) (lf 1843357)) (node (lf 6376005711) (lf 1071978764487606352) (lf 6376005711) (lf 6376005711)) (lf 8389599349) (lf 109964250300446)) (node (node (lf 1369121227842879528) (lf 1112519962998456388) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1810525) (lf 141304224768189) (lf 138551888470140)) (node (node (lf 1548349) (lf 882808885621522444) (lf 1548349) (lf 1548349)) (lf 128108474425541) (lf 3227913) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 9298113862040845713436) (lf 1204357) (lf 1204357)) (node (lf 68723570745373) (lf 1071977664975962124) (lf 68723570745373) (lf 68723570745373)) (lf 131407143526599) (lf 3178801)) (node (node (lf 50031738724379) (lf 7896161321232462676012) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 17180917840) (lf 125907840344261) (lf 125907840344261)) (lf 9298240007367613317292) (lf 3211631)) (node (node (lf 11745419399) (lf 1466380) (lf 11745419399) (lf 11745419399)) (lf 14430150867) (lf 991351) (lf 1026927928967725100)) (node (node (lf 1515699) (lf 14764703752) (lf 1515699) (lf 1515699)) (lf 9298154428528259072156) (lf 115457138711704186634747966) (lf 1135032463510175844))) (node (node (node (lf 1543577607) (lf 1008905283181117470) (lf 1543577607) (lf 1543577607)) (node (lf 7084401006900703232156) (lf 999883785980215322) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108608659625) (lf 3506491)) (node (node (lf 12684861595) (lf 8486529190285791756334) (lf 12684861595) (lf 12684861595)) (node (lf 8486430125394151096454) (lf 120952453726256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773255855) (lf 3391869)) (node (node (lf 1342130966965354530) (lf 12617932860) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1098999269653364932) (lf 1153058410315186360) (lf 123158390014004)) (node (node (lf 3825639465) (lf 1071977664975962120) (lf 3825639465) (lf 3825639465)) (lf 140202699579551) (lf 70927023808577) (lf 900814493674995736))) (node (node (node (lf 1433735) (lf 9150359772062875484200) (lf 1433735) (lf 1433735)) (node (lf 12953575611) (lf 655408) (lf 12953575611) (lf 12953575611)) (lf 7449976939) (lf 3293511)) (node (node (lf 14966841503) (lf 131956429291584) (lf 14966841503) (lf 14966841503)) (node (lf 1695939) (lf 1071964470836330564) (lf 1695939) (lf 1695939)) (lf 111830139851395718072385586) (lf 878297595318222876)) (node (node (lf 15839232173) (lf 17181335680) (lf 15839232173) (lf 15839232173)) (lf 6241869851) (lf 9372081034554964132026) (lf 1035935129564659776)) (node (node (lf 16711622809) (lf 14898937868) (lf 16711622809) (lf 16711622809)) (lf 15504007331) (lf 141303419248833) (lf 131956428963864))) (node (node (node (lf 954862087519273092) (lf 1008901985585709100) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 17248559295) (lf 122058944790596) (lf 17248559295) (lf 17248559295)) (lf 1639378441399468076) (lf 3318163)) (node (node (lf 15101075609) (lf 139654084690046) (lf 15101075609) (lf 15101075609)) (node (lf 7449862223) (lf 1153052355081388112) (lf 7449862223) (lf 7449862223)) (lf 8389566549) (lf 878296496611885096)) (node (node (lf 1466419) (lf 135804450734160) (lf 1466419) (lf 1466419)) (lf 1567320846287716436) (lf 141304224719037) (lf 131955624009812)) (node (node (lf 68723839311931) (lf 999906875724562444) (lf 68723839311931) (lf 68723839311931)) (lf 134705812644037) (lf 3244301) (lf 1080958479038251036)))) (node (node (node (node (lf 1335431) (lf 1117015863360159772) (lf 1335431) (lf 1335431)) (node (lf 103916399665309) (lf 1071986461069115404) (lf 103916399665309) (lf 103916399665309)) (lf 9076843046387410583718) (lf 3391797)) (node (node (lf 981871590655615122) (lf 131956429127724) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7822338331541218279556) (lf 127558247841886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13503584176538450182190) (lf 3359091)) (node (node (lf 26940786663433) (lf 107764152565772) (lf 26940786663433) (lf 26940786663433)) (lf 8043744303020015894674) (lf 2040055) (lf 1135014320024813612)) (node (node (lf 2023609) (lf 15972810760) (lf 2023609) (lf 2023609)) (lf 12913288357382577635406) (lf 141304358887647) (lf 1135033563021803622))) (node (node (node (lf 1368199) (lf 1035951070201561118) (lf 1368199) (lf 1368199)) (node (lf 9298010295745849426076) (lf 8117414153830718210074) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904835915977) (lf 3440961)) (node (node (lf 1548445) (lf 1008908583192444980) (lf 1548445) (lf 1548445)) (node (lf 13490503876) (lf 1044957166320730160) (lf 13490503876) (lf 13490503876)) (lf 9372026984762365821102) (lf 3408255)) (node (node (lf 7315267629) (lf 16577511494) (lf 7315267629) (lf 7315267629)) (lf 122609976631495) (lf 8389615675) (lf 1135014320561684532)) (node (node (lf 4362543129) (lf 882790193923571724) (lf 4362543129) (lf 4362543129)) (lf 9371954918370892693662) (lf 141304359002353) (lf 9150359763266782461976))) (node (node (node (lf 1269907) (lf 1008908582387138600) (lf 1269907) (lf 1269907)) (node (lf 12819325103) (lf 15838576688) (lf 12819325103) (lf 12819325103)) (lf 909419) (lf 3342667)) (node (node (lf 15100797085) (lf 123159665246294) (lf 15100797085) (lf 15100797085)) (node (lf 1925315) (lf 999907975236288582) (lf 1925315) (lf 1925315)) (lf 2007219) (lf 954870333855924252)) (node (node (lf 16040452263) (lf 12013142064) (lf 16040452263) (lf 16040452263)) (lf 16846135515) (lf 70926889492573) (lf 1144021520621748288)) (node (node (lf 4228341787) (lf 17180917772) (lf 4228341787) (lf 4228341787)) (lf 59930162520133) (lf 9482770504547611443392) (lf 9298194924635115274264))) (node (node (node (lf 5838725143) (lf 9297969755648862617644) (lf 5838725143) (lf 5838725143)) (node (lf 1153027620231151800) (lf 140750642741316) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091621) (lf 3457381)) (node (node (lf 319523) (lf 1144052859924365436) (lf 319523) (lf 319523)) (lf 16040845519) (lf 7852433461) (lf 123158389915688)) (node (node (lf 1482931) (lf 140749501890640) (lf 1482931) (lf 1482931)) (lf 123709890978005) (lf 139104664527069) (lf 131955758227542)) (node (node (lf 33539064438813) (lf 1153029265336860684) (lf 33539064438813) (lf 33539064438813)) (lf 1062977070778040516) (lf 3162395) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 548869) (lf 7822257242551085383708) (lf 548869) (lf 548869)) (node (lf 68723839311925) (lf 120952453726220) (lf 68723839311925) (lf 68723839311925)) (lf 61029942616135) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 1008911881190506540) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1630403) (lf 130855172161606) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 3457383)) (node (node (lf 6912598055) (lf 2023432) (lf 6912598055) (lf 6912598055)) (lf 22549241934) (lf 16980549861) (lf 1144021519011135528)) (node (node (lf 11363716799950966136882) (lf 130849265778696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 139103322218701) (lf 9445872513900345131196) (lf 16107962563))) (node (node (node (lf 873787397950718084) (lf 9298194926834138529820) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106115557073053) (lf 108861986488346) (lf 106115557073053) (lf 106115557073053)) (lf 57731273498665) (lf 3408183)) (node (node (lf 33537051025421) (lf 1080990365949673516) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504854511682) (lf 130857453863016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 140203907735783) (lf 3375481)) (node (node (lf 127555698237606) (lf 127555362160652) (lf 127555698237606) (lf 127555698237606)) (lf 121510330785989) (lf 8658034793) (lf 123158389964846)) (node (node (lf 1564823) (lf 129749620228104) (lf 1564823) (lf 1564823)) (lf 140202833862875) (lf 9445881521099734106302) (lf 1135043458626453624))) (node (node (node (lf 1188972292462395396) (lf 6862963506918730334248) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8523358271) (lf 1062934181703188506) (lf 8523358271) (lf 8523358271)) (lf 136904835899561) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 9150620987438333214772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 876623) (lf 8560172059089269456956) (lf 876623) (lf 876623)) (lf 141303419363561) (lf 878307490654584856)) (node (node (lf 59927477755949) (lf 14765416540) (lf 59927477755949) (lf 59927477755949)) (lf 1108007568553853078) (lf 16980599003) (lf 1135014320964337722)) (node (node (lf 12416622761) (lf 1071941381091704844) (lf 12416622761) (lf 12416622761)) (lf 17248821469) (lf 141304224751841) (lf 7896044216647034552344))) (node (node (node (lf 14295670937) (lf 1008923975550156840) (lf 14295670937) (lf 14295670937)) (node (lf 1581121) (lf 122058407919676) (lf 1581121) (lf 1581121)) (lf 16846282987) (lf 3293521)) (node (node (lf 1286297) (lf 139654084493438) (lf 1286297) (lf 1286297)) (node (lf 15906611405) (lf 1071977664975962192) (lf 15906611405) (lf 15906611405)) (lf 1859795) (lf 1135014318951071772)) (node (node (lf 35737416622121) (lf 1044942877702815812) (lf 35737416622121) (lf 35737416622121)) (lf 14698569883) (lf 114852675792889672658419804) (lf 126457260564582)) (node (node (lf 9224227824150620029082) (lf 129749620228108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13134604255219359170628) (lf 3383707) (lf 1080956280014962716)))) (node (node (node (node (lf 286739) (lf 1080969474154692636) (lf 286739) (lf 286739)) (node (lf 33538661785629) (lf 140746078945292) (lf 33538661785629) (lf 33538661785629)) (lf 128108608643271) (lf 3195179)) (node (node (lf 1253527) (lf 963880282963492908) (lf 1253527) (lf 1253527)) (node (lf 1459212463387459588) (lf 15570108496) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8855504637150434525356) (lf 3260781)) (node (node (lf 15503532199) (lf 120958292295688) (lf 15503532199) (lf 15503532199)) (lf 5839167571) (lf 16443547829) (lf 878307491996762156)) (node (node (lf 1098981675520925874) (lf 13153894408) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8265136760400524181660) (lf 9445872510601273245884) (lf 1035953271707844708))) (node (node (node (lf 4630618117) (lf 1008898686111252510) (lf 4630618117) (lf 4630618117)) (node (lf 139100905971885) (lf 140747824168986) (lf 139100905971885) (lf 139100905971885)) (lf 1621361843598311464) (lf 3522871)) (node (node (lf 1279072875734867994) (lf 8486313017503677579310) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 127008023060679) (lf 1044942872669356080) (lf 127008023060679) (lf 127008023060679)) (lf 131407411994799) (lf 3539321)) (node (node (lf 1342104577880981538) (lf 98416626106394) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14832804037) (lf 9445854497302812360888) (lf 1144021519413788718)) (node (node (lf 9076653869361316282518) (lf 1153029265336860680) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140202833862815) (lf 2105473) (lf 1008898685708599320))) (node (node (node (lf 147337511018500) (lf 8412490009113151242280) (lf 147337511018500) (lf 147337511018500)) (node (lf 4228243487) (lf 12616958000) (lf 4228243487) (lf 4228243487)) (lf 136904835670185) (lf 3211591)) (node (node (lf 1302679) (lf 1035951072080609338) (lf 1302679) (lf 1302679)) (node (lf 1679555) (lf 8560181070686570725444) (lf 1679555) (lf 1679555)) (lf 140753663541480) (lf 131954482806808)) (node (node (lf 15839232173) (lf 16577790056) (lf 15839232173) (lf 15839232173)) (lf 8120868889) (lf 17114816699) (lf 963877535526600768)) (node (node (lf 12953526425) (lf 13288128524) (lf 12953526425) (lf 12953526425)) (lf 15772459235) (lf 141303956250849) (lf 1008923974476415000))) (node (node (node (lf 954862087519273106) (lf 1135030262674980904) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 96718788228421268288241712) (lf 108864805060676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792429613) (lf 3342685)) (node (node (lf 15101075613) (lf 1117019166458445926) (lf 15101075613) (lf 15101075613)) (node (lf 7449747535) (lf 1153043558988234832) (lf 7449747535) (lf 7449747535)) (lf 8121131109) (lf 123158389833758)) (node (node (lf 1369129474381430828) (lf 135802974240838) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 68725718605909) (lf 139105067180253) (lf 139651400097918)) (node (node (lf 35738222026805) (lf 891820483057057804) (lf 35738222026805) (lf 35738222026805)) (lf 130307497681093) (lf 3326217) (lf 900814493943431196)))) (node (node (node (node (lf 1335429) (lf 1026943870812586012) (lf 1335429) (lf 1335429)) (node (lf 106115557187765) (lf 1062971565098647564) (lf 106115557187765) (lf 106115557187765)) (lf 131407143297191) (lf 3211569)) (node (node (lf 10404368998033204142098) (lf 1008922876306948140) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125908377215173) (lf 122060555403356) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 3285391)) (node (node (lf 15503581351) (lf 2023436) (lf 15503581351) (lf 15503581351)) (lf 14698586323) (lf 1040503) (lf 1035935128222482476)) (node (node (lf 1564857) (lf 14898937864) (lf 1564857) (lf 1564857)) (lf 9298167940976408625308) (lf 115457138711704186634616894) (lf 1144039662764933220))) (node (node (node (lf 2617319431) (lf 8412553054010376405022) (lf 2617319431) (lf 2617319431)) (node (lf 9298023808194401697964) (lf 1062934181702926362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136905372803303) (lf 3350935)) (node (node (lf 14832345243) (lf 9150620984139798331438) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 129749620490288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762366017742) (lf 3416479)) (node (node (lf 1417261) (lf 13154803780) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 2056315) (lf 1035935128759353396)) (node (node (lf 3825639449) (lf 1071978764487606280) (lf 3825639449) (lf 3825639449)) (lf 8265145767599913156766) (lf 70926889590849) (lf 7822194189957278826520))) (node (node (node (lf 1433759) (lf 9297933724652820332584) (lf 1433759) (lf 1433759)) (node (lf 12953575599) (lf 14764703792) (lf 12953575599) (lf 12953575599)) (lf 893035) (lf 3342663)) (node (node (lf 14966579355) (lf 1117024661869101120) (lf 14966579355) (lf 14966579355)) (node (lf 1794255) (lf 1153029265336959044) (lf 1794255) (lf 1794255)) (lf 2056437) (lf 878300893853155356)) (node (node (lf 1433647) (lf 17181892736) (lf 1433647) (lf 1433647)) (lf 6376087579) (lf 2072701) (lf 131954483134528)) (node (node (lf 9150449853405299277976) (lf 15570108428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15772442787) (lf 9482770506747171700960) (lf 1117015863091724312))) (node (node (node (lf 1237015) (lf 6862999537914772619308) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 127556503011396) (lf 12953559225) (lf 12953559225)) (lf 139104396091627) (lf 3514795)) (node (node (lf 1843393) (lf 9150621013826612281444) (lf 1843393) (lf 1843393)) (node (lf 14966972615) (lf 8781650099156684619868) (lf 14966972615) (lf 14966972615)) (lf 8389566517) (lf 878300894658461736)) (node (node (lf 434227) (lf 127555362160720) (lf 434227) (lf 434227)) (lf 1567303803656110108) (lf 141304224653533) (lf 1117009268907638868)) (node (node (lf 33539064504365) (lf 1044942872669356044) (lf 33539064504365) (lf 33539064504365)) (lf 134706081079493) (lf 3260685) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597575) (lf 1135030261869674524) (lf 1597575) (lf 1597575)) (node (lf 139100906021037) (lf 1153051255569743884) (lf 139100906021037) (lf 139100906021037)) (lf 9076870068535266164902) (lf 3424565)) (node (node (lf 981886983952629915) (lf 1117015864433901612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412634141899923931268) (lf 129757271130206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503516619794991923246) (lf 3391859)) (node (node (lf 57727649128457) (lf 108863664209932) (lf 57727649128457) (lf 57727649128457)) (lf 1744981) (lf 2089207) (lf 1144021519279570988)) (node (node (lf 1564851) (lf 17180917768) (lf 1564851) (lf 1564851)) (lf 12913148743045081579550) (lf 141304358756543) (lf 1144040762276560998))) (node (node (node (lf 1630343) (lf 131956429013022) (lf 1630343) (lf 1630343)) (node (lf 9298023808193998979228) (lf 891797393983979546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136905372803301) (lf 3506497)) (node (node (lf 1810589) (lf 1080966177230372916) (lf 1810589) (lf 1810589)) (node (lf 127556839325892) (lf 1062971565098647600) (lf 127556839325892) (lf 127556839325892)) (lf 9372026984762097385646) (lf 3539327)) (node (node (lf 4094009357) (lf 655411) (lf 4094009357) (lf 4094009357)) (lf 122609976533143) (lf 8523833435) (lf 878307492936286266)) (node (node (lf 8120705081) (lf 891797393312530444) (lf 8120705081) (lf 8120705081)) (lf 9371950412022486253726) (lf 141304359002337) (lf 9297933715856727310360))) (node (node (node (lf 1728659) (lf 1008911880922071080) (lf 1728659) (lf 1728659)) (node (lf 12819325087) (lf 15972810800) (lf 12819325087) (lf 12819325087)) (lf 16040960235) (lf 3178833)) (node (node (lf 1302681) (lf 16107962568) (lf 1302681) (lf 1302681)) (node (lf 1925339) (lf 1071965570347958342) (lf 1925339) (lf 1925339)) (lf 2056439) (lf 963877533110681628)) (node (node (lf 16040583343) (lf 882808893070671932) (lf 16040583343) (lf 16040583343)) (lf 14832853147) (lf 70926889492541) (lf 116561655914580)) (node (node (lf 8254873627) (lf 103358119936012) (lf 8254873627) (lf 8254873627)) (lf 59930430971973) (lf 9482761497348356702400) (lf 1135039057694261272))) (node (node (node (lf 14429659287) (lf 7084387488397454164012) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 13288210502) (lf 1597507) (lf 1597507)) (lf 132507057823917) (lf 3539301)) (node (node (lf 124256760676515) (lf 12013461516) (lf 124256760676515) (lf 124256760676515)) (lf 1827023) (lf 16980582645) (lf 1035935127954047016)) (node (node (lf 1532083) (lf 140754065293392) (lf 1532083) (lf 1532083)) (lf 139103322218715) (lf 139104664527037) (lf 1117010368419266646)) (node (node (lf 68723570860077) (lf 108857020432396) (lf 68723570860077) (lf 68723570860077)) (lf 1099005867797004484) (lf 3195163) (lf 8486313007608072929308))))))
set_option maxRecDepth 524288 in
private def p17989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181e35d86068ce319d436046518d4a1942316c6b10c59196e358867089ab1a8c26a46598d421352165c65b059518b632c82ca832718b40c9462b8c56064a314c6290325174628e8b6e8a6b174429a410f8a42043a5b0c52116c12e0618d8b80967b147c59e441f8a42107a5a6c43316992d2e2908b4a96b717145ad43b58a3e0ed2596c51d16592ca628e8b28966714745994b2b8a422caa15bc287056d169628f85a483d705fc0f541e982fe07a22d6c51f0b59169e28f85a6863b0a2418e45338a3a14ca297c51d0a5d14b628e852c853b0a1414e45ab8a3e16aa20ec52108392bf62908afc8843148421044198a42106220dc52108350ace14382b287b30a2c1ec429b850a0a6a151c28505450a8614282a0853f0a1414f40ff830203fa57dc52315f50d0629183408687148c1a143478a460d1a34bc31f071d19ce34b867297e30be41704aed86ba2bb25f7c2cd05ae0e3a34cc6750d312fb61f683f509d52fae14282c1053d2fa62c984a0970f0bfc1ac83c3170d2f9e0a1804e97cb115425045f38d6617cc0a1805097c70d2c0224be1805e2eea5c2c285170917be31b85ee97772ddc0264b1180722e4a313c19309aa2c443134317862e0daa576c35b09d5003e00780988bc300bc2f0464397760bc41798aec8c5f064c321862e8bff1acc2ff45eb8bd62f7e35985f297bb0a241704bd380562f4a0f3c17f03cd2f6e0658ba297b315342d44bd78aca11ca592c02b023e013c5928172801300ac00447098dea1c3c0b3870897ab001409846858d5a1a125e9c11f162d1a7e34f84d4979f2f3c04c4bd183b62922305c6770c152f3e0078134979b001409a43df805e0f7c2f04ba18cd6198206bc0d717411a3634686b30cc12f160178bc4979700ac5e2cb9d009d012e1718bc48093012c000804897930c8c3eb4bc5850a2f141c64bc7850a00c41514bc5865a0c9c5e04bc3821605820f2c17f03c92dfe1ac8b7e97832efc1704b6d8a462db25dfc46708ca13aa5dec0d317212eee5dc8adf05ea2b725dcc2ef05da2b825dbc13d08e52ed61ac8ba516a60eea5c8c3c517212ece2d183ba97630f0c59bc2e3166d2ebe2a481e4975b0a2c27545fb8c6e17ea306c60d0d621852335c6b30cd52eae0558378868b148c1a24ba9963e0de25d3c35907752e961ac859d07820eea5d1c05d0b1d2e8602e8365013919b633686970cca0c325cfc051173b17ec31b866906192e6e015804e97330c340b98b978c32199a5cac661061917f6291851f077d002602685f10be61ac435985fd0bd6025c0048046972700ac0234b918b3a0eea5c7cb8b009d052e2b2814b015a11cc583805084eb09d413d81ae971b060c0c0802697172c1c2394b278056047c5934b8988220ae415a46198cea18625c3c0d3076d2e1601882e3065e0a725c1c0cf01a206ba348c10515f10ef633a869087730ef416b83b8894b12ac25282e0970302041a14b498a3e09845a445a98a3e16a20f1c17f03c52dfe1e183928cbb19741654b7d8c8e19825bdc02f16f3013c5bbc30516eb17ec31b86688c63072c03541e384be078a298c51d0a61180e31886bb0c0602ba227c51d089d17b635285ec8a6b14740e884490a692dce28e853496e31acc3464b138a3a2c4a5b7c1d51625074e22581d283c305e404981e096d305e40f046b98d761ae20e9c51d03a614ba323c6b30c8d1f5e140802f16d20132227c44f0fad2db618a834496d70a040278b69851e2d9e2fd86370c952d9633886b10cbd187e356861e96c71aec3184b618876043e087841c96bf0fac2754b478a3a2d1a311c1790496024c28a81c300f2188a5aec26309752d462838b5096b70734598c25b04f9188e0638193166218222f2c5e50c45061e0bb818696b3147c2a185a496af05fc2a781ea8d571ab43554b55888213425a9c5430b0d2d4623e85868d5318743544b4f89c21612320c5e50c811a1e34d8686969b14742808b4b033214ba34ec51d0a0a072c29745e78bce1a7426a4b4b879a107230ec6b70c392d262a785a88c4b179c31281928d031aec340441f822e12a420f4b4789fe14ba5a2c54309d52c0e0bf8b02968705fc28f854f09d5063e0be818e9607153c5814b4194ba050c4e44b3f8286115c2394b3d8a86169a2c7c35f0139162e2c784d70b152cee0bf854903d12ce627083fa91f705fc0f148f98a1216323e7c51d0f9d100e290811307aa106a1fec3fd09b2100a46bc8d711f216cc47d4b37817e0cbc1c7468b80ba02721fcc50d07f1178e2f1868a8c931a943244b35834a09f2599c1d10a692cc63568628856b0a1c15a4b2f8a3a1f5e0e985348253135c2718334824b04940cc81288f9b1f343eb4b2d83aa14d23e7c1d50a651f363e783490f992cae08b83cd08352ca6280852c876b020c1da82650686138c2d44b27809e05b4592c5f30d66185a591c6b10c19178602785f50bc219241484b218bee2c7e34b866c8c23178c3084b1d88be0b8258dc36109d5183e359860e96330d941704b178072011a58ac45d02b604c2589c4ff0a612c4635b869e8c9b1ac43264b0f88ae11c2586c1930c361aec3124b0b8c1a1ac42f84b0584ca150c5824b098d6217f2583c6910cea17e2582c51f075e16fc2d44b0384c207aa0f3c2610a9e079a580c30100b12bfe28f84b315fb045c2104afb80fe0d0a57cc3cb0811) (ReplayFast.packedGroup 6 0x7f445d4205840a21dc3f481ef0fd921de10281f303f221e2109c17d0426221443e82010fd11fae208803f06860ada102c7eb10ee081443f4885842607ec0fc87f8842705fc0be888510ee084c3f548eb82fe05f467148dd91d6338446e48eb91d6050c0a089de91d723ac4f34ced99da222c43e81ef110933b6676887f03f621e2676c1f5040e21da675c0bf065e00c40394ce9805a0112673c02f009d3396060857b0721338e06082790af608e2670c14911d532c62628cb098e30fac5764c4f805e313a5b5c081004d23b620a82b691d729740a28a6a91bb23ac4ec47cb91ba1f2c1a688e086170bb418548eb8292051c4e548e989e231c23e6c02f16d51a2e290851f096d17ce3e685f311da0d2c47545f3869e0d344744397951e2e541cb8a770d1617ca66fc45505de18b25d4c56500a22ea42fb468b872e29dc4eb82e315320b4405280a90d1533761868a8e8be70b9455285f313ad0e8e06283370745325e64b8308872f0e5c5474cd9829211ca668c0bd04f203e204bc0a906aa025a664cb2106ed0e5e5ca8cc919b20e5c54c82ed153a035c6688a2c99b32e540528bdf19b1336e1aa8378999333241cb8a9899930b44182866117be336c4eb8cc90d171a2c5164cdb814a336666389d699330bb464c835305da0b2a1cbca8f05ce2a941718a7713ae050c5e2439187220b441cb4cd78c2204ca5c5cb8b00a5163e05b858e99ab062c035468b81961a2a669c457026933465ef8cc913ad333e01c82a8999b0c8c665c30516fa0a3a664c0a9198f00bc02644958b5616940cb84d70a61123624682d3092933162548cc3822e106a2cac365013d151e0138b8d022206ba2a2c5450a8e0b82128c2510b29330621286a2997f056c0994cbd850a0b8c17045e1850217822dfc5430b7e161265dc54116d115ae27a83730ad532e610381868b7b16f413184ad167932de2d9824704e132d626b84db07520d0c0d385a89967129c2d54b65848a09c2181c30316ca0e72658c45f092132be2a185a8995b0d6417e82e099570c1c163847099530bbc18344078072101c653cc910d6516b613285ac826303f40838130994b0b7c2474bf386662fca651c35518f53286054835506ed2f363078bdf08ae050c1658051009e02545e64c9f816603343454c9d8a3a114261fc495091e151461f4c0b87e6302a64dc577078e0e4c16f848a993319841824c978c5a197a334c5ef0cd132562ce83b8962f2c5c1554c938aee0e32648c6510cc5323e238868d0d652c465888bbe991b0ef43338306991700ac644c6b316ea013a643c355059530260698c08962f109c58b4c77850e31da642c2f705692fd60168bf49907117c25e4c818a1e063a618c2f3186131fe1b1836118d931f608880fe98f7115c1654c798b3a12da63bc2f9178131d622b813d026131ce22b813098a30284628809c98e306e429441ab83560582637c36906ce31b61f783f709d50f5608983d501fd31ae041834698d30d5c17a862c98cf310c02941e586d209740f24c6582ba057c0d74c6386523102630c31b0689317e0b3884c98bb0bfc170431d80be0cf418e4c5b807600f40d7440785e6101a62ccc4105c12c2e22b8143026a2c2c0284c4d850e313262bc043035d315622a84708afb0b9c2be83310729314e22f8b1898a3097c34d4c4f9886013235dc2f90d75313622f8bf09833141460c4c4b80d614440364c49878e0e4a623c1c7031d31160278c4396ce0a42620c463187f11842754c3d8aae0dd261dc339055130e609d845d173617ec32e4c3795da13ac23182e0986b0fcc5da406f805601ba619c28505ca0b82618c45d059530660e585309623017c18e407598322c42037c323051e192c2fd8c1a802b01d400a806e985f2e6c2f58b92985b2f7c615c13b009d30a60ad8b26984f032c02c4c2585ca0fbc1fb829715da0e5423c82e098470d9c2754bdd8d0619d41f1456f8afa15bc5768bdd09d530860658bf8983f097434d4c1d98322f4a60dc13b173530662f58b9a982f15dc2454c1596162c52609c5f100a50ab61a582ac9823036c02c4b5f87e22d7a32cc3e30cfa1962343c6870c55303e0ab816c981b0c541a14c0b88be130c2474c0985fe0eea603c5fb00991916154828f0c9a1912602c2e507ee124c28482a2980714242c44bfb898e1ac42ce8bfa88eb157423a4c0184ce03e258cc2fd16312ffe2ae847297fb07240c74bfb85be12da5fcc0b30d152fde17d803f02ae01625fac323051d2fce19584ea96df02cc5b74bdb8c8213525dec511031d101e20382aa977300ac0264bb585c600c419782a2976700bc1474baf85722e125d2c14917352e460478091035d2e2617d803f00b12dbe02e806c95f3153c13081e48d830f0c1ac82fd07751aee20882b48d6f00fc33b46b585fa2ed2359c2eb060d0f7e14083de8d630bf45c846ad86022ef2352c2fd17651a4628c86908d47146457c440b8a32102a204c51908110a3e140828e85230a0414845298a2a14a22cbc5170b2d166628b85988b2b145c2ca42a785060a9a156c28305590aae14182aa831305dc0c442a985060aa2350c0b317b51a6e0bf8bae8c87190c1758bb88cef0be45c4463785fa2e92314c6ad0c51184e31b86128c0318dc30042cb8d660b2a302c6770c0919f634d867c8d3f1adc34f467b8d6e1ad233ac6b70cf5)) (q (ReplayFast.packedGroup 6 0x280c50b80d301b22e242dc8d61142516e601683c3061a2df4333831f0ce202fc6b885b8816f02dc4c0802d199a274a05bc9d91302249467489bf007e0c1c3308647050200b432f8b710c1e199c30c869919c20a4427c83dd016e055c4e38be50a2e2b224e3c3070cbe0a043508d6b138d02de17d83070cc2191c670831f0cbe0a0467c80b717de11546ab49bf930227644928ce9060e197c1408a1f140a115469a86a1137d287e50f898099d30c1c600830107320c1c330865f051a0a0450f8ce91aca05ec2c784571aaf34d44dc4ce985021a846be4a1f9aba0c1a492c9d9130200b418386610c8e0a441ee8ce109f2199c34c86190c1e2dc432f82811aba300450f8ce9124a0bec06983c306b22e241dd81570b222f944ed4ce99402281417f80d307860d6422a8d5700b13006330864719c20c7c33185ed0036004c0198ce9011202fc0364a1f930227641838d5d051a24a4495c9d50602034c1e1835917120eec2568151027a2272494c301057a280406983c306b22c041dd84ad11bd16e605f80d305fe0f0c1ac83bb0b2224a4495863702ba287c5c88c010b712eae2b28baa97df19843238ce1063e02dc1408d7b138d02de06580b717de01626bec9bf1af70d5c63d4925924a2b2450c458f8196163a6bcc663061508fe0a8823e8247042c0914d7784ae09f26bac25702c1345668a86329ae70d5c5144d718aae0e425eec61917b935be19c87609adb096c2d54d6b88ae34d26b4c337199d359e1a98c7a9acb0acc15b84110585358e20b82b69ac30c8c5be4d5f8d663576330864719c2198c2f6865f0c9a0bac6ae4ac9827a04d45644d5d999e0d2c1b24d5b861a2fd6330864717e90ed625d84c1098e0ed25dbc457176d355e6ab83ba9ab311542394d578b22055c2504d558b4215525eec15b027205ba204c3cb17ba10225edcca913d12b2622a813d02b632fc316847302de2b24250853d03ea0c445ed8cb69aa71a7c341869099bf0d5466f4d51866a01c20d5c1a703551aa610386a89a9f0c1c5cbcb9702d9097612e81609a8711746a14d4d818a2fda06cc0d902be2e2269dc2fb1a75352e0a38bd69a9305ec0134b0f827a2c3a6a3c15b094111d61de84749a8b057c06c8b009a87056c24f4b219642014a6a0c35501520de269fc51f0a46034c1df4d3d85a20b7c2484d3b8a42148c01f82b6813f032c04f4d3985ce123423b849296cf014c5b3828e95ef0bbc1768af6986f0b9c61b4d3785e6333a58bc2eb00722c5a628c05d18a134d61ab862c94870d541a98a4298470da46114b7d851e2df41864d3385a20b7c2494d318cc20c2a684c2c3056932762908c9c97d30b9c2c180c116fd21de17a8be88413082443b4c9b85ce326a5fdc2fd17f51aa60dc86a899e70f146844597848e165a677c42719dd33962788cf291db0be44764cbb878e3392126c24d19751a4621386909a5f0bfc06c826300b1171e2e385d0970301fc5b6417b8a462e0209ac17902f6117409a4d2d9a5a0c1a686c2e71a1934b65be82909a5704ec3e64d2986a60e7a5aecb5d096d2ece1ac8ba387860e3a34bcbb30d2e331a05dc0bb174518e61ae8c6c86cb00e467442ab85d60aaa066c0cd06ca02d404e427183aa14c201ac0350c7209c2693c30518f619821bfc37f05c12f0609d8b26975b0a245d64047805a3332006c007001a011a1bec5030a590c9e142832706fa2f022f5c02b17a617ac66442d989760b6413284671a4b0ebc2d44beb80622faa64fc365193d34761728bc6987700e425a4c1f807217c4474c64d096912fe18a834089730f6c5da421f843e307a16cc4bf05b212e2354cd1d0d5223a204dc05d013512d61788c3a896312c425a82e09a4713ec0c34d2189de10ac0e085289677086c59d4d1f89ee061a597c44b165d347627881869a37142c0c74d198b9207445894d1789fe14b268ac61f030d344e29e8b689647098c2d545978b6614e42cb4b0984ba07aa007cb23161204cc09782c9001d34461e180f8989f15ec1c9450587b6313a0e5c505039614ca687c1cb0a0a063a686c5830921342e143828910fd2cc60e885c1166134262cf80d50775341e33086b2959305b40dd816e93f32b240a289f8985b051405680508b031acc616866089d7013c5ef8661195100de2c084ea806b00d401b4d05807e009a681c2dd098132fe22e8cbe8cd300e433486b29a0304ec0284cfb81fe009a24dc03f0cce33ec34c82c9093533fe12d82ff0b5533f600e8403056919a633480468d7700fc35d40b98172035a67dc2fb0cce197c34c865b07420e74062833700b20adc0ab8405094533e6072805899ef09e42674cf585de0bb456c4ca585a23292679c1b9031133c60bc824b0c5d107e1578439083d33be082840a8b33094c2cc440b8796102a671c301007e105415a4b17805a198432f86630c8e19342f68b170521116e22a845b0cb13386016828e826304c4351447785ce0b7c23b8394855700e41554cc98292013a34bc0a50d2d324e0418342980f0de4603866e990b33240294b93823e2e4a62bc57909190f061ac83c1192501060208c5697e32dd4359489f82762f1201bc0370c49225e44f834f112d277e1438bf08c4f0f2c3134885807e0bec159487f80fe0d1243ec2e305451fb61d782650b551fa61a28c850685070e28a81c300f218a2104c209041e) (ReplayFast.packedGroup 6 0x2fc24d8bb4875b2efc1d648fd86d20d9c5f648db876e0ee41b18a68917710ac35441c7838e346a108c21103fe22ea460c1f10416080c46048d794b6235c47e88da984b00fc5094c01931a2dbe08f839694b7164452d499985ce266259bc28318612a3e27e8c88863b0d8418e497985fe34fa041c083151d02060408c608703116c4bc432787020c9a24dc285184904b617a849a8133152c170404d809a01441aa8003059604b404c40bb86be00c419780bb166e03845b74be388aa0bd424f4bc182762de21f5c3eb17c52ec633b8013192d2d7625b8b5d17b12ca60188c96954b115466c4a9d96520df45e34a9982ae2f02547c3ab18192a0e60c806a86470c8c6954a778b220e72534c4ad04c6169a52dc8d714b623f62da88fc94b716c446c48fd8b6e23f2274c1a309d20d0a1cbc397151d275e257811707a50e5e4eb8a69072e2a74185866117be30ac52d4377872e2a741bb8c45150526662bb8c48929f0c7c61e4397872e296a25cc4b9161d0e5e1cb89d6929b0bf426084bb0b3a13421cbc999072e2a940a4894f17350e5e547839717be19844a64397872e29a64eb802b133128b61ac8bb0872f275c53b8a99009a02941cb8a2d16fe160c5344a7793ae29dc0264aa7805e0a041aa862d0be22f3a516c0a7145929de0548a2d993e28b24a7cbdf0cc233724a6c37706091fae2bc8cb086ef2a3c1bb8aa51332275c52d85d3805630021bbca8f13ae0b141cb894f129a0bac17682ef15062a74553828708be31343f58b1906c60d8454c8a2d0152174c5e4837714ee0c7c6368bc6992302a45dc45d3815219bc2fd8bb913310f0617383c08a63074428085d30a611aa62db86a8991306dc0c448058a320f2c6a9420994a205145314205840a082440287fb03e21ff2402c20303ee20121d6c28505c632b21d3c3ad074e0b825ffc2e70aee32c25e7c0a90099014e053814500a5184e28185308c0318043098bce979b329c155496397be2f9c0038bcc89bb00fc17d82b488b7116c674893683071374274817d03060cd40394951995219845bc860f1293001458a493b9916258a3f5c45f1959116e4a8890508b60f6c0168291122a192c2fd894888b7116c26e81a1032a04844a68905005a24546488b7919120ba4177893b12a6117c26184110fd614c422849499922013a22dc933122a2414648811f164e2ffc617815708b625220c0c18103060a1c6824cfb88be0b9c6564ceb82fa060c6754c9785ca325a674c031122a0a140c08183004e00fc4828c91191624ea64bc3f305720a7a306cb1502b618340b64c91827624ca3f5c4e903461faa63cc2e507e6122a3f5c41118f21faa334c11f0cd132360a18c7180562de2622c305192230ea609c031004d194e17282b90ca52fd609f8b7a97df0b9c6264811902207ec4024be387e230da583cb0718a902de01f82fb050e02dc67e8d48974700c401f82fb050e0ae405b82b502f6104c2078cfa8b3f177c2ed852b0b3e06ba1e9c3d3083518fe305863e96cf2ddc0284b1787e231c2339c2e5050a030c2c18b85065e2ed461282d7072918e61ad86388ca3194461d465387e60a6a234c2f3067230ec2c983fb8ca619cc1ce43cf879e11a426b83fa8ca319446bc4a1d828627322c3c4e30b0d01fe03f8346942f0bbc1768a188a0b0c641a1428f805e2f7c323804d05220a3c05285048ae70f6c69640378ae600da194c32900be01b24a1c22d00e1151e148828f0a0b0f6c18f8d38822b151c08a81ae87270b9c2468d3d0a0a0e4a49fc359017e2e8a470c2df0729141605285048d2f0174059806a8d1b160c17384928c6f155c11d44d5932a02a44c440178042005c03643df8b0634e21eec68d19510ed658985310a060e521c7c0ad014e2902192c36b05c10c8658b86b28567281434c866719510106020833f056d077e0c581ae83bb0f6c62241338a3a147c2ee400f83b6029c0078c1281fb2f7c3238696816f00fc1594045805e0e341c9831f014a2d9a005c04500162972022c0b702862fbc022408b8d422882022ca5500172fd45488bf5016e0524017828d0502011401f82fb13262e6c3e683df0bc224fc4a18a8f0bf217c42fa831f064a0c8c19083dd077a18442f68a8b0d4202fc514808b1aca104407e813302ae002a099cb0119f2033c1a18319071e0b4c1da40fd943a2a2a045ca93142e11545468cd90aae3232022c149005e0a3415e899317361f3453f85f10bea0c7c19180390c9a17b454584b5008a2f8c05f8a8d01120d3c54980150c6e0f0c60c88e08017115c6398133001603f40ef81dd008a1354046808b0c5d287650e8c8d87862df25f1cd3700722f8a5fdc0d317f531a609d8b7a973b2e746154c01973a33225ffc2ed16f52fd605b813b17df2f1405b4be585d62dea5c5c279016a03e234dc25504361a6a5bec0bf07212b262ae8b8a942f2a4c50b8a28943f141c2004a1d8aae2cfa502c2ef1409116e0198a1288b3116422d443b8876132a50bc45518d102de05b89d094270bfc0698058940b115424f4a03866e031469449c797ea0c2a4dfc45d192d24ae1858c91096924a66468bfe924b148c28f83b88ce30b2c34a40b7816e272231bc0d30c6d16e66b08a14816f260401680b71ac2274a05bc0b705de276c4c080b705da0bbc17585b912560a34502892918020c322dcc02d143a))) (q (q (ReplayFast.packedGroup 6 0x12ae0d984f6838f08bc0e3424f8c06344a063c5c501c6093c2a680c704ee29a42e2825b0a3e00d424284ab19fd129604988fc890b316c02c424f84b6171448f80c7044e093c2ca8151090a12922cac25b0b8a247c0638227049e35b42d3854b0b2918761cc80c88c17096c2e2891f018e089c1278a690a96182a127c0f1049d040e04981028c1717142568d6d0b2b13342428c5c820701e447e40c784b6171448f827d018e15342a584e301d603c4071819b01ee16546b6810305fe0edc1708287068916562a5854d09561f64170824f804600640354103890a1332063c25b0b8a247c5ad80eb01e2038c57c827d036203dc59885a914d2169c1cc8595094e1f6406388cf020611fc5a88b7f10d223bc127860b040207ec3ff460b94da29ac2ae8a3d107a024c40c424f904e210445c89270fb9031e12d85c5123e2d6c07880e315f229a42d387d90b5209f40d880f71662031c127847f16aa232a127c49710ba093c4198839106e1a44341861d19c9093e45e81050a32125c0bb860b00f223344588691049e1a1a305c1050a32125c3e487c10d8a1a4412784a50d120ec4317807d0f8d031e12d85c5123e2d6c07580f101c629a42d387d9092e16a41cc827d0362066c07b8b310a3e00d43e287af029e11fc3058bad094a0ec4063460b8b52169c3ec848308fe125c3e283990a26125c0638d030fa5031e08287c3049605e428c87d100f2064c30580c70126205a3e9cc4d16d91f0e08285190d221a24678807900fa1f4c3e147d9890a054a3e9c6910d06187427d81888f5f21b43f287af10b6041c31147c5905e1f1441d847f02a51f1634886830c3a20d427d818703f21f82081c5a7094e16a42ca839914d2233c41e88690f8a040c47b87d9116a249c4114103849605e43e988b7104a1f6c08181f90126329c03c892d16191f4e3e988190c46040c45947c5915e231c3ff87c5124f040c311491f838a088413e44d388820aea1f4c45f098612da1f2c3e509a60fa2446cb4113f22762444c889111922b61478d069157034c07c48a991e223cc2db88d491170f1c627448793321324243463996ee3322243cb1719350cb634a887685af18e469942b583560d0a14dc2e306b60d745f6829b065a0b5c16f8aed081e0f6400e82b488f311e424382e0911322a444585b1111122a62da85b311512236456888d0b6e22aa48ec94300d90fae1ad82d707d518b663f8c3c812b0254316491b805a34b248cc5090669244e2b8857f175924460d28197024d077601785831a1a122c09b81dc87670ecc64946a3820e126435148fd84962da4063860b0c6915f60188bf905a223f414f41e5819602cc61081e50135048629e81e0821707340858120882f0b7c2be8c628087010c20b82b4921f32a420482aa921b115c0a08bd6808f0bbc0234327865a0c9a485c13b129230aa236c35501520a0c182866117be19ac165805108da3502405c2e50062202c18e83f692130cac036490380920d34217438782ee091458684f686ff0e1c1bf490183a214ba27bc4f7197123fe2818270810b02145b548458aae301a35dc45b12c91a7e1c283348ceb0e0c19a465d88ba0bcc32e41a18056241201ac1a1070200d409e89328b9b00fc17d8d088a770bfc1e180d3174d10e64428439056d131e213839689732c1c5cd43e7890616c43ad43dd99de084e1e5817f8d0619d41f34035928224cc01a845b08d613341ee80bf006a116c23584cd12660f74475803508b611ac266817f02fa055449a82050b9a084a1eec4b907ba029405e8b9f12350f7625c895308b624d4263855707ba3562263c17f02fa09e411c44b992a6251c22d845507ba352a01ac03512650aa61768b78806b00d40d0c46b02eb116c4a04035855213442d784c7032a0684093817502fe05f425c8151108e2114482891512022c9c5928159185e06cc0f78034898f002c488892712ee259c5cd8bdf0cc21acc4b88031030112e65b789048553130c26382a8862713a415b42a98702125c00582a90d760ae4484891d17962592154c93b05522574490897d121a00ac5cd8457171e17e42ae83bd097225ca154c42302ea242c48c891f11fe240c14182eb00722f3435984570cc2197c6478b710c1e31ec326813107962edc29d82a90d0613cc189869e92172f2c485891305d6115c6758929121d24ee484891d127625921fbc3f71891340e1d88bd899fb274c09d8a5693d727ac2ae89e6968304f45a0482190421f924fcc13b168123860178d6090570b3c16e849290170b9415141e18496078236dc6db004d1fde16a8d0283ff202c41581ff0fed219652780ad015626ea410c86506e621ba1ddc2cd05a20eea40fc02b001f04fc007481d903a207c2d88820902b010c17c8d62900f0b4c47047f18fe2201c0ff881493db147428f85d6828f16c4438410d93f2051c0a489ec821304340844ce988ce0b8266ec55d1a8133661ae835b196331b45da4c43805a310c5cd41098212009a653c1f91a45322606183de963b0c0458e4391878e15dc1c84c6b94ae2dbc4ca4c6194c6076c5124b3989ae2ce262cc3d101fd0eae1d58c6a87af139c270836a864b009407f84e709c20f5c192469389ce136419a42b182f6009c1588085068d1806300869298930a1463f8c58988b31fc6524c3d88be0bf46194c31897a12dc08b841c94b7) (ReplayFast.packedGroup 6 0x1b4a0e3c573012a059c0518267038e07c42ca84d30f8d087e38b878a83e32cb434e837d039b00640118070838f15cc04a8169014600640118165086a1a741be8b2d00e1028e0878573050a028c4b48967155e244c1358ac6814702542b982850146071c0be850b039a087c5d685430a9210ac0b48aa903e21d142da87488857059438d84830f4105962da81650e3d087e4ad826b12c107360be826702360a1416a822f122614840d481ad0a3e256c1f4816902c21c220e3c1c7050a24dc3cf41c78ae60a140e38a63014615cc16e82cf05160a1416a826b12b615bc1428289123200641448023050e01c4039887f01d21e243b883490ef1071e4ac826b12bd02560e68095014713fc28e82dd059e0a2c142801905120b540118b13183217440ca856f1aa1025604a81cd01461074087846b05ba0b3c145828505120a1c25e844d0b7a2bfc131848f08a232bc10f81c708561e1c1d4877d0692080c3ba442b8f261e6c3a2873b079606cc0f784fb085511362b9841d012a12f430a86750e0611343b546bb8336346a33ac5b50e0e11343b7461585ba0b3c24781650f4112f604a81cd0ae611f43e181cd083a11ac14282890a3e150c35d8b5e812b025420e86f90eae11343a542038a1219d20e6c095083a15cc0e68202886b1ea42d987a68407025420e85730fb61c0422486fa8147025420e8573003e0b5405186f904061b3438086fd09861fb402c420381461c042b9809501461be421a851d050a00d424189130dea343c53182030ded10d637c801f05aa1f6c38185b50dfa1c1c1f3cb0500b1060e3ac875d07ce1d5a0b2c5b70b6a1eac24187a48147025420e85730146059439184350306165221ac573086a1cbc28f8913006a1ca221ac5b50e52112c39541658146025420e857305ba0a1416a84350c2a059428e844b122612f44ac815b12d505961458285050e05943ab875d006a130c5b089130eaa12644b6461588d60a1428f84478d76244a0b2c285088e16d43d080350906244c0b2871a888f0a143d280350906244c38f816582ca256a21ac095083a15cc00f82d5086a060c02c825f04fe1e9c2da878b0fda1eaa13fc5730e2e16dc2d987ed0f51097e2b9875b0eb216c43ae87ed0ea107360c187c7089a1f4a0c1c2dd059e112c223848a82d7097c02c40a38ae6107404a80a28247007c3b940a385b60a14011814d04121e5c0c1870f0e3616d4389871f15f22c1438680a318c1025620e857305ba0b6c16782890e6e0734091809504fa06a40cf825b04aa15545af848b089a112c3ff4095883a1cdc0918183026e099c16d828504fe008c1438227043202845288a6f144a042c21a8a7b02b61174179816b0e421b5404a8614886b0b7416782d5098612ec21a848a83070b741678491088620aa091c737039a048c13e822b03051e7e49c89128307160c14280190fa2060c489479785ba0b3c2258447091d1e3e077806a8ee70b5402c473781ee1bf238bc5b70f11172636885b70d8d134e25684ce88570f8433f85e5030d107608783968833007c16a825981c60162091c01f05aa095c12c8058821f108c40687dd0b92134c241812305160a14143879b0e36106408784a90e061cac0b18a5082471f74269880d08460a2c14387170856048c20e86ff894e106220ec1250dfd048e01a85730ee616d439b841d0dfe048c3fb84ce82470734091441d85160a1c290841d12261dee0cc8b348ee70a2c143879f021e1c1a39bc28b050e1d5408786f88e2f11f401a857305160a1c3c78521083210742538913033206943cb827d0b6a1d4a269c28708460a2c40687dd0b921c5c2698419094e15cc14282bb0ffd134e14282870f3610ac3c784d30ecd1c5e2e487dd101a108c2b987170fb203dc3c1471785160a1c20c828b050e043c25387030e0a16c438345c988460a2c14385c9083a06645b946cd8e0a16cc38345c988461a7428e87dd006a203414287370d9a120c27f89130e2e172440b87548d9b108c40685730f3a1b343cf85b316661d52366c80d08460a241438783165a0df4366877306961dec413c3a90681208e07a806a8fbb108c406828b050e1e6420e81990fba208a412c4270e01208e3d085270ae5206628f8543175920362118125101a108c14282871032109c15d87649033108c142828705761bea40bc20314c52036406842307fe0a141438819057e205a40cc5730a4e1c0a40bc4290ed52046075823c841308244e6480d884604923ffc76b0eda16c43b745958b2a1c8a3edc7db0e090ffe14582850a020ffa3f0c765084a1daa3eec2dd059e2d1c297850109151f663ec879c8fb71be42db87028fb31e6c2db87548fa71d2c3b585b70ed91f4614289388f930a1453147c78f461e842db87568f871e942da87a08d071e942d987a28bc311143b4437996420de22b9c9dd050e2a2453087c3005e002c2358a9512ae25544cf82eb0bc204dc34189130ae620aa3e2c13b17c917861908ce70bc21f3403a85f117be13e408e864d0cc2243a2c0c02b0b011f0e1428a7c8f830a1c14282ba8f5f1d8468586c88e5b1b6439f82010eb51b1617f836319d10fde17283f68d2320440f7820710191a261af8bee8b0f136c2c34687827630a22e4c5c912011a0e536814514c118be038891d1a1d15ae2d885390ad5165639685b70e5513de0a18bd517cd)) (q (ReplayFast.packedGroup 6 0x1c7a0c2c037014a028c2b98019004601cc284818507061d440e287870a3e150c01a8bac830b00dc0528019004601cc284828505120cd2066c0cd169105960f98268818700dc052801900461e24061838300e600dc3c48383012a029400c802300da0724285818f050a0592061c2850512246404a858b006e0a140618165845e073a061c0a50032008c039403782ca061401b819d0186343a0cec037035205940c280950ae6071c2db819d0ae60e241188206838f00dc0d48165030a02542b981ef038e0e24103c50b16a607120f7c285045a073e087871a838f15cc04a828514f21e9c2af8a62806f05940c280950ae60a1401b820714f2071c11087a6838f00dc0e383db040e06140b285730352087c1c2851301460a2c14485b70b6a1cf43d58b430e8e07bc3e481cf046d081e01b818502ca0e241c587710f120d3c1a486cb1a161de20e2c78d0b6a1e2201bc1c5030a05941c481a9050a24dc27f851d05160a141448037175a152439a8a6303de1d0a0e2c1c50eda088c3d141c5835205940c281c5012a0a1453c81c708de088c0a88710838b0a1439c82070389071e0b28185012a071c14582850712287c3c041c7835215cc0e387950b6e1e443c9876504470a1414384490575071e2b98285012a0ff405181c68353028c0c2816503521d6c1c487508443157c0e2c0c314c506a604a828514f215cc2af8165030a030c3e44165830a059405181c50eb602542c5823303521c3a0b2c1c502c907c61448287104d07162b98095050a07c20b2c18502ca088404a858b046615cc142801f05aa043c38d85b50e261c7c0e28718844306740c241d58a1e10020e7c09502a10676076878a82cb05940ce81cf03aa2dcc3b684490f45073e1428289039e08662818334839f0064011862e833b059438e8095035105960c28095050a162c27f85850a9208cc0e7819d02ca043c38a4165846208cc1428165021e1c2a0b2c23303da0a140d984fb02ca06a43868a73030e115c30d847316c61a3c1268b1f19b5073e14582850801067627f80950b0a150c0c2858b046606a438f4185839e1b940c28c190dad061637080190046061403581cf0dca067404a8573050a171c37381f194f2157453941cf833a028c36c80950ae616dc2da86e70dc21ba42df85090dba0d3c36180f30dc1067605186d90ae6007c16a8163033a1b942da86e10dd21b8c0e2c5bd07cd067637080a30db2058c2e386c307061b7416d82cf05120a1c1da819b068a0d2c36f41638ae60b6c167801900461b9c1ca85b70dca23fc54140a381ee028a0a7c34b0ef9028e3c380a302c602540a7819d03530a14087419d81ee1c4a0a7c095029e15cc07b8229018e06b20cac3af1691060e14582870dfd05961428a78814703dc04a80a2821f287453c40a389a21e1a04ac10f072e0654051818302ca15cc1458289012a086441583f11686071204ac19d032a028c0c1809502ca15cc0d481c581ee06b63c4878d0b621e2a0d4c41905b6182c408419d832a07b40518095098600d40b282dd05b60a241108217044620ac0ce841902c206b40788b5f0a6e15546b6839901a603dc081c6ef0dc21d0c08186ca833b0b7416d82890352096c12a855516bd065604a84c302ca1dec6ba841881470254261803503e2028c142893914e229ec4898a6319522f743334183812a05940b1c44901ee1d8a04ac2dd059e025424583f102ca060c3c38195031e03d40b1419585ba0b3c2488227044206263c380190046208a0c1c165039e07140b1c7870032008c3c74095850a060c04a819d032a244c1048718812b05940f88095050a1c640b18729126e24e44898d768307059468c816504521dec04a811b0912043c235828b05aa0a1c22881830842320c12b8d77123e06c439c879109f60f9433f85e50311060e04a811b091232740b2822905ba0b3c145801905aa008c12d8543123e09f40ca81cf0ade300c038416581461d5c04a80a302ca1d640e085150ae612f40c1841d021e11ac241847f09861d6c3a9825f09da1bac3a88123067629a459187550a9e0ea408283cb0e7e1d3c1f081790881059620e80a302ca11243a541658a3a11342358285088e028c20e857305ba0b3c0b2848a897b11340f880a3012a043c2b982850e1e058c3918757006a12f44b4891310561d6c1ff87590b62134c3ae44bd8eae00d414289391226071c415444d83e2028c142814d0e1e04e45314441849619f403e862a86770a2c14384a915f909a60498a3a83e30a1452841658e96059422287c6838f059413440a3850a028c5284165888210fc3e940a3838e02540b480a30ae607c43418165086a112419d442b8f1616cc3c6433b8eda16cc3b741f1838e028c133857305ba0b3c0f8848b04d317843e341f18146071c04a84c303e215cc135826704d21e2c072842a84d3071c04a80a3098607c421f84370ae609a40b381bb021e11ac1448287089a1c9c3c1878114d2146408284f3079614dc2a783e10e8619e40bc86810c4a179c677807706760d143bc444d8146071c04a84c303e215cc13582670fda10ae60c82db050a008c076809d14c62c0c11c41f18ae609ac0b3826705160a1c2ca8aff14d22c8c3ec85370a9e0e6408281f10e2e16dc13f83a90e8a1bc43bf80ed00fa129437241f18f4e1d1c3c580ed01ca03cc37386f30c46) (ReplayFast.packedGroup 6 0x109429440f5850a0a2410140ef827e293a074c02f18cd0386145828503a9033624c82508083068c02040c78182222a061c2830cb902be1058210814700bc14840a185ca302a049c3190765010e17c8042806f155c01b40838266167a020c19b008101f61758be0806f00dc0418751010600dc049807d01461d740f8874f01e61d341a586c68107024c04180ef00fa008c00c80f500d9020e051808304b61e32041c09303a209f400c80230142020c113891f0185020e05e80a30126020c41580af183208f2057c023111a1c7c06680e08143028438c82dd059e124444640a18126074413e8227123e0622049c0e9014600dc063875d0ea2024c5a483a90e9e0d3407986c6812700dc063875101ca00dc06380e90ea203b401b86eb0e7e14f436c872d03c2024c31986350c3e181405783730e9a028436380670e6206e468f40a1849605e405180370eba15cc3e380a10385031e2b980e905b6008c08080a501ee06b43c3825b018e038c07887130dde0274365821501c21d0c0bc853d0496048408186330732070c6b68cb3095a1e0c0838726820303dc07586e081d300dc3ac80f70f11038612d8b56816334540f040a3814615cc2c88285050e0af43ff40a3814602c43c3807d0eea3064074873d09fa2ccc298842301c21db2074c0b10f0e01f43ba84f501462ccc29884230ed20386227843d0ae61e8c28b85390e721e44380879902ee06d41e580e11a161df418785e70c3619e40c3855f07c5038618f81cc8163028c29a80b101bb1d8c03e875e8163028c28b8289050e1d8c599843708961d9c37d810518321ccc0bb81b501621d841a28d0b075601dc36486ed151e094c58640b18ec60d2c07a86c8814700dc3ab82230e9500de2b980370b2216cc0be868304461db201bc573006e099c3e9807b850a0a1c15e4037806e01ec3b684450f8101ee01b807b0f4501f600c802311fe184c03e863080f700dc03d84490ed901ee01b87ab00f61e743b6844f0f2a131c382407b886e060a035c44906f900de2b9803700d6028c03d842b0f0e29a426b81d301b901ee051803700d602c407080e904460cec3b781f114d2135c29b854f04e2074c37d875f0eca1b243b087410ece06ec08284f500f6146c18781790482189a074c0e10ae60a2c14386830eea1e440f88aff09ea1da43be8799089e146c18788250796306439c81770956186c31085e70cfa15641f140e18ae6140413880830d061dd436781f1029d028e01b806b0ae6048c07080b101d2028c34182230edd028e16e82d5050e07c40ca87ed014614dc0948101169a020c25d412985aa1f04111843d05b1040624b87690df61d7c3b287610e82129c27a830f02f220143b340e9889e1dbc05184d703a61da2070c57308561e1c59780dd81c20374041878081c31e1c224876281bb1bf40c184c70f0502c614282890a0601f40b18334810710fc1ff407d850a0a241c2821880e70a2c143876716c21bea035c5730b6e099c37287c7043e05f403586f1010601cc3a2854f1692098453483a90b4e16543bf84a700fa1f64083817d0b6e2be410e873b03660e1a039c57304ce01cc2e4857301d2087a039c17904ce15cc2db821f02fa020c03586f1048a1f1c0de807900e618a4050c0a1094e12b43ec81070b290286080857305160a1c21087d9020e04142ca87db04c62f0a041c5730f8e0a2c14385190a361f643bf84a708420ea40d285aa80e715cc2db806b0de201e4122817d04ce1f1c3048123095a1874591406b8ae6037410f40378ae616dc13380190046029410680830f8e087c0be80a100e601ac625806d030a1d1412080b10de209941d78cb3006d02c614282890126093c1b6833480e702942b98083043e05f4050820d0b6e0a1c07086f100e609140338b810e7605943bf81b31a3e1d1403e861b1692181c30e4073841a029400c802300e61ddc0c283730e8a0904049824e8107029400c8023010623fc60c80728107029400c8023150500de3ec81290a3215cc10f817d04ce1f1c18f820d0b6e00dc145828906da0cc45a1874502f209040b280670da206f412780930de209fc04184ad0efe165403d810703261814058812b0f99059610680a50032008c39d806b0366347c30d8b630242038437841298a3215cc0be821f04ce1f1c2db828505120cd40948511196a29a439d877f0b2a05dc0d98d1f0486041c30d862500fa1bc4051c2651a4902561a58760806f028c04a8037014a006401180c380e623fc03540a39832025601b80a5014615cc06181650eb21d6c2d8875d0ea2028458180370146030c0b2875b0ae602541428a790abe15642ae87510352039437541a98e7e024c30181e082cb00dc05285730186087c0be80a1160606a40618037014a028c11c8164835300dc05285730186087c0be80a1014602540c28165033b054411d4165806e02942b980c3043e05f405080a30f8e007c16a81650fda12b467c4165850a06742db874502ca1bc20cec2850e8e0594379418585160a240f3818d1685028616d80230142065404e417d886a16dc2da87aa8187030c0c28095006e028c2b9828502fa162c117819d021e16d4387417d8a16008c0528285003205f43a8838300da2ff4117810f0e1d05f60be850b1032008c05280190b6a07141c1806d0392063c0cec17d0a162064142822f021e)))) (q (q (q (ReplayFast.packedGroup 6 0x64622f84c5096d061e17384c5036905f61b48c20820f0bfc1ac8131017e105c49f40a188c606e2014c45d1a8d000600080290d66197c326866105d626046678337014227544ec82eb05062e1c4e98c9f194626e2025c18306ba0d6c08340298002012c01480a113aa05f448b891508460a9419089cd05ca06fa0bec00113010286000830b0cbe19340f040298002012c4ed840713010006000804b005200ac33480a080530004015804b0cd2101c52f802902fa05dc52b417d83920002014c001009600ac334865114b100064c580290d6619845ef860f030e0bac09d8c2b12162dec5b38001015224ac0f382e5133a265c0be8988830f00a41758283030e2974359866116e222340c8418780520bac14186b30cc22f7c09d8c2b16ce0014056812b133500a6014898b08d6116c17586b302762de45f28b670cc2001400080a50c1e2c54495899505ce061c0c1817706ba0d6c53a894b1961061e1738a7b15420cbc5da835905fe061c1ca40299316223417586b316f22d9c330800516e2183c0148a9b167e334c4b18c73040209241274029911a0bac0f78b7b0052266a0f7c151111a012c21184cb0096108c15282c1112100a6014898e83cf289464f8a7482530f6c0514105898a315a045c13b14a101f61978cba809704144e481e7020a012c01782eb00fa333452b407d8252293c03e80a70115041602581051abe26020f3c00b009506b62c88c828233117c08c41058f8a012e02589c9009604144c58a5701432fc40504195911a2de2082c105009606545168a58832b012c328898a820b2944025c1050096048c2c0899c820b012c4ed89cd020a274c4c08ca90cbe193461d8a2d13a904164ed82eb060a198432f864d130230ec4ea8c9f032a26e2025c105009606b20e7c68d149d06b61cb81ad14ae07bc4c581c9911a322a0d6c2eb060a19845ef898b014319446488a59193e2882025c10500960bac0e9898e80970e5c05081ef005216044cd402985d60a0c0e786390d66241448380290095028618082eb035a079c22f84c305ca028463c81370aae322c4ca899702fa0c140e4898883cf0bac2c08995132e266c2368c9f131106b617586511256265418280010cbe18e4326865b035a266a082c9cd13920e5c0f3810483df11ac22d810283cf0bac4c086b30ca2197c4ea864d1ad22e1a082c2eb0506274c18286610cbe19ac32681e113aa260464f89b906aa321c229810513b2130c17283f30916253c68e4105892e04120f0cc3b1301075619b8a7683a700ac5e041cf85d60736015863883932e846a041c78b362fb20e2c48f0926070e2bc84ce838315dc4f68486837f18b45f540d585a20b342d180d5077d06ee1aa8baa83730d8c09841058d660a0c175866118f6115c5b88b0f176e04f42b1836f0cbe193433086470c1e0aac6708104832733640c1410386020b9c22f84c303061a2c0818b170325012e0258660836b117c60b41b3970a30d416041ad86a60ce41ce82a70b2210141f441a985fa1a2c58d813083470f54013419586aa2cda0c9c5830915064663d8b3f06e22d9a0c4c16306d5006600c86c4830f006423c418580320dfa08ac0190229021600c808482130064084418380322c720bfc019056105f600c8c5282f300641d34177803233ea0b4c019186d059e00c84b082cb00645c64163803215120acc0191959053e00c8b188263006417040278032009a025cb71060231ec5878bb706a20f6c2ab887d064e012a095c60f16e22edc4b18c7b18e6334c1b88159049d04a62c188ad026e2f92091cca90cc204865ef860f121504660a6848e8207006426182e7163a0fac081410798da2faa082c3cb02fe04c2081c14d1949040613581728167006402e8c12813702cc04d40f588ba056c338887681c3098c2598b3c81bb11846198692819b1aac34281010322330204cc0190226046401340958032098c08a407b8b762cf2039c01917b202642d4403796de2af4012c11f14b1008e13c85de803f02241b2401980f61d8c3b480190df601cc04a876b006e16bc2ea85cb0b861d2c3b6876f0a72008c2218025019a007c392403780321bec04a876b006a15cc01b876d01ee1d2c2da876f1032142408240958b9e2cba012c0370b5e13b4145828505121af433d80dd0ebe143419a83f906da11ac2b3401f85120a1c00f8596804706fc01b85af0a4a0a2414387650fc2040435386810d721a8c2cb8725003f0e641a080570ec20e6c3764019812a1dac00c801f00461db42e58573004a03dc3a540258b6a059c3b785bd0e49008e04a876b0eca0a2414380370b5e17542e18d210e961dbc35381670d021ae4392859706760e643b383411ade33ba00fc1030eda00dc2ea874b02ce05a43928711067611fc3b380e108521aa43994019812a1dac0e080250032007c01180f502061db401b85d50b861d2c3b781070db6041414282890a1a1a7a083c2470a7200dc2d784ed05160a14106826f0c7a18ec355867b0a5215ac2b484230ebe11ac1fc41038a0e040a07ac0950ed61d94083812101ea1db2090c1c1004a006400f8023006e16bc2ea85c31a421d2c3b786af1176091c320873304de01a410686da820f02543b581058ebe03761a4834f0f5d025614482870b9e037401b876d0b8e2c4c364819b068a0252081c28b050a11f4200410189de) (ReplayFast.packedGroup 6 0xb9c0ee410188d62d02074c0031299036e22b84f681af0ae414d40af912e1eea055c20514c9029634887fb100607d43fe40a390de051c436408b86c63552039c07314c901d62848b4480e70e3c0558a0680df23d447885b511a9014e0298ced015e230c0fb88c880a7099c4608cec809b013442f40038006274403a8a7f00de0b9c4a2846b02ea117c045818300a619cc53882c3110a137406b81dc80a7000c03a8a7f00de022c0f789d1132629543448a290056299402980a7028a17e4039861914e20404074406f800601d453f806f14e22ec41cb8a5513a22a2c17c8993014602a45148a99006d028e001807514fe01bc5388bb1024a07bc1cb8a5513a2264c54c8b8901ca036c3f2406f80062954545899300de274204bc5af0791022e20882f9007e040c0bb831280e70494173818306b60d7469d8073006a32c2039c14d10a5013643785b310e1012e1728221091500de01f8c26802f076c0a688fb108d000e235845b0006040c03a8017127a000c173846b08b600dc0258a6e806f01d400b8991139e00ac001845f051a0afc529812516de05dc1808a8106160bb45dd88610cc22dec05281850c8e04dc2a34017800611ac22d81030006005c4c08397024a079c01b89cd122e025a01bc9c905ce117c016818302ee0d444ea82ed060e34b4333865f07b618642f1865b030e00dc4ee804d13961a3409b816d02ae01ca026c18702b2277200bc00308d6116c081800308be005c4c5808b009a263c483809785ce11ac22d819281170bb40bb8996809b00bc5bd8d2d026e05141ed868d1319005e001801705ce11ac22d8d3b03060d741ad8bcb026e01342c182d701150136235845b1962082201bc2e708be025a00bc00305ce11ac22d803f1a76060c1ad804d098a005c2c18bcb026e0a3c5ca401782ee00ac17c82e708d6116c22f8037026e028c176830b1a5a332c3308bbb07b60c7c14780a50ade10541ec88ed15f6005a051ca59028a299a01bc02b17362de42fc82ed0c32296401b8a6702022a8a026c1771a760be4173845f03ba01341ed80a30c9617ec6738137092206fc20a856e81af12a40498b88812f122c2c1804d85ce0462001c0d700ea26444c58105131e26044ca814f132e0c2c330860f0bfe2f7c1768c2b000a000c003809702ae04ec026812f13120764113409793022e2406280cb012e26220a7c2e508be053c4c480a9061a19845ef8d00820b035c4ca89810646262a06bc0d713a633f45e540d780ea035c4e782f908be04141cc835313920c2c11986670cc60e5c0928b6f0c32178c2f68191139a0b94619822d02ae05b409b813913961fac0ea89dc8323271c082c07501ae273c17c891708d6116c22f89d501b2272461281571ab627341728bb1186618b40a7801916de0d440f5830d0cc2199c0188bc70cd618640f8831f02da05c405e8375026e099c31b40d781ae01d40828a8105da074c529410581ae01d40828a6f060224f4015846b08b618b40c8845f05ca053c51380a90986088a0c8c0d705ca2faa082c0750646294a07ccb751921035e12182f9005611ac22d845f1a76035c1cc82ed06a60c2c5bc82330cc2199c32f813717be178c32d8bb9192202940568105035a057c0ae813b14a228841728b910196089c1e4820301f21a6c2494105872e0bb401f8191020a10141ea83db048229440598a2084832dbc21640d78056091c120830d0cc22f7c5dc8c91014a30ac06b8a2084830e5c17c8a59006e2a64120424780562ec45ce8a50835b04941cb8b89019606b45108a2f16de01ca082c4c5020a12346528c511445090e0158d60848300fc5c48c27018a0024515423385da00fc17c841107d20adc2c88337060500260548355001108be5cb830c83ab0f2454e822e83230be40c881d5056d08c619b839c845b0be41164073898a00fc17c845f171233e403980c501c612041d0885f0b6621ba117c52710d908b601f8b8919f2024c15b8867080a240a114c03f05f213744318861095233e2111cc3318f20d4442242158cda0dd2039c39906022c0467c80c501a2038c1d0807310be13042da821481d303a454a421f8afe08e210eca0b0a4e283a10cc619181d0856202842e83e30c040f840e9830e2ffc1ed813701d1078625f834106b60e520d9c35501523212055c0ab1381056609c810080eb078410f80011326085410e82e70002117c0d9807500720e5c5e981590bd223a4546407580720b9c000845f08d6125c21184c303ba29940a280748367085410e82a50366086210ac323000208544c9422184462f1a10ac02b0602000410a82210986117c61585f7163e29c41728c79178e30cc2ab831f06a20dd2113c0cb013501d6673807518861f342f885f5023a13e432685ed08120ab41b2422382c62fca110c3f314e106b618080c500ae06b41d041f1829a0b9422f8c05091e124c26281f0842b085410fc00114a908760008a8a842b0e5c10a81e0843300045384215800204ec60e89928423079c4c0420d80be01741b5420b87ae04c2103c05d004d080e63781308403300452741f182c616220f7c99316de29520f3cb6f1391078600089d083930d44610404d8bfe2f7c054804c81df04ec07741bf85ce117c5ff830116ba060a095c14917be013c002860f16e22edc6698201025506e609d8950836b0cbc5768b111979)) (q (ReplayFast.packedGroup 6 0x3741fb831f05be0d440a684930aae0dec3378b1f0bf619945dc8bda813324445e1409381260db417d803f037e24cc01880bd05f600fc69d8b8904b233e406780df01a206545c180a5056e026402f818d1866083426b85710a9a14cc2ec80e5025e29820c6c463188207ac0c6821e814b00c40bd89090685024e432836d1266293c17282fb007e34ec01881c51712304412c8cf903c606545c180a51866024c15b8099041a135c0b1854d0a66176440e8a60814b0b942318461014a2fcc6408bc6838b0bec01f81bf835606fc61983d71986141415b41bf806211844eb82b702f606e663e8026822b0adc0bd8114836f0bec01f8111184d027617d803f013a0ada0cbc9d71656071204ec17b06860d9c04e4111844e02cc088825c832b00c464b819903360b940cb8194835b258c4c4413d8aa204f2052c20508f602920cbc03102f604141a14195856e106c1e9820a81bb0b94050880b01ba2fca0c9ca1b103e29320c2c32b0639052e6118bf8828b00c415c82a1053a0c740e383ba81f303e4654413d8aa604c2056c14302960b24056410d865e2df2031c0631995041601384e701fd03962688003099d031e47980f711b1031613b8273035d018e18f8b7c804b0abc25b4007800e018c55b802513ce0bb44d3802b0329001e0318007139101f62a98238804700fc17d8c27040e055c07d810118e5001e062802501ca0bb403e806314c2001c0058105078e031c0114105820a2682003c0e5004a018c1768007191a2692003c30b0cc22f7c22b800717cd0416015810f16f103160728063020a009407280630189041600089e081cb018c52a407d80c62984012807d149e05041e38144818b050c0008105134501f603e89c905da293c0a180c518e2269203ec9e30286293c03e8ab4818b050c03ec3530159018e03e800b14f2031401282ed0016039403e810d00c604f44d781cd13f904f62bd83c704f2176c0608184813f1a54014406381820d7c065809f0b1e07640878063135e27f422b800115a22e945c485f902ae335a031c3c71976018c5c5410d818a0094176800b00fa043409e89af18e227f209ec0e5078e04f20c8c001139d061e2ed818582a22c0c11d416f80ce08fa072c07d01ca04ae0058a7881cb0314072807d0016000453740e580160314012807d01ca27cc185866106a60bb463d812b0f09039601280c500fa0bb407281cd1355031603e800b14e101f6062802500fa0bb44ec81d31335001e0038c98801b047c00640e585da0d4c18580d78c7219840038c7a80fb01f44ee802501ae031203ec0c5004a01f400089cf02de0ae4185866711be1a6407286b709ba2e24202815717c6276a0c1c88514062e220b7c1250422218c16082fb007e0bb418386670c3221ac67c8157020205b203ec16f03060f1c0a4889d00fa05520c1c2ed061218e44ca8661000e359a0b7c2ed039904f609e814582a62272095c60f18f6004463a80e517ed035e17683070cc205245b38b79000e04aa062c0c51521008e13c80230af603040e5823e818b03140f78125028a035a056c0ad1751008e1e3857b004502ae11a80aa818b27440b7802513262ebc5d285f10cb617e434c82b9110a137435b8337080a2a4c17d82f517c6055c5c48037018a061c1cf416f804a264c53f89d102b3307c5d2414582922742012c025153d035e0a88852804b035c0928397004a0544080885282670f540bf4025804a265a06bc14514b1031e17188eb018e09e409980d6828b2a7c0a28a8d001627d42e989ac828b051454686b713aa05bc0ac41758686066c0d380cf035612120b7c2ef0c7200ac4cb41598ba626da0a2ca8d000228042e989b081630004540406f83da23c4037822b044a086c07180f110362314468883f0faa06dc27880b0825b000452941198b5e23d46b68b59023222a2081c30d01eb0bec01f859305da197c0c2812d0cb6055c2028b8907460ada017c0f5151a056435080f513aa03d4001810314ce05d413581450002064c0178ce70bf218640b7815709d6292c57080a7007e0bec12c8c11101d05d65338aad03062b02081c15901ea000c0608191032605d401780c1185617d432489b70b06040c670419399ea06e456c419182b2000c07a8aad158203040bac2ef005e160c0818cca82b303d4546815901ea29d40c880031432285c0e48174832303d453a8191113e2aea0c8c0f511c229d20acc0f502b22a320c1c2ef17e9056607a800302b228444e18a1713ea28641aa8175850226fa0acc15905de03d422e8a7514562a9c54b415981ea000c55040f581ea1a840c140f583260a040c8817502b235cc07a419382ea29c20c1c183032205d40ac8a0713e20d4c14080f585ea03d20c1c159030606460ba8a54830f290c1ab8a4082eb16bc00181750b5635b45ac8b2301a22e2424a82bd11c623942db88d282eb05642c988f502ea00fc17d8cf902ae0c340c2c2fb007e0bd42c986670cbe04b434c865b080a21dc15b82c90461060e22e815b02420cb20bac2bd11cd05660ac817500060bb453d8c6913b505d60018a5e8207040c18f880682b3000c549414f829e1fd443d81f91105053e0a7820f03fa22fa0a7c80903ee20020a3c8d311c616d4473412f879201ba08cc5ab0b4a065c26b852e820b00ac15440758a3e01d2020c2f70081022e233808a8207) (ReplayFast.packedGroup 6 0x212c05682b7007e19dc5b7888d01b2116c64f808314d6064c5938017138902b625488528133011c0118c25014a22340a880ad0132132c5b78852815b02940a8888d01a6018c69d82b909ba0ae422d80ad11210296064806308b602cc00182fb1a7602dc0528af719fa31c450a40b7816e038669d82fb014902de1778cfd18e2274a059c0e10192018c22d8047004604945b7836d000600fc17d80f50656012c20182b7056a01f2025c3330656000c01880b7052e00fc059804a81eb00c401f82fb1a7634741f780f5056e05ec0dc807c81eb347401882e507aa2cac0138c1119f2017c63681631041012e17282fb1a7631040988003007e065407a836b07ae14cc15b81630a9a012c66284cf19f209642ec40f5838a01f2070c0c900c6116c32982b9110a0c540018d3b05f605d2064c45b00c603240238023184a055c001830d0cce18645948b6f02da04ec4ed40c9808e008c1778c2502ae0bec17280a1000600fc65486610cce186434c8d430242101426e82b916de05b409b81390222272c58480bd02ae0b94001803f05f634ec5b7819702e20adc133833d04760fdc2bc857f099e30fa031c04700460c343308bdf18362732023c00b0006011c064898700c604ec001804701922f144c340c9808e2604091806280eb031c0c840618002000c5434047818e032403082ef12360f6c023802d19960c7c070846b00ea04dc64440759952199c34c86190cc200b41778ccb00ea246a070c061018e038409c89ca80eb0a0403a4047818e000c0238d5b1429011e0238cfd01c2031c01680030b710386030802d08d60a041778ca91236332c33086670c321a6403ac4f908ba01d418882ca80eb183c0ad81351a8605b42138074818f018409d8bca80eb01d422c82cb0942127c29f83cb0cb101d628b85190945018e4c580618046002c07c8001018e008c03189e10006000455980e1005a02fc3508a3100c201d45bd406381f2000c03189e901c2031c011802d017e1a8451c8b7b177601d6665891b026e029c18f83db07be293a031c00301f203840638023005a0a3405f86a100c629840178ca91996246c07a866100ea0c7c1ed8a3517be331c6738477014e04dc0e74063878e15dc03140f9818e008c5f48a4f05ce000c49f8c9f063e33843248663195227a451c80a70fad031e0638a5681c30bbc1768ac08193000c4ed40c79ab6008a05ac15701b5008e4c5802314a1027608180068047008c04e8003016a279c4468b9b145a2f7c6988abe816b27240a18b9b17be19842fc83bd176a0f6c655409d8046027409640a594b62e1204ecd3b05f602744998b85176a297405f849a813b0004529809d175e11ac265800714be32a407a8a58813b0bec1ac8c25197a02744eb812508d6132c0808151079e214c45388a51392109c01584eb1585027661282b909ba104c0b082630a75008e0118a56812b03045d9406185de2eea011c98b025a29440308023007e284c0ae80d301b21adc00182fb1a7624cc64f8b91013a02f404a833f0106319406284dd031622ac25484b3002a0f141be814714c1025647682b7198a12bc25983b9077e0f1407b82d106c6298454e81a917e6235c049c507178d020e01f8a131a760cfc632815d01b22e4417d80bd018a062c4558079002a0e94232829313bd008e018802309ba04cc442407d85f600fc5c48c11019e037c052402380c2000c17d803f1a760db4499803100fa057c0ae8b9100460c343308095017a020c02d817b18ca03144768078810700c40138031017a01b4149832480472234186866117be183c5cd802313cd01f6030800305f600fc69d8933006e2e246088259019e037c052881511da2e0c04e807983160054149832b06662fcc63b816300f901d64f480f513c901860308b2901260ae426e8413081e101444282fb007e34ec4998031010607b45d183991426034c19f833d02ae02b4062807514c20c343308667016a19ac34c80c7019201e41ba80e1063e0a842198146819329842ae89eb015228da063c2c505920d5424f8a3881072ca4049809c80eb0f1413a814501062fcc03a83bb02c502d6330866717be1a645dc89e9140a279a056c031081e0ae42668431078a051414f8bf30b360eea04ecb95012b21945278bdf0cd62ee44dd81bb13cd024e15c8d3b1266032c2be408f82f60c94013406f83560bec01f8d3b02c2066408b811480c3024c04e806f015a00fc509846b099634ec499806114c21574186866116e2115c080847280f323cc063884301e609143ef8079037a032431f826c80c302f401883c504f222ac048808f016a15d42b687cf1612177404a806102a208d205ac279078a02f40c340ad88d6132c5278565061a02d4056865f078a27a44dd878519bd01be23584cb06da001c2d7855d016a16bc07c8b23079204644798d17025e2cec468854100dd03e62d782fb007e2e2412c8cf901a223cc2d58d17025d02d61b688650b1623cc0768828813b024c64f80cb05f600fc613846b09960db400385af0aba03e42c580b50356027466184d9169d03e62d783c911e5024e0db809313ce2b1407c8a368127024c0c6803f05f60b940508a131a760db44998185101603741fb831f05be0d4458481bf0aae08520dfc0bd0916133c67b83c50472019c455418d90ca024c17d82e51a760db449981851016))) (q (q (ReplayFast.packedGroup 6 0x20408283448187000c00440b986720fec25a405b80da005402d81de802302fc17382ff01a60d6429d8b7f0bfa266459e819f05ce041a007c13f0045002602c80230012003c006805700c6030c05c801100dd030e4468b9b0bee2c7c2fc83bd0bf602f409d80c5018e02641aa80c2818b054404d8031017a34ec0c082b909ba22141ea8413010a05fc0628c2504ba08ec2ab8aa51a82032209dc4cb030e04943f380a9018d026e00580748013008c02b8063001e00340048011018e02e40374009813600ac1aa8bcf0bf600240618098801304ec5948187072e2c9c6a680088137056c06380cb013604ec0ec8b9b0bf2184465f415b81522f2403a400f80ae008c0b1805900c600340ad80110056003c0c8806e802304ec01582f506a630e461580111829066605f8bb5170a30d416082fb0935050e22b8143171d065e05e8cd4832b223c3da834d112500961d8802483130624098407f868201fc194419385a6119c2328bf30545064664f80c6831b0f1c26481c081fb03f432740ab8f7e1ecc0fa87b0800300040554073800201ca0c3c00103dd0616000821c830700045e8417b800224c20bac00112f505c6000897482c700045324161800224820a2c001141904e6000897c826b00044c141338002283a097c00112fd04b60008af082470004548411f80022bca08ec001156d04660008aaa822f000455c411580022ad2089c00115c904460008972821f0004571410d80022ba2081c001141104060008aee81f300044d440f580022b4a077c0011595038e0008ad681c300044b240dd80022b5206dc00115cd03660008af481af000452240c98002291a063c001145102de000892e816b000452440b3800228fa058c001146502b60008aea814b000456f409d80022b7204cc00114fd025e00089fe811f000456d408980022ac203cc00112dd01d60008a7080df0004546406380022952030c001152901660008a8a80af0004549405180022502025c0011289012600089f0808f00044f140418002282a01ac0011245008e00089d0801b00044c940058a821292000c001008e00344c7400180820004176800d132e00d40028c2502ae0c343308bdf0c1e036a000c001001a26440028035061219845ef860f004600340d68301016a00da011c00d01ea011c0118035000200140a4800d061219843338bdf16e2186434c805100920b24238847309e6155c1b8899100ae055c025899c80af0bec01f8c2519f2015c01b83571311015e08689b28097011c0118001000a05240b68a05084e0f72024c0470046001401a80d706110106000800d132100d64c0800d800a011c0118001009600d400689ef159e052408f8c71164e30bc17681570066284c566400d800a011c01185d3006a012c02389f70046047c002846b05f60124020805713ea0bb418386630bda043c6a78157006e26f41ab800d1a4d015e01a804b184a1734259853a808300d40258047000a11ac26589fb008202744fa4041806a012c0208004809300d4025804713ee008c08f800508d627cc02489f505da0c2c32f865b021e353c0ab82c30305012601a80470046012c4fb811f000a11ac6128157021e08ba020cc250b9a055c20282b2806b00d40238023000a010408f8049029231c45938c2f05d20bb40ab803300b2034c0584049806a0642020c04b06ed00d6002846b008e008c01a804b02a204040928061023e02ca01ac047004600142e980470046018408f804b024a018c020800508d6025c01a810100c2011c011811f061a198c2f680490112199c30c8005009604940528d3b05f600fc2358b9904ce05b40ab8b89182233e403a807d02aa205447680791705010624b804b008e008c0928d3b023e00142358399184a03640ab815d013204040a88057006a039425684a91a9e05b441685af10b2010416386170b3209d40d78b710d7e21240d884730c82274c2b28cb680c7012c0238023000a11ac0564061872e012e00080c70096018c35b89ce8097031c00089cf008e008c00280c70096018c15c846b02a2040426e8413080a221469d82fb007e13a40308b8904b233e40678b830686138c2d6806f0a56177421d807581de21d2037c4cd1139012e03a80630572031c61286b709ba055c202804a80c3055c025c0050566276a00bc11d0426102a002c001000a2a140028061008e008c00280010246273a002c01708b6266c05b80e101ba001408180b705ca000c01f82fb006206dc025806f0192069409b808f032e0ada025c003007e0bec0db8195017a34ec5c4807d19f2037c5c182b70226012c00a81cb0be5032607a80c881bb000c08180f505f602dc0028d3b01ba02e463f80c9026e34cc0e18c448193260426a8b66800b040c0238023019205340928003007e0bec0028157171233e407180ef98be221a064c0ef1301001607a8047004603e40648005136a31ac3064103965202da07cc0c916f2261207ac2ef133903260238023060e353c330820117be30b44c040b7808e263a059c09901ca0f1c42640a5823e08a204bc007012e21aa00bc063007e005c33b80a5008e008c17d888d02a22dbc092830d109a199c10c8cf8802f02940238023002e02b62658099911a05445b78083824a214a00bc0171746018a00bc0a500c600fc04c8677008e008c612815705f622340a88b6f024a) (ReplayFast.packedGroup 6 0x4f40f540118aee0112002c02d0c890006002800106da0022000c01d0002001417f801100360d641e18b87197a0b8c2a585a7034e34bc009803f068a2db414e82a3071a025416083f30b0d00460028011001200742c88005170e051409a8049066e005c04b82f3008e34dc0138654802f00740008005007e34bc00585a705ce0282008c01d0a3e16440108001000a034c17f8011054a00fc5c48d2f02ae169c27184d709c200240b4800b01c6037408c80f501f211540a48ba500562e3c59385f90ab60ef430c869918aa05b400b849c802300140088009001a00141ac83c3170e0cdc08b8089023200a40054011801a001400e859100220092014c2e701fa34da008c01d0b220014008800b01de037407a82f3174a17e4013c699005100460028010804b036c04782f30242027a00ec005003900860008005033e13942d3801d8a760022000c01d02c60bfc0028009078a034c5d3814d15f2003c00080f101d609ec2e085c5015e2ef40a7400185fe0014004835919e6034c00e8163001e0f145d38af9029a00040108067017e22aa010c00500120f040058a2d00e90006000805301ce01ec1c580ae803b034c0028009018215ec13c8cbb17d205bc688401b800a002200cc0e5030e020a002c019000a04dc172888d05a21ab464f8021004a05840d0801c800b0b44002803b007e004c00d80d30d4a035407980ed16da01b2012c1370032008416886ad000a01841728151111a25e464f803b007a004c00d81af1722065c0b180730b1601642b087f901da228200cc023000a004c0108137000600644bc82ff111a04c4356800d193e00ac00e819307b601845cd85f900b211d4091401d816e0e0408881390152009200cc06300460084006800306c20b7c00c8137000a00fc00e80130066009c0b881110226023c2f58055021d00ce001836105be327c05b80b3019205ec2f5805501ad009e006802b000a00cc5e785f50bda2e4c001836105be006409b8005003a004c0138175070201540964027801a00ac5e785f7163e0d8416f8019026e001400e801301a6009c01a804f00be015466e813880bf3374097405597da0a8c14f8bf301160f62027c3c5192900d609b8005007a00fc5f58b4b00aa03a2013c005007600fc1a2402588ae2b22010c177001601d45c383c302ee0d64002803b007e034c171834516da136c04a86b5071900160698a13026e00141ac86c105c6059a002c04f026e000c4468a1302ba351417f8c9f0062028c0b28069000a008407980f701da005460c8151004a016c0b180730b1602ac0ff834f0fe10096291810480430014034813700620594069804f142605746a28925172224940188003111a057417f81510042009415182d1076e009c04086770219009e001888d00e2306405740258062059414a8c590236017c0134021853a0a8416883bb18b20edc2598027010a0c6c3f4400580d204dc069804f0006223450980050526054401083bb14d22242010c0ed01ee04dc002829300d2013c00183330b0a0bfc64f80a3111a054411d80730fdd0016034804f000604dc199858506560c7c018816505fe327c051800d111a001407980f701da00945f98bbf004205e414f808b07b212dc0a880fb00d608ec444816300e604cc08f81831615009601a817b02e200ac0d94021826e0a5c195833300d200c4001888d07da04ec0a8852d0329001609b832b066601a40188165009e284c0ae80d31a8a24945c88bf3000a0a5c5f6813b0a5a1f2a002c2ff026e00c40b2832b0666034c4928bbf0262013c5f9806900060a7c0128151026e1adc0188165009e034c4928bf306560ccc5df808b07b200846a28a1302ba2e4403480030b0a0bfc64f80a3000a236c0438c65032e058c03b84511a1e019203bc10b188e014a002c1370062013c06983331a8a284c0ae80690006161417f8c9f014622341cc83b1018a01dc0cd809303da02f409f88a310620014440413f800622343f9409382c609f40c78052804b00c414f80e517d60094476408b882a10341604069826e00c40b28c9f009e034c001888d142605746a282ff0d620f142ce82d106c224941dc8b9119a2054c039809302362fcc09d829f00d2107c04585d680d304dc01880d3078a24940b2804f00063514509815d172233440a9816305fe327c051888d17f604940c388470fc6215c0fd81f501d601a443c413b852e0f441e680850fd1046e5e38bed021b04940c3884c812723e4049858c81170b7c21e80250581019603280eb03a208f413e406580a608dc0b1404f809e0d8c2d08c0901da03cc35684e509be138c09b84d7075a000c509815d1a8a05f4018805b0b1623ec045404f86c6168460480f701e6034c27284df09c604dc26b83ad001a0bfc1df80190d5a119c2708003111a284c0ab831f05320a4c0be813b01ca14b425b8c31067e319403281d70236013c0a38132809f0394015804f0bf217dc30c8b1f021a235c0b6855702860472086c10d194202d2032c065034504ee0ae86b716da03fc04241378006026a094c5af01ca214a022c393026e339c02285f505be1924094848a820f076c08340b985e202e2050c2ff0141028e584816b03d501360518901009901e669d8078820f115c48683550c01041608287b911360d3c44a4105820a1edc1a68898820b0d2c1a487bc818b)) (q (ReplayFast.packedGroup 5 0xd0c23b83190261001605f8007175e0004005802f000a2984499818c800b000c00482e7000a04e40b083c7002100160018009017e1a84140800d0002001c0028079090e040406c8133016a0bd41ab8c388017001c5948001005e000c07080e3004a0022003c015001601d400780090602125c00a888d001a001403c80310036060400f801703da02f400c815f02ba2e4402d833305260a5c0038013019601740168697032e00a420a818702a2072c10b87ad109221444278855025220b404680cd0c7a2d92003c00500f2006c0188181001e002400c815d02be2e4400b80bd00b60cac00f8293066631dc5df8301000200541138189062e15340ce827904ee03941e48127000e061c0264019802e02f400f80310036060401f800f00120c04000800500f201f401b8b8904b2205406880df1706016c0c58018802f006c01f800f00120c0400a888d02aa005c01b8cf9182201cc3f9401782c60054446800d001e008c0ab81e500e600745938115023a005c058401d801a0004087812d015a159400e401f8062006c0078009000213744428ce3008603fc0bf401b800a026200cc33306560a4c5df8013031208e200ac0c3001f018c00a8187001d0056002809700021a8404e800d01660d5c1608b8501de0a0400580030c8630e4052400f800a01e4007801519d60b8c197819911ba049465d80e5153a21cc0c281490245005600c8041009200540054019801e05240958015072d003e00c80310302001403c81990246008c006803103022e942fc8619001d00661cb809b002b003400180230d0e015a007c125000a01e45da832f0176003c0cc80bf167200643f18cbb02e607a40138162801f001403c81510ce60532002c00d005602fc00d8075004230ec19c86570bde003c002831f003e0052002c001054a002c0018643001a00e4002400f803601d400582a500420ce400080030c86003401c800f063e0012007c01b00ea002c01582e70006003405f80390722003c2c1839506a2008405c80570b260182007c2a50056006c03a800b05ce02fc000800f068e1aec0f0400f82c60a94015801b00ea002c05f839118320af417386a1000200cc1a88061072a00bc68d84830122003c0ca40338016000c01980210672031c0538812806700340008103028a11a4099401b806600ac5da83db006202fc0068001054a018c0258051004617ac00d839700ae0fb41fa830100fe06d2019c02b009601440cc81228057008c01580c3024500b6065814a80570034000806302b201ba014c109024d009e0f98846804b02fc0c64021800201ba00ec35300560de200dc1490971005e0a081068027) (ReplayFast.packedGroup 1 0x36001c00080030d6e026a000c009000e2ebc04d80bf000e000401f82fb000a10e400580cf03562e22005c2e7181a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17989 : (runProg 6 (evenMask 217) (s17989,get4 s17989 0) p17989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z384 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s17989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5123 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1510,(R Z7004 u70 70),Z1510,Z1510⟩,(R Z2592 u82 82),Z3449⟩,⟨⟨(R u91 Z554 91),(R Z5447 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7534 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2793,Z3784⟩,⟨⟨Z936,(R (R Z5899 u18 18) u82 82),Z936,Z936⟩,(R u101 (R u71 Z2000 71) 101),(R u121 Z2974 121),(R Z4300 u56 56)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R (R (R Z6717 u18 18) u68 68) u70 70) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2366,Z3203,(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5177 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1537,(R (R (R Z7308 u18 18) u82 82) u88 88),Z1537,Z1537⟩,Z2646,Z3568⟩,⟨⟨(R Z669 u69 69),(R Z5492 u48 48),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1762,(R (R Z7559 u18 18) u82 82),Z1762,Z1762⟩,(R Z2830 u56 56),Z3839⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R Z6070 u70 70) u104 104),(R (R (R Z1036 u68 68) u82 82) u88 88),(R (R (R Z1036 u68 68) u82 82) u88 88)⟩,(R u44 Z2119 44),(R u121 (R u91 Z3040 91) 121),Z4376⟩,⟨⟨(R u91 Z1384 91),(R (R Z6819 u68 68) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2406 u48 48),Z3251,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5305,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1554 27),(R Z7371 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2685,Z3619⟩,⟨⟨(R u80 Z713 80),Z5596,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z7680 u88 88),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2858,Z3891⟩,⟨⟨(R u21 Z1104 21),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2217 u108 108),(R u57 Z3118 57),(R Z4476 u36 36)⟩,⟨⟨(R u27 Z1403 27),(R (R Z6924 u70 70) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2464,Z3297,Z4967⟩⟩,⟨⟨⟨(R u74 Z488 74),(R (R Z5375 u36 36) u48 48),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1592 91),(R (R (R Z7511 u18 18) u82 82) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2732 101),Z3690⟩,⟨⟨(R u80 Z810 80),(R (R Z5771 u36 36) u48 48),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7789,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2939 121),(R Z4164 u48 48)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6496,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u101 Z2313 101),Z3174,(R Z4560 u36 36)⟩,⟨⟨Z1470,(R (R Z6973 u70 70) u88 88),Z1470,Z1470⟩,Z2562,Z3322,(R Z5066 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5134 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1514,(R (R Z7011 u70 70) u104 104),Z1514,Z1514⟩,Z2616,Z3463⟩,⟨⟨Z565,Z5461,Z565,Z565⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7538 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2797,Z3792⟩,⟨⟨(R u91 Z964 91),(R Z5990 u68 68),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R u121 Z2978 121),Z4316⟩,⟨⟨(R (R Z1331 u10 10) u18 18),(R (R (R Z6765 u18 18) u68 68) u82 82),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,Z2371,Z3207,(R Z4664 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5188 u56 56),Z35,Z35⟩,⟨Z1541,(R (R (R Z7312 u18 18) u82 82) u104 104),Z1541,Z1541⟩,Z2656,Z3575⟩,⟨⟨Z680,Z5506,Z680,Z680⟩,⟨(R Z1787 u36 36),(R Z7633 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2839,Z3859⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u88 88),(R Z6090 u70 70),(R (R (R Z1041 u68 68) u82 82) u88 88),(R (R (R Z1041 u68 68) u82 82) u88 88)⟩,(R u74 Z2150 74),Z3074,(R Z4408 u56 56)⟩,⟨⟨(R u91 Z1389 91),(R (R Z6840 u68 68) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2414,Z3260,Z4728⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5316,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1564 27),(R Z7376 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2690,Z3635⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5661,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u37 Z1885 37),Z7694,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2896,(R Z4084 u36 36)⟩,⟨⟨Z1111,(R (R Z6382 u18 18) u82 82),Z1111,Z1111⟩,(R u44 Z2226 44),(R u121 Z3138 121),Z4512⟩,⟨⟨(R u91 Z1423 91),(R (R (R (R Z6947 u18 18) u70 70) u82 82) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2482 u104 104) u108 108),Z3303,Z4996⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z5398 u48 48),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1615,(R (R Z7518 u18 18) u82 82),Z1615,Z1615⟩,(R Z2748 u85 85),Z3696⟩,⟨⟨(R u80 Z816 80),(R Z5789 u48 48),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1958,(R Z7807 u104 104),Z1958,Z1958⟩,(R u121 Z2944 121),Z4188⟩,⟨⟨Z1212,Z6556,Z1212,Z1212⟩,(R u101 Z2322 101),Z3180,(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R Z1498 u85 85),(R (R Z6980 u70 70) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2567 u18 18),Z3351,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5146,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1518,(R Z7022 u70 70),Z1518,Z1518⟩,Z2626,Z3524⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R (R Z5469 u36 36) u56 56),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7543 u18 18) u82 82) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2803,Z3816⟩,⟨⟨(R u91 Z973 91),(R Z6014 u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u57 Z2070 57),(R u121 Z2982 121),(R Z4332 u36 36)⟩,⟨⟨(R u27 Z1364 27),(R (R (R Z6797 u18 18) u68 68) u82 82),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2378,Z3211,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5215 u48 48),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1545,(R Z7334 u88 88),Z1545,Z1545⟩,Z2674,Z3589⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z5525 u48 48),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1811,(R (R Z7652 u88 88) u104 104),Z1811,Z1811⟩,Z2847,Z3866⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6264 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u74 Z2162 74),(R Z3101 u108 108),Z4428⟩,⟨⟨Z1394,(R Z6851 u68 68),Z1394,Z1394⟩,Z2420,Z3265,Z4954⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5322,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1571 27),(R (R (R Z7502 u18 18) u82 82) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2695,Z3645⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R (R Z5689 u48 48) u56 56),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u101 Z1891 101),Z7740,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2911 u88 88) u104 104),Z4112⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R (R Z6390 u18 18) u82 82),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u88 88)⟩,Z2276,(R u121 Z3149 121),(R Z4528 u48 48)⟩,⟨⟨(R u91 Z1427 91),(R (R (R (R Z6951 u18 18) u70 70) u82 82) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2523 121),Z3308,(R Z5036 u48 48)⟩⟩,⟨⟨⟨(R u74 Z509 74),(R Z5402 u48 48),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1629 u16 16),(R (R (R Z7523 u18 18) u82 82) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2776 u38 38) u56 56),Z3750⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z5847 u48 48) u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1969 37),(R Z7812 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57),Z4244⟩,⟨⟨(R (R Z1226 u8 8) u56 56),Z6586,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2339,Z3193,(R Z4596 u48 48)⟩,⟨⟨Z1502,(R (R Z6993 u70 70) u104 104),Z1502,Z1502⟩,Z2578,Z3372,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5173 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1528,(R Z7029 u70 70),Z1528,Z1528⟩,Z2641,Z3550⟩,⟨⟨(R Z643 u5 5),Z5478,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1756,(R (R Z7553 u18 18) u82 82),Z1756,Z1756⟩,Z2824,Z3824⟩,⟨⟨(R u91 Z982 91),(R (R Z6054 u70 70) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2102 121),(R u57 (R u27 Z3014 27) 57),(R Z4356 u56 56)⟩,⟨⟨(R u91 Z1380 91),(R (R (R Z6802 u18 18) u68 68) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2382,Z3236,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5255,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1549,(R Z7341 u88 88),Z1549,Z1549⟩,Z2679,Z3614⟩,⟨⟨(R u74 Z703 74),Z5579,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1847,(R (R Z7665 u88 88) u104 104),Z1847,Z1847⟩,Z2854,Z3880⟩,⟨⟨(R u21 Z1097 21),(R (R Z6364 u18 18) u82 82),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2175 44),(R u57 Z3106 57),(R Z4456 u56 56)⟩,⟨⟨(R u27 Z1398 27),(R (R (R Z6918 u18 18) u70 70) u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2431,(R (R Z3288 u48 48) u56 56),Z4958⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z5326,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1585 91),(R (R (R Z7507 u18 18) u82 82) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2712 37),Z3661⟩,⟨⟨(R u71 Z770 71),(R Z5748 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 Z1896 101),Z7761,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2932 121),Z4148⟩,⟨⟨(R u21 Z1150 21),(R Z6454 u88 88),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u101 Z2304 101),Z3160,Z4544⟩,⟨⟨Z1447,(R (R (R Z6956 u18 18) u70 70) u82 82),Z1447,Z1447⟩,Z2537,Z3313,Z5042⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5432,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u80 Z1648 80),(R (R Z7528 u18 18) u82 82),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2784,Z3775⟩,⟨⟨(R u80 Z826 80),(R Z5869 u56 56),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u101 Z1996 101),(R u57 Z2954 57),Z4272⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6618 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2353 u38 38) u48 48),Z3199,(R Z4624 u48 48)⟩,⟨⟨Z1506,(R Z6998 u70 70),Z1506,Z1506⟩,Z2588,Z3378,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5125,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1511,(R Z7006 u70 70),Z1511,Z1511⟩,(R Z2593 u82 82),Z3451⟩,⟨⟨(R u91 Z557 91),(R Z5450 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7535 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2794,Z3786⟩,⟨⟨(R u27 Z941 27),(R (R Z5954 u68 68) u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R u121 Z2975 121),Z4304⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2367,Z3204,(R Z4656 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1538,(R (R Z7309 u18 18) u82 82),Z1538,Z1538⟩,Z2647,Z3570⟩,⟨⟨(R Z670 u69 69),(R Z5493 u48 48),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1763,(R (R Z7560 u18 18) u82 82),Z1763,Z1763⟩,(R Z2831 u56 56),Z3841⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R (R Z6072 u70 70) u104 104),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,(R u44 Z2128 44),(R u121 (R u91 Z3041 91) 121),Z4380⟩,⟨⟨(R u91 Z1385 91),(R (R Z6820 u68 68) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2407 u48 48),Z3257,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5308 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1558 27),(R Z7372 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2686,Z3620⟩,⟨⟨(R u74 Z716 74),Z5606,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z7683 u88 88),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2886,Z4052⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2219 u108 108),(R u121 Z3132 121),(R Z4488 u48 48)⟩,⟨⟨(R u27 Z1404 27),(R Z6927 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u80 Z2465 80),Z3298,Z4983⟩⟩,⟨⟨⟨(R u74 Z489 74),(R (R Z5378 u36 36) u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1597 91),(R (R Z7512 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3691⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5783 u36 36) u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1936 101),(R Z7804 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2940 121),(R Z4176 u56 56)⟩,⟨⟨Z1202,Z6534,Z1202,Z1202⟩,(R u101 Z2316 101),Z3175,(R (R Z4564 u36 36) u48 48)⟩,⟨⟨(R Z1494 u85 85),(R (R (R Z6974 u70 70) u88 88) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2563 u18 18),Z3326,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5135,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1515,(R (R Z7012 u70 70) u104 104),Z1515,Z1515⟩,Z2618,Z3465⟩,⟨⟨(R u44 Z574 44),Z5462,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2800,Z3799⟩,⟨⟨(R u91 Z967 91),(R Z5994 u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R u121 Z2979 121),Z4320⟩,⟨⟨(R u74 Z1345 74),(R (R (R (R Z6794 u18 18) u68 68) u82 82) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2374,Z3208,(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5190,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1542,(R (R Z7315 u18 18) u82 82),Z1542,Z1542⟩,Z2662,Z3577⟩,⟨⟨Z681,Z5507,Z681,Z681⟩,⟨(R Z1788 u36 36),(R (R Z7644 u88 88) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2840,Z3860⟩,⟨⟨(R u21 Z1044 21),(R Z6092 u70 70),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u74 Z2152 74),Z3096,Z4412⟩,⟨⟨(R u91 Z1390 91),(R Z6842 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2415,Z3262,Z4732⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5317 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1565 27),Z7390,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2691,Z3641⟩,⟨⟨(R u80 (R u71 Z752 71) 80),(R (R Z5665 u36 36) u48 48),(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7733 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2908 u88 88) u104 104),(R Z4096 u48 48)⟩,⟨⟨Z1115,(R (R Z6384 u18 18) u82 82),Z1115,Z1115⟩,(R u44 Z2227 44),(R u121 Z3142 121),(R Z4516 u36 36)⟩,⟨⟨(R u91 Z1424 91),(R (R (R Z6948 u18 18) u70 70) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2490 57),Z3304,(R (R Z5014 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u74 Z506 74),(R (R Z5399 u48 48) u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1621,(R (R Z7519 u18 18) u82 82),Z1621,Z1621⟩,Z2753,Z3743⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5799 u48 48),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1959 37),(R Z7808 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z4212⟩,⟨⟨(R Z1223 u56 56),Z6562,(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2325,Z3181,(R Z4580 u36 36)⟩,⟨⟨(R Z1499 u85 85),(R (R Z6981 u70 70) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2568,Z3352,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5149 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1519,(R Z7024 u70 70),Z1519,Z1519⟩,Z2630,Z3525⟩,⟨⟨Z621,(R Z5470 u36 36),Z621,Z621⟩,⟨Z1749,(R (R (R Z7544 u18 18) u82 82) u104 104),Z1749,Z1749⟩,Z2804,Z3817⟩,⟨⟨(R u91 Z977 91),(R Z6026 u68 68),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u57 Z2076 57),Z2998,(R Z4344 u48 48)⟩,⟨⟨(R u27 Z1377 27),(R (R (R (R Z6798 u18 18) u68 68) u82 82) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2379,Z3219,Z4684⟩⟩,⟨⟨⟨Z88,Z5235,Z88,Z88⟩,⟨Z1546,(R (R Z7335 u88 88) u104 104),Z1546,Z1546⟩,Z2675,Z3593⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z5567 u48 48),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1813,(R Z7658 u88 88),Z1813,Z1813⟩,Z2850,Z3868⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z6354 u18 18) u82 82) u88 88),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u74 Z2163 74),(R Z3102 u108 108),(R Z4432 u36 36)⟩,⟨⟨(R u27 Z1395 27),(R Z6869 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2421,Z3268,Z4955⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5323 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1572 27),(R (R (R Z7503 u18 18) u82 82) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2700,Z3647⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R (R Z5713 u36 36) u56 56),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u101 Z1892 101),(R Z7745 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2916 57),Z4116⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R Z6394 u18 18) u82 82),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,(R u37 Z2278 37),(R u121 Z3150 121),Z4532⟩,⟨⟨(R u91 Z1429 91),(R (R (R Z6953 u18 18) u70 70) u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2525 121),Z3309,(R Z5037 u48 48)⟩⟩,⟨⟨⟨(R u74 Z510 74),(R Z5412 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u80 Z1635 80),(R (R Z7525 u18 18) u82 82),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R Z2777 u38 38) u56 56),Z3754⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5848 u48 48) u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1970 37),(R Z7816 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57),Z4248⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z6606 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2348,Z3194,Z4604⟩,⟨⟨Z1503,(R Z6995 u70 70),Z1503,Z1503⟩,Z2579,Z3373,(R Z5095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5174 u48 48) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1530,(R Z7031 u70 70),Z1530,Z1530⟩,Z2642,Z3563⟩,⟨⟨(R Z665 u69 69),Z5485,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1759,(R (R Z7554 u18 18) u82 82),Z1759,Z1759⟩,(R Z2827 u56 56),Z3830⟩,⟨⟨Z989,(R Z6058 u70 70),Z989,Z989⟩,(R u121 Z2106 121),(R u57 (R u27 Z3015 27) 57),Z4360⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z6803 u18 18) u68 68) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2401,Z3240,Z4700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5292 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1550,Z7343,Z1550,Z1550⟩,Z2680,Z3615⟩,⟨⟨(R u74 Z704 74),Z5587,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7673 u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2855,Z3881⟩,⟨⟨(R u21 Z1098 21),(R (R Z6366 u18 18) u82 82),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2185,(R u57 Z3111 57),Z4460⟩,⟨⟨(R u27 Z1399 27),(R (R Z6920 u70 70) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2432,Z3291,(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5333 u48 48),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1586 91),(R (R (R Z7508 u18 18) u82 82) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2714 37),Z3663⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5749 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1898 101),(R Z7770 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2933 121),(R Z4152 u36 36)⟩,⟨⟨(R u21 Z1152 21),(R Z6456 u88 88),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z2307 101),Z3169,Z4548⟩,⟨⟨(R u21 Z1455 21),(R (R (R Z6957 u18 18) u70 70) u82 82),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2541,Z3314,Z5048⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z5439 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u80 Z1651 80),(R (R Z7529 u18 18) u82 82),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2788,Z3776⟩,⟨⟨Z830,(R Z5870 u56 56),Z830,Z830⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z2955 57),(R Z4276 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6620 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2354 u38 38),Z3200,Z4632⟩,⟨⟨Z1507,(R Z6999 u70 70),Z1507,Z1507⟩,(R Z2589 u82 82),Z3380,Z5115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5127,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1512,(R Z7007 u70 70),Z1512,Z1512⟩,Z2594,Z3456⟩,⟨⟨(R u91 Z558 91),Z5452,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7536 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2795,Z3787⟩,⟨⟨(R u27 Z945 27),(R (R (R Z5974 u18 18) u68 68) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R u121 Z2976 121),Z4308⟩,⟨⟨Z1307,(R (R Z6725 u68 68) u70 70),Z1307,Z1307⟩,Z2368,Z3205,(R (R Z4659 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1539,(R (R Z7310 u18 18) u82 82),Z1539,Z1539⟩,Z2649,Z3572⟩,⟨⟨Z671,(R Z5495 u56 56),Z671,Z671⟩,⟨Z1765,(R (R Z7561 u18 18) u82 82),Z1765,Z1765⟩,Z2834,Z3854⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u88 88),(R Z6083 u70 70),(R (R (R Z1038 u68 68) u82 82) u88 88),(R (R (R Z1038 u68 68) u82 82) u88 88)⟩,(R u44 Z2131 44),Z3052,(R Z4384 u36 36)⟩,⟨⟨(R u91 Z1387 91),(R (R Z6823 u68 68) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2409,Z3258,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5314,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1559 27),(R Z7373 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2687,Z3632⟩,⟨⟨Z724,(R (R Z5634 u48 48) u56 56),Z724,Z724⟩,⟨(R u37 Z1879 37),(R Z7685 u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2887,Z4076⟩,⟨⟨Z1109,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1109,Z1109⟩,(R Z2220 u108 108),(R u121 Z3136 121),Z4504⟩,⟨⟨(R u91 Z1421 91),(R Z6929 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u80 Z2471 80),Z3299,Z4986⟩⟩,⟨⟨⟨(R u74 Z495 74),(R Z5383 u48 48),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1598 91),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2738 101),Z3692⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5784 u36 36) u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1937 101),(R Z7805 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2941 121),Z4180⟩,⟨⟨Z1203,(R Z6538 u104 104),Z1203,Z1203⟩,(R u101 Z2317 101),Z3178,(R Z4568 u36 36)⟩,⟨⟨(R Z1495 u85 85),(R (R Z6977 u70 70) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2564 u18 18),Z3339,(R Z5081 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5136,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1516,(R (R Z7014 u70 70) u104 104),Z1516,Z1516⟩,Z2621,Z3517⟩,⟨⟨(R u44 Z585 44),Z5463,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1712,(R (R (R Z7541 u18 18) u82 82) u104 104),Z1712,Z1712⟩,Z2801,Z3811⟩,⟨⟨(R u91 Z970 91),(R (R Z5998 u68 68) u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R u121 Z2980 121),Z4324⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z6795 u18 18) u68 68) u82 82),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2376,Z3209,(R Z4672 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5193,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1543,(R (R Z7316 u18 18) u82 82),Z1543,Z1543⟩,(R (R Z2670 u36 36) u56 56),Z3578⟩,⟨⟨Z691,Z5508,Z691,Z691⟩,⟨(R Z1789 u36 36),(R Z7647 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2841,Z3861⟩,⟨⟨(R u21 Z1051 21),Z6251,(R u21 Z1051 21),(R u21 Z1051 21)⟩,Z2160,(R Z3099 u108 108),Z4416⟩,⟨⟨(R u91 Z1391 91),(R Z6843 u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2416,Z3263,Z4937⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5320 u48 48),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1566 27),Z7392,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2692,Z3642⟩,⟨⟨(R u80 Z754 80),(R Z5687 u48 48),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1889 101),Z7736,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2909 u88 88) u104 104),Z4104⟩,⟨⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R (R Z6386 u18 18) u82 82),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u88 88)⟩,(R u44 Z2233 44),(R u121 Z3143 121),Z4520⟩,⟨⟨(R u91 Z1425 91),(R (R (R Z6949 u18 18) u70 70) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2516 121),Z3305,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R u74 Z507 74),(R Z5400 u48 48),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1627 u16 16),(R (R Z7521 u18 18) u82 82),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2762,Z3746⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5820 u48 48),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1960 37),(R Z7810 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57),(R Z4216 u36 36)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6564,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2329,Z3188,(R Z4584 u36 36)⟩,⟨⟨Z1500,(R Z6982 u70 70),Z1500,Z1500⟩,Z2570,Z3353,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5163,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1520,(R Z7025 u70 70),Z1520,Z1520⟩,Z2632,Z3545⟩,⟨⟨Z628,Z5473,Z628,Z628⟩,⟨Z1750,(R (R (R Z7545 u18 18) u82 82) u104 104),Z1750,Z1750⟩,Z2805,Z3820⟩,⟨⟨(R u91 Z979 91),(R (R (R Z6046 u18 18) u70 70) u82 82),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2093 121),(R u57 (R u27 Z3003 27) 57),Z4348⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z6800 u18 18) u68 68) u82 82),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2380,Z3233,Z4688⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5240 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1547,(R Z7338 u88 88),Z1547,Z1547⟩,Z2677,Z3595⟩,⟨⟨(R u80 Z700 80),Z5572,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1814,(R (R Z7661 u88 88) u104 104),Z1814,Z1814⟩,Z2852,Z3874⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6358 u18 18) u82 82),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2164 u108 108),(R Z3103 u108 108),(R Z4444 u48 48)⟩,⟨⟨(R u27 Z1396 27),(R Z6872 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2427,Z3271,(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5324,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7504 u18 18) u82 82) u88 88) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2703 37),Z3649⟩,⟨⟨(R u80 Z760 80),(R (R Z5734 u48 48) u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1894 101),(R Z7746 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2929 57),Z4136⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R Z6398 u18 18) u82 82),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,(R u37 Z2285 37),Z3155,Z4536⟩,⟨⟨(R u91 Z1430 91),(R (R (R Z6954 u18 18) u70 70) u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2529 121),Z3310,(R (R Z5038 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u74 Z511 74),(R Z5424 u48 48),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u80 Z1642 80),(R (R Z7526 u18 18) u82 82),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2779 u38 38) u56 56),Z3756⟩,⟨⟨(R u80 Z822 80),(R (R Z5849 u48 48) u56 56),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1972 37),(R Z7817 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57),Z4256⟩,⟨⟨Z1254,(R Z6608 u104 104),Z1254,Z1254⟩,(R (R Z2350 u38 38) u48 48),Z3197,(R Z4608 u56 56)⟩,⟨⟨Z1504,(R Z6996 u70 70),Z1504,Z1504⟩,Z2581,Z3375,(R Z5098 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5175 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1532,(R Z7034 u70 70),Z1532,Z1532⟩,Z2644,Z3564⟩,⟨⟨(R Z666 u69 69),(R (R Z5490 u48 48) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1760,(R (R Z7557 u18 18) u82 82),Z1760,Z1760⟩,(R Z2828 u56 56),Z3833⟩,⟨⟨Z995,(R Z6062 u70 70),Z995,Z995⟩,Z2112,(R u121 (R u91 Z3029 91) 121),Z4364⟩,⟨⟨(R u91 Z1382 91),(R (R (R Z6804 u18 18) u68 68) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2403 u48 48),Z3245,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5293 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1551,Z7347,Z1551,Z1551⟩,Z2681,Z3616⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z5591 u48 48),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z7678 u88 88),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2856,Z3882⟩,⟨⟨(R u21 Z1099 21),(R (R Z6368 u18 18) u82 82),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2207,(R u57 Z3112 57),Z4464⟩,⟨⟨(R u27 Z1400 27),(R Z6922 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2433,Z3292,Z4963⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5356 u48 48),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1590 91),(R (R (R Z7509 u18 18) u82 82) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3670⟩,⟨⟨(R u80 Z807 80),(R (R Z5761 u36 36) u48 48),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 Z1899 101),(R Z7771 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121),Z4156⟩,⟨⟨(R u71 Z1193 71),(R (R Z6462 u88 88) u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u101 Z2310 101),Z3172,Z4552⟩,⟨⟨(R u21 Z1461 21),(R (R (R Z6958 u18 18) u70 70) u82 82),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2547,Z3315,Z5049⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5441,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1654 u88 88),(R (R Z7530 u18 18) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2790,Z3780⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5871 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1998 101),(R u57 Z2956 57),(R Z4288 u48 48)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6626 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2356,Z3201,(R Z4636 u56 56)⟩,⟨⟨Z1508,(R Z7000 u70 70),Z1508,Z1508⟩,(R Z2590 u82 82),Z3441,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5129,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1513,(R (R Z7010 u70 70) u104 104),Z1513,Z1513⟩,Z2600,Z3460⟩,⟨⟨Z560,(R Z5457 u48 48),Z560,Z560⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7537 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2796,Z3789⟩,⟨⟨(R u27 Z954 27),(R (R (R Z5976 u18 18) u68 68) u82 82),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2977 121),Z4312⟩,⟨⟨(R Z1330 u10 10),(R (R Z6729 u68 68) u70 70),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2369,Z3206,(R (R Z4660 u48 48) u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5185,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1540,(R (R Z7311 u18 18) u82 82),Z1540,Z1540⟩,Z2651,Z3574⟩,⟨⟨Z679,(R Z5499 u56 56),Z679,Z679⟩,⟨(R Z1786 u36 36),(R (R Z7562 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2837,Z3858⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z6086 u70 70),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,Z2148,(R u44 Z3069 44),(R Z4396 u48 48)⟩,⟨⟨(R u91 Z1388 91),(R (R Z6826 u68 68) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2411,Z3259,Z4724⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5315,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1560 27),(R Z7374 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2688,Z3633⟩,⟨⟨(R Z747 u16 16),Z5644,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1880 37),Z7693,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2890,Z4080⟩,⟨⟨Z1110,(R (R Z6378 u18 18) u82 82),Z1110,Z1110⟩,(R Z2221 u108 108),(R u121 Z3137 121),Z4508⟩,⟨⟨(R u91 Z1422 91),(R Z6930 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u80 Z2477 80),Z3302,Z4994⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z5390 u48 48),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1606,(R (R Z7517 u18 18) u82 82),Z1606,Z1606⟩,(R u101 Z2740 101),Z3694⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z5785 u36 36) u56 56),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1939 101),(R Z7806 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121),Z4184⟩,⟨⟨Z1206,Z6554,Z1206,Z1206⟩,(R u101 Z2320 101),Z3179,(R Z4572 u36 36)⟩,⟨⟨Z1496,(R (R Z6979 u70 70) u88 88),Z1496,Z1496⟩,(R Z2565 u18 18),Z3341,(R Z5084 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5144 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1517,(R (R Z7015 u70 70) u104 104),Z1517,Z1517⟩,Z2623,Z3519⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R Z5465 u36 36),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7542 u18 18) u82 82) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2802,Z3814⟩,⟨⟨(R u91 Z971 91),(R Z6006 u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u57 Z2067 57),(R u121 Z2981 121),Z4328⟩,⟨⟨(R Z1355 u82 82),(R (R (R Z6796 u18 18) u68 68) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2377,Z3210,Z4676⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5201 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1544,(R (R Z7319 u18 18) u82 82),Z1544,Z1544⟩,(R (R Z2672 u36 36) u56 56),Z3579⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5516,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1799,(R Z7648 u88 88),Z1799,Z1799⟩,Z2845,Z3864⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6262 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u74 Z2161 74),Z3100,Z4420⟩,⟨⟨(R u91 Z1393 91),(R Z6847 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2418,Z3264,(R Z4945 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5321,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1570 27),(R (R (R Z7501 u18 18) u82 82) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2693,Z3644⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z5688 u48 48),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u101 Z1890 101),Z7737,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2910 u88 88) u104 104),(R Z4108 u56 56)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R Z6388 u18 18) u82 82),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,(R u44 Z2239 44),(R u121 Z3144 121),Z4524⟩,⟨⟨(R u91 Z1426 91),(R (R (R Z6950 u18 18) u70 70) u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2519 121),Z3307,(R Z5029 u48 48)⟩⟩,⟨⟨⟨(R u74 Z508 74),(R Z5401 u48 48),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1628,(R (R Z7522 u18 18) u82 82),Z1628,Z1628⟩,Z2771,Z3749⟩,⟨⟨(R u80 Z819 80),(R Z5844 u48 48),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1961 37),(R Z7811 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57),(R Z4228 u48 48)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z6572 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2335,Z3192,(R Z4588 u36 36)⟩,⟨⟨Z1501,(R Z6992 u70 70),Z1501,Z1501⟩,Z2573,Z3359,(R Z5092 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5172 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1527,(R Z7028 u70 70),Z1527,Z1527⟩,Z2639,Z3546⟩,⟨⟨(R Z640 u5 5),(R Z5474 u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1752,(R (R Z7552 u18 18) u82 82),Z1752,Z1752⟩,Z2806,Z3823⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6048 u18 18) u70 70) u82 82),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2096 121),(R u57 (R u27 Z3012 27) 57),Z4352⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z6801 u18 18) u68 68) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2381,Z3234,Z4692⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5252,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1548,(R Z7340 u88 88),Z1548,Z1548⟩,Z2678,Z3613⟩,⟨⟨(R u80 Z701 80),Z5578,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1817,(R (R Z7664 u88 88) u104 104),Z1817,Z1817⟩,Z2853,Z3875⟩,⟨⟨Z1095,(R (R Z6362 u18 18) u82 82),Z1095,Z1095⟩,Z2170,Z3105,Z4452⟩,⟨⟨(R u27 Z1397 27),(R Z6876 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2430,Z3277,Z4957⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5325,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u91 Z1584 91),(R (R (R Z7506 u18 18) u82 82) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3651⟩,⟨⟨(R u71 Z765 71),(R Z5747 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 Z1895 101),(R Z7747 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2931 121),Z4140⟩,⟨⟨Z1148,(R (R Z6400 u18 18) u82 82),Z1148,Z1148⟩,(R u37 Z2291 37),Z3158,(R Z4540 u56 56)⟩,⟨⟨Z1446,(R (R (R Z6955 u18 18) u70 70) u82 82),Z1446,Z1446⟩,(R u121 Z2532 121),Z3311,(R Z5039 u48 48)⟩⟩,⟨⟨⟨Z512,Z5431,Z512,Z512⟩,⟨(R u80 Z1644 80),(R (R Z7527 u18 18) u82 82),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2781,Z3763⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5854,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1995 101),Z7835,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2953 57),Z4264⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6614 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2351 u38 38) u48 48),Z3198,Z4612⟩,⟨⟨Z1505,(R Z6997 u70 70),Z1505,Z1505⟩,Z2584,Z3376,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5176 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1535,(R Z7035 u70 70),Z1535,Z1535⟩,Z2645,Z3566⟩,⟨⟨(R Z668 u69 69),(R Z5491 u48 48),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1761,(R (R Z7558 u18 18) u82 82),Z1761,Z1761⟩,(R Z2829 u56 56),Z3835⟩,⟨⟨Z1008,(R Z6066 u70 70),Z1008,Z1008⟩,Z2117,(R u121 (R u91 Z3038 91) 121),Z4368⟩,⟨⟨(R u91 Z1383 91),(R (R (R Z6805 u18 18) u68 68) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2404 u48 48),Z3247,Z4708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5294 u48 48) u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1552,(R Z7362 u104 104),Z1552,Z1552⟩,Z2684,Z3618⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R Z5594 u56 56),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7679 u88 88),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2857,Z3886⟩,⟨⟨(R u21 Z1103 21),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2214,(R u57 Z3117 57),Z4472⟩,⟨⟨(R u27 Z1401 27),(R Z6923 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2434,Z3293,Z4964⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5366 u48 48),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1591 91),(R (R (R Z7510 u18 18) u82 82) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2729 101),Z3689⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1901 101),(R Z7774 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121),Z4160⟩,⟨⟨(R u71 Z1194 71),Z6494,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u101 Z2311 101),Z3173,(R Z4556 u36 36)⟩,⟨⟨(R u21 Z1467 21),(R (R Z6971 u70 70) u88 88),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2553,Z3316,(R Z5052 u56 56)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5443,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1659,(R (R (R Z7531 u18 18) u82 82) u104 104),Z1659,Z1659⟩,Z2792,Z3783⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5879 u70 70),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R u101 (R u71 Z1999 71) 101),(R u121 Z2973 121),Z4296⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6628 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2358,Z3202,Z4640⟩,⟨⟨Z1509,(R (R Z7001 u70 70) u104 104),Z1509,Z1509⟩,(R Z2591 u82 82),Z3443,Z5122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17989 ok17989)
