import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s33780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 102258474139694) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 16845668388) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500755045) (lf 7674566195271317061658) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1035945568885194806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 679955) (lf 14496325720) (lf 679955) (lf 679955)) (node (lf 7315693613) (lf 999889283538452516) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 125358956118106) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 7231799294908138962958) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859795) (lf 14496235580) (lf 1859795) (lf 1859795))) (node (node (lf 120956615032972) (lf 1080990363466727526) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027736550504451858438) (lf 1022408384810631188) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332555800657) (lf 990873288056438804) (lf 53332555800657) (lf 53332555800657)) (lf 1148555360443678942))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 14630469678) (lf 15637749927) (lf 15637749927)) (node (lf 16040845521) (lf 1044959919931719728) (lf 16040845521) (lf 16040845521)) (node (lf 136905372803303) (lf 122056126218266) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961228892078224) (lf 8043744288718243676218) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063285182484) (lf 7674485122781442850828) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16175194343) (lf 11140530214) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 1026922978682372154) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350227) (lf 7674566188674247294990) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523817079) (lf 8560262135479863541828) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613844508694) (lf 16644104312) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047028805) (lf 124804636540950) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961569) (lf 7231817313704694988822) (lf 123709890961569) (lf 123709890961569)) (lf 3326217))) (node (node (node (lf 122887) (lf 3260753) (lf 122887) (lf 122887)) (node (lf 837764100167843978) (lf 12080037940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 124808529051708) (lf 1712209) (lf 1712209)) (node (lf 9150666052578913616040) (lf 891800691847659552) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 9150611993433217990732) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 8191093036038052151308) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856721) (lf 11811618864) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972959257) (lf 1026938369496236039) (lf 5972959257) (lf 5972959257)) (node (lf 17047216314) (lf 1022405085738827788) (lf 17047216314) (lf 17047216314)) (node (lf 15101305051) (lf 999877188910546958) (lf 15101305051) (lf 15101305051)) (node (lf 16577781975) (lf 8191345275000580702288) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 9371756731943835041836) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1022431474957811738) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 7969741119849947774998) (lf 1876069) (lf 1876069)) (lf 3277079))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 9150611980239078457396) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 1022435875957178438) (lf 16174948553) (lf 16174948553)) (node (lf 1941675) (lf 114359947362336) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 1144008872412823596) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 8191291194421656813580) (lf 6510288983) (lf 6510288983)) (node (lf 811091) (lf 127550328635448) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 1026943869403299936) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 82473304375316) (lf 15101321435) (lf 15101321435)) (lf 136905574121688)) (node (node (lf 125905692598437) (lf 9371927868729675431980) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132727140365) (lf 1022439171941974048) (lf 51132727140365) (lf 51132727140365)) (node (lf 9003074083391570215076) (lf 104463671476246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359023)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 139646432886830) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1022431475763118118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 90170288537626) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3359079) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 1144034160575987766) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1044959922884509788) (lf 14430134419) (lf 14430134419)) (node (lf 16175177901) (lf 114360215797796) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 123154362794038) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487963) (lf 9150666044325327929434) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117015867454570648) (lf 8191029986742780477454) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007157) (lf 14898937916) (lf 2007157) (lf 2007157))) (node (node (lf 6375612443) (lf 15435874311) (lf 6375612443) (lf 6375612443)) (node (lf 14430036163) (lf 1022425976996937748) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600517712) (lf 999880487445430292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 1144037459110920238) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13624729743) (lf 15234203704) (lf 13624729743) (lf 13624729743)) (node (lf 136905372803301) (lf 738678303845810208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587159) (lf 6051198665889813790732) (lf 48934106587159) (lf 48934106587159)) (node (lf 1958119) (lf 104464745218086) (lf 1958119) (lf 1958119))) (node (node (lf 963853893275631750) (lf 963882479503720524) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 6493992582353198022670) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800679) (lf 122058944790596) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 17046757502) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 1022435872735952918) (lf 13490512069) (lf 13490512069)) (node (lf 8302034753247350751392) (lf 84672461881366) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293453))) (node (node (node (lf 1171591) (lf 3424597) (lf 1171591) (lf 1171591)) (node (lf 33538124898317) (lf 102266661453876) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 127558583386172) (lf 62127843418129) (lf 62127843418129)) (node (lf 892971) (lf 10737877024) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3219847) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 126457528238156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 8117360102938608271372) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 8117450194722365145136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877015) (lf 1080981567373705302) (lf 14563877015) (lf 14563877015)) (node (lf 1556640) (lf 124803965452300) (lf 1556640) (lf 1556640)) (node (lf 1826911) (lf 107761669537806) (lf 1826911) (lf 1826911)) (node (lf 66527500640313) (lf 8191345279398627213400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 8855274919476792344620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 15234973722) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 8117360108436166410262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321))) (node (node (node (lf 1384583) (lf 3391835) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 9150620987438333214772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556937) (lf 15235334214) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 122056528871456) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 117656804573230) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 8855473100950141190230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 8560280119092047478796) (lf 8120967257) (lf 8120967257)) (node (lf 2023669) (lf 13288128568) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 15033491552) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 1022413881966198798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 720657308266528788) (lf 17114603743) (lf 17114603743)) (lf 1007675)) (node (node (lf 8412490009117514285188) (lf 126455380754476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939107644646129676) (lf 1022408385884373028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798886) (lf 8191246163922941165590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1080976068271767598) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 15235072038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738601) (lf 10335256602) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3539303) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 1117019159478976566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973368901) (lf 1044959923018727518) (lf 5973368901) (lf 5973368901)) (node (lf 1080994217999302828) (lf 127554355527716) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3556974613) (lf 136348502523958) (lf 3556974613) (lf 3556974613)) (node (lf 94905178124557991190806554) (lf 8486529217773582450784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 7674539167076483022862) (lf 1794139) (lf 1794139)) (node (lf 958565) (lf 120959030493246) (lf 958565) (lf 958565))) (node (node (lf 1812127759) (lf 16107044869) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1022438071625023508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944727638820388896) (lf 108861583835156) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3514795))) (node (node (node (lf 172037) (lf 3260743) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 15435874350) (lf 3959791659) (lf 3959791659)) (node (lf 16040648847) (lf 124809065988152) (lf 16040648847) (lf 16040648847)) (node (lf 136904835899561) (lf 747685502832132128) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 139650460008506) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 8117243009348296425484) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992464) (lf 8191345251910836518950) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 1026932874287022156) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 9372063008604333998182) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 91268994875406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798647) (lf 8560262136579375169606) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813457) (lf 1144008871808188460) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 1044959918186889238) (lf 14027399365) (lf 14027399365)) (node (lf 1013430876934635680) (lf 7674566193072293806102) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195157))) (node (node (node (lf 335879) (lf 3408215) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 112162266251316) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 12751495230) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811083) (lf 104464342564896) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751396) (lf 136353133035596) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804116066455) (lf 9395699724) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 8117540266714912718896) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972865490711134356) (lf 14362402902) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 8117540248023215046670) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496542763149099064) (lf 122060555403356) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88253503491431971867082756) (lf 112161729380396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794251) (lf 1022413883174158368) (lf 1794251) (lf 1794251)) (node (lf 134705812644037) (lf 990874387568066582) (lf 134705812644037) (lf 134705812644037)) (lf 3260709))) (node (node (node (lf 1384581) (lf 3539291) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 131953475846196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 1022439175163199568) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 91270471270436) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 136348502523950) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 131955757547606) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 8117234003248553295886) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007219) (lf 14764703800) (lf 2007219) (lf 2007219))) (node (node (lf 14832328845) (lf 1035953267681312868) (lf 14832328845) (lf 14832328845)) (node (lf 8412634141899923931268) (lf 1022435872199081998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 8117306064141126238228) (lf 17114587351) (lf 17114587351)) (lf 2089087)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 124805576097828) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805189808295) (lf 8191327228716233981974) (lf 135805189808295) (lf 135805189808295)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 14362001454) (lf 7046832169) (lf 7046832169)) (node (lf 14027415695) (lf 1022431476434206768) (lf 14027415695) (lf 14027415695)) (node (lf 132506789404901) (lf 8117540254620284813338) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3441003) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 16643981366) (lf 16174686381) (lf 16174686381)) (node (lf 5973254165) (lf 5903597691702104670220) (lf 5973254165) (lf 5973254165)) (node (lf 7584210991) (lf 8560081975002093977638) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147957909) (lf 1105974) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998078634) (lf 126458870415456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608357357961242) (lf 6125039686479826386958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114357) (lf 7969930296323065118788) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375563279) (lf 1144046255808168048) (lf 6375563279) (lf 6375563279)) (node (lf 5973286983) (lf 1022401787874983958) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179345) (lf 120956211920916) (lf 123710025179345) (lf 123710025179345)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3490125) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 1144050653250650158) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074081079438) (lf 811064) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052579048063144) (lf 91270202834976) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13758734477) (lf 3309943) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 119860458373196) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 7674566187574735667212) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312604388730732592) (lf 127554489745446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 13691314252) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 139654620758136) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555817037) (lf 990869989521555470) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130791) (lf 127556637229126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 1022405086678351898) (lf 15638077641) (lf 15638077641)) (node (lf 1876195) (lf 6125057705276382412822) (lf 1876195) (lf 1876195)) (lf 3326229))) (node (node (node (lf 335889) (lf 3539287) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 119858847760436) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 1022438074846249028) (lf 15101206733) (lf 15101206733)) (node (lf 1958125) (lf 107762877497376) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (node (lf 134152566636692) (lf 9150566962934502342742) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 7674728317161321299980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 120958090969136) (lf 958515) (lf 958515))) (node (node (lf 12550627475) (lf 14630821978) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 15234859020) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 120955809267726) (lf 6376087639) (lf 6376087639)) (lf 136905708437736)) (node (node (lf 99517413499043) (lf 9371909854331165917228) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1022425977802244128) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 999881586957058070) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309863))) (node (node (node (lf 1646737) (lf 3440993) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 990910671921840216) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 90163980468260) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 139647037456430) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 8855446081551400173658) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 5903633721598635327502) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 13153894460) (lf 2023603) (lf 2023603))) (node (node (lf 14832279693) (lf 15301640197) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 16845488142) (lf 1630279) (lf 1630279)) (node (lf 53332690051105) (lf 8117360107336654782484) (lf 53332690051105) (lf 53332690051105)) (lf 14093884496544365527102)) (node (node (lf 88859811120682653817520134) (lf 1008905279020367918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1022438072698765348) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 8560289131788860375062) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 548869) (lf 548869)) (node (lf 126455112851590) (lf 112155286749230) (lf 126455112851590) (lf 126455112851590)) (node (lf 121509793800333) (lf 1022413883576811558) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642343) (lf 8117288053041151606810) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 1117010363385823286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 15235481688) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 11006345252) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8855473103149164445786) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 7305586271203111387150) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 999920069864292412) (lf 1859763) (lf 1859763))) (node (node (lf 120957017686156) (lf 1117019160485757030) (lf 120957017686156) (lf 120957017686156)) (node (lf 14430052551) (lf 1022413882368851988) (lf 14430052551) (lf 14430052551)) (node (lf 53332555800609) (lf 999880487445397524) (lf 53332555800609) (lf 53332555800609)) (lf 1148555360443678910))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 1144034160575987758) (lf 11879653541) (lf 11879653541)) (node (lf 14966988943) (lf 11811971120) (lf 14966988943) (lf 14966988943)) (node (lf 132506789404841) (lf 127553684439066) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 12544308438262308438036) (lf 8117206980551277395980) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17114734831) (lf 990883183661121574) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546404981246148614) (lf 1080966174210916410) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1423171021246464044) (lf 9371981942711529554020) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350219) (lf 8117288046444081840142) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121147495) (lf 118760409858116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 123709890896033) (lf 7674539171474529533974) (lf 123709890896033) (lf 123709890896033)) (lf 3195149))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1144013269854765108) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 124809065988156) (lf 62127843418185) (lf 62127843418185)) (node (lf 909421) (lf 972865486348288032) (lf 909421) (lf 909421))) (node (node (lf 79174434898054) (lf 3473785) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 90169349013516) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856689) (lf 990888681219260464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 12819243169) (lf 1022407284762116108) (lf 12819243169) (lf 12819243169)) (node (lf 14832853197) (lf 9529950222) (lf 14832853197) (lf 14832853197)) (node (lf 2039929) (lf 120960238452816) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 1008900880973873196) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 1022435873004388378) (lf 6107521091) (lf 6107521091)) (node (lf 59930430971941) (lf 8117315072439892623382) (lf 59930430971941) (lf 59930430971941)) (lf 3293463))) (node (node (node (lf 1106053) (lf 3293529) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 125356405981236) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 1022438074980466758) (lf 16175079633) (lf 16175079633)) (node (lf 1958115) (lf 118757993938976) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 9060139054) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 9371954913417183887446) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 114358605185036) (lf 8120901719) (lf 8120901719)) (node (lf 811059) (lf 491576) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 1035951068658057312) (lf 120409073868939) (lf 120409073868939)) (node (lf 6778560579) (lf 1022405085873045518) (lf 6778560579) (lf 6778560579)) (node (lf 140202833862875) (lf 84672327663636) (lf 140202833862875) (lf 140202833862875)) (lf 2056315)) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132458639373) (lf 1044959918857977888) (lf 51132458639373) (lf 51132458639373)) (node (lf 1892455) (lf 8117450180428713984022) (lf 1892455) (lf 1892455)) (lf 3408175)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 12482723886) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 1022435873809694758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454227529) (lf 91269800181786) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 3408231) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688745) (lf 15033172022) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 14764761180) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 118758262374436) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 126452763508790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 82472901722126) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131109) (lf 15570108476) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214780943) (lf 15436144742) (lf 2214780943) (lf 2214780943)) (node (lf 15503777987) (lf 1022431474555158548) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738600517664) (lf 9932603412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 15301640238) (lf 1400875) (lf 1400875)) (node (lf 14966939791) (lf 124807320944696) (lf 14966939791) (lf 14966939791)) (node (lf 132506789388489) (lf 7231862355198526914592) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 3539313) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 7231790286609372577804) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089199) (lf 114360350015526) (lf 2089199) (lf 2089199))) (node (node (lf 117657945956486) (lf 1008918475643289676) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638576148527) (lf 131956831289446) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 738668408241160206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800663) (lf 7969930297422576746566) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319065) (lf 810742494416715820) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 990874388038123542) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714764448) (lf 720658407509721110) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 9371783757939645825076) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 1859644) (lf 62128917192777) (lf 62128917192777)) (node (lf 909411) (lf 999887084515196960) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 9150666036628746534988) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 8191147079233580695564) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 107763951239216) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805780629) (lf 1117010364392734806) (lf 10805780629) (lf 10805780629)) (node (lf 12752126112) (lf 124803965485068) (lf 12752126112) (lf 12752126112)) (node (lf 53332690034775) (lf 108861181181966) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466164312) (lf 120960775323736) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 16845586458) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 8191147084731138834454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277089))) (node (node (node (lf 1646727) (lf 3440987) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 126455917625396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579145) (lf 16845946950) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 127554087092256) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 119855827861550) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 9150621006130030886998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288921) (lf 120955675049996) (lf 6510288921) (lf 6510288921)) (node (lf 2056437) (lf 13959299128) (lf 2056437) (lf 2056437))) (node (node (lf 14832378011) (lf 1144037459110920199) (lf 14832378011) (lf 14832378011)) (node (lf 125907840311491) (lf 124804099670030) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070935) (lf 7969714097152671875092) (lf 14967070935) (lf 14967070935)) (lf 2089211)) (node (node (lf 8412526037914533249156) (lf 9371981911925203976236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 747687706351681572) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563297027211302) (lf 108861718052886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 13690830894) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 16845684774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751456828358694338600) (lf 104463939911706) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 15435874358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5570600981) (lf 15235530846) (lf 5570600981) (lf 5570600981)) (node (lf 1957999) (lf 792724797640802342) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 442373) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911276715) (lf 8855464099248444571744) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 8117261024846317568014) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852564533) (lf 122058542137406) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079639) (lf 16107217008) (lf 4228079639) (lf 4228079639)) (node (lf 1646665) (lf 1044959918052671508) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 114359142055956) (lf 123710025212121) (lf 123710025212121)) (lf 3547567))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 16107044910) (lf 3959808043) (lf 3959808043)) (node (lf 16040845455) (lf 124809334456376) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803273) (lf 7010510433512864399392) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3473779) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824099) (lf 8486466156383682871372) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8191029985643268849676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 8560280133385698639910) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 1035940073541779532) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 792711603769704462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 118760544075846) (lf 7986667575) (lf 7986667575))) (node (node (lf 1843361) (lf 810742494550982700) (lf 1843361) (lf 1843361)) (node (lf 14564270277) (lf 10067140630) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 8117288050842128351254) (lf 827491) (lf 827491)) (lf 3227925))) (node (node (node (lf 598023) (lf 3424599) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 117659824472116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078722576) (lf 15235268670) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 811051) (lf 7305793446681575456800) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 134152566751380) (lf 139651667968076) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571270) (lf 999876089398919180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085497268139327664) (lf 118759067680816) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269787) (lf 1008926172224684122) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 1022438071088152588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338135) (lf 118756785979406) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 127558113624156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274378863047984037892) (lf 8265105209906579554348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663115) (lf 124805307629600) (lf 1663115) (lf 1663115)) (node (lf 134705812644005) (lf 999881586957025302) (lf 134705812644005) (lf 134705812644005)) (lf 3309861))) (node (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 9372026952319524274228) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 1044959922079203408) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 8117360116132747804708) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 1089582) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 8191020979543525720078) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056439) (lf 14898937912) (lf 2056439) (lf 2056439))) (node (node (lf 10805747853) (lf 1080989263955099748) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 1022438071222370318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144037465621479638) (lf 90169885884436) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544902529118)) (node (node (lf 30239321546787) (lf 98959670804526) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849485) (lf 1022424878559035428) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394310) (lf 118757322850326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 1144031961552699438) (lf 7046897705) (lf 7046897705)) (node (lf 14966988999) (lf 1022435874480783408) (lf 14966988999) (lf 14966988999)) (node (lf 136904835916005) (lf 118757591285786) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3457387) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833297) (lf 1144050653250650166) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241689621) (lf 6051171644292049518604) (lf 6241689621) (lf 6241689621)) (node (lf 8523735143) (lf 96768163708966) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 139646432886791) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078618) (lf 131956428636256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357895706) (lf 720654009463209998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 8191291225207982391364) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375858203) (lf 16643981317) (lf 6375858203) (lf 6375858203)) (node (lf 7047028807) (lf 1022405086409916438) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179297) (lf 122055723565076) (lf 123710025179297) (lf 123710025179297)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 17046683694) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159822) (lf 1859640) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8855486620552901755048) (lf 96767761055776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286643) (lf 123158993305676) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 8191075021639542636556) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074449) (lf 990888681219227696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 1144026464598868044) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1022395190134030348) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 999877188910514190) (lf 6241869901) (lf 6241869901)) (node (lf 16712130775) (lf 8191327260602071187536) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1022408385213284378) (lf 15638143177) (lf 15638143177)) (node (lf 1892579) (lf 7969732112650693017622) (lf 1892579) (lf 1892579)) (lf 3162391))) (node (node (node (lf 598033) (lf 3178841) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 15235317828) (lf 16174948557) (lf 16174948557)) (node (lf 1941731) (lf 8191246169420499304480) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 9060139013) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 119861129461846) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 8191237151226128269324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 122057602613296) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 14630838362) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 16845471756) (lf 14161600707) (lf 14161600707)) (node (lf 8523604059) (lf 122055320911886) (lf 8523604059) (lf 8523604059)) (lf 136905708437720)) (node (node (lf 125905692565667) (lf 8265123224305089069100) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1022431475360464928) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041039229092) (lf 10066821142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 61026049777679) (lf 12482723894) (lf 61026049777679) (lf 61026049777679)) (node (lf 712787) (lf 1022438076188426328) (lf 712787) (lf 712787)) (node (lf 7584194637) (lf 990882084149461028) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 1026919677798285319) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 123159932829786) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709622509721) (lf 6124994650483552600078) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056419) (lf 13288128572) (lf 2056419) (lf 2056419))) (node (node (lf 87971266199692) (lf 15301910628) (lf 87971266199692) (lf 87971266199692)) (node (lf 12027664485213765386246) (lf 1022399588717477908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690018385) (lf 8191147083631627206676) (lf 53332690018385) (lf 53332690018385)) (lf 115457101795695841518534718)) (node (node (lf 127004935774371) (lf 1080962874132037678) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306960662733) (lf 1022439172210409508) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870067985174806694) (lf 122055857782806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 155655) (lf 155655)) (node (lf 126455045701766) (lf 136347495350318) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886822541) (lf 124805710282790) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243913) (lf 8191075029336124031002) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 14362001462) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 16846094424) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 104464611000356) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 102263641554998) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 7674521152677973508110) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1728691) (lf 1044956066809086012) (lf 1728691) (lf 1728691))) (node (node (lf 2214813719) (lf 15435874309) (lf 2214813719) (lf 2214813719)) (node (lf 15503794375) (lf 124804502323220) (lf 15503794375) (lf 15503794375)) (node (lf 53332555735073) (lf 9932570644) (lf 53332555735073) (lf 53332555735073)) (lf 1148555360443547838))) (node (node (node (lf 1597579) (lf 3490115) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 1035951066443415598) (lf 15637749925) (lf 15637749925)) (node (lf 16040730767) (lf 15235153968) (lf 16040730767) (lf 16040730767)) (node (lf 136904835915977) (lf 6125057710773940551712) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711091220) (lf 8190993956846249820172) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1974511) (lf 11140562982) (lf 1974511) (lf 1974511))) (node (node (lf 118207768879251) (lf 12483338298) (lf 118207768879251) (lf 118207768879251)) (node (lf 173726931304500) (lf 131956697071716) (lf 173726931304500) (lf 173726931304500)) (node (lf 122610379350171) (lf 8191075022739054264334) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 8191345268403510935620) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830169) (lf 17046741118) (lf 6509830169) (lf 6509830169)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 123709622460577) (lf 8117261029244364079126) (lf 123709622460577) (lf 123709622460577)) (lf 3244301))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7896044232040197341236) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 124809334456380) (lf 62128917192781) (lf 62128917192781)) (node (lf 893027) (lf 999887084515164192) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 8855473095452583051340) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 91268860657676) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057660081) (lf 999895880608219184) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 1035945570965700694) (lf 10268893333) (lf 10268893333)) (node (lf 12752126112) (lf 1022408384273760268) (lf 12752126112) (lf 12752126112)) (node (lf 15101305037) (lf 8191210130727875624974) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295481) (lf 122059750096976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476983971) (lf 11543167020) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 1022438072027676698) (lf 6107521035) (lf 6107521035)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789)) (lf 3490079))) (node (node (node (lf 1187975) (lf 3342681) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 9371972909123995729972) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 1022439174492110918) (lf 15101206673) (lf 15101206673)) (node (lf 2056431) (lf 8191345248612301635616) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 102263641554990) (lf 11879456909) (lf 11879456909)) (node (lf 93694038668630720082395158) (lf 8486529212276024311894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 118756651761676) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 12751192120) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 1080987064797626464) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6778593349) (lf 1022407284896333838) (lf 6778593349) (lf 6778593349)) (node (lf 15101321431) (lf 6051252713483388846100) (lf 15101321431) (lf 15101321431)) (lf 1040507)) (node (node (lf 125906229502117) (lf 9371954890327439704108) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 15235022880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731273252903) (lf 107762206408726) (lf 57731273252903) (lf 57731273252903)) (lf 3440943)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1144016568389681198) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 1022438072832983078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454227497) (lf 96767358402586) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033385995) (lf 3424615) (lf 5033385995) (lf 5033385995)) (node (lf 62125695688721) (lf 1035953265466703926) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569875) (lf 15235514460) (lf 14698569875) (lf 14698569875)) (node (lf 15906676909) (lf 120957285662756) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 126452897726518) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 5903651735997144842254) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 991349) (lf 114361960628286) (lf 991349) (lf 991349))) (node (node (lf 6375612439) (lf 1144040758115811430) (lf 6375612439) (lf 6375612439)) (node (lf 127008023044291) (lf 1022435872601735188) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600452128) (lf 104463537258516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1144039658134208558) (lf 3154485291) (lf 3154485291)) (node (lf 16040845511) (lf 124807857881144) (lf 16040845511) (lf 16040845511)) (node (lf 132506789388457) (lf 8560027928508030550048) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 81373255860236) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 8117540261217354580006) (lf 1974385) (lf 1974385))) (node (node (lf 117657878806662) (lf 1008918475777507404) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228341815) (lf 9372026979807314968678) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 90169483231246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800631) (lf 8560226107782356140102) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 1035922479140683820) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 1022438071759241238) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714698912) (lf 720658407778156566) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 2056252) (lf 62128917192721) (lf 62128917192721)) (node (lf 909387) (lf 10737909792) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3359103) (lf 5435957263) (lf 5435957263)) (node (lf 134702322458773) (lf 131955086458956) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 96766418878476) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 108863462883376) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877013) (lf 14362386518) (lf 14563877013) (lf 14563877013)) (node (lf 1441952) (lf 1022425976460066828) (lf 1441952) (lf 1441952)) (node (lf 69825498701915) (lf 8117504219226196017166) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496543863466164280) (lf 122060286967896) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894308389) (lf 8265060173910305767468) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980235) (lf 1022407286104293408) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 96767089967126) (lf 130307766132933) (lf 130307766132933)) (lf 3195173))) (node (node (node (lf 1187973) (lf 3473755) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 9371981916323250487348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 1022435876628267088) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 747687702123823140) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 123154362794030) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901705) (lf 122055186694156) (lf 8120901705) (lf 8120901705)) (node (lf 2007267) (lf 14496235576) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 1144037459715145824) (lf 10403094669) (lf 10403094669)) (node (lf 125907840344261) (lf 1022425976594284558) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612375) (lf 87970862596116) (lf 140202699612375) (lf 140202699612375)) (lf 2056411)) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301387) (lf 1022413883442593828) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777063) (lf 8117504223624242528278) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1008923970718318638) (lf 7046766629) (lf 7046766629)) (node (lf 14027415751) (lf 124806381404208) (lf 14027415751) (lf 14027415751)) (node (lf 108807751488355205487591464) (lf 107762474844186) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 1144040757645852726) (lf 11879686313) (lf 11879686313)) (node (lf 6241853509) (lf 16846143582) (lf 6241853509) (lf 6241853509)) (node (lf 7584211047) (lf 7010555472807673069606) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 1089590) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 125359358771296) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398278171) (lf 8191048001141289992206) (lf 51133398278171) (lf 51133398278171)) (node (lf 958517) (lf 127556100358206) (lf 958517) (lf 958517))) (node (node (lf 6375563287) (lf 16107044871) (lf 6375563287) (lf 6375563287)) (node (lf 4899528773) (lf 15234924564) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212113) (lf 118757188632596) (lf 123710025212113) (lf 123710025212113)) (lf 3383707))) (node (node (node (lf 565253) (lf 3375437) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 1144046255204073518) (lf 3959775243) (lf 3959775243)) (node (lf 1071978771065159878) (lf 124809468690488) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 136905372803241) (lf 8191102054232423186464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 117661435084876) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 82472767504396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 120957419880486) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 1117004866834595916) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 136355548954736) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 8117360104038119899150) (lf 1810525) (lf 1810525)) (node (lf 113039213253971785714155574) (lf 8191345269503022563398) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 15100813465) (lf 6862999537914772619308) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 15234940950) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 8191075027137100775446) (lf 843875) (lf 843875)) (lf 3277077))) (node (node (node (lf 335877) (lf 3473751) (lf 335877) (lf 335877)) (node (lf 90673421184014633310388236) (lf 8265123228703135580212) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553901350691461164236816) (lf 16845881406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 614443) (lf 8191237162221244547104) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 1098977826827436180) (lf 8265123247394833252438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 9395732492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 8191345257408394657840) (lf 974965) (lf 974965))) (node (node (lf 6107389979) (lf 1035947770123173978) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 1022439170599796748) (lf 13356277955) (lf 13356277955)) (node (lf 8523620447) (lf 8191345238716696985614) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 127558247841886) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414891845003001860) (lf 8855401020266358947884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 124805307662368) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 10066788374) (lf 128108474179749) (lf 128108474179749)) (lf 3162407))) (node (node (node (lf 1253521) (lf 3375457) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 136351522422836) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 15235416144) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 8191147092427720228900) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 376839) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 139652339056726) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 81373390077966) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023651) (lf 15570108472) (lf 2023651) (lf 2023651))) (node (node (lf 14832378005) (lf 1117018059967332359) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878448541828) (lf 1044959917650018318) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 8117315071340380995604) (lf 1843297) (lf 1843297)) (lf 14093884496544902529086)) (node (node (lf 56628540203047) (lf 837768490630152238) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 1022431475628900388) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394278) (lf 8191345243114743496726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1008926169741606958) (lf 11342766245) (lf 11342766245)) (node (lf 16040730823) (lf 1022438073504071728) (lf 16040730823) (lf 16040730823)) (node (lf 128108608659657) (lf 8191345245313766752282) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476885643) (lf 3506539) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 17046683702) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711205956) (lf 6493893502061884063756) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7449927727) (lf 990883183661088806) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 139647037456438) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 136354475212896) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584816600607743361050) (lf 720654009731645454) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136355885383860) (lf 8560226106682844512324) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 4228046863) (lf 16644087928) (lf 4228046863) (lf 4228046863)) (node (lf 5436416069) (lf 1022408384944848918) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 127553281785876) (lf 123710025113761) (lf 123710025113761)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1035926877187260468) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065127054) (lf 2056248) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9150634525732254580904) (lf 87964957212704) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 8486529206778466173004) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 87970325725196) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 999895880608186416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 981902375571374166) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 1022399588180606988) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 9529917454) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 8560262142076933308496) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422855203) (lf 8486313016404165951532) (lf 3422855203) (lf 3422855203)) (node (lf 8560262142083443769540) (lf 1022413882771505178) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859779) (lf 90170020102166) (lf 1859779) (lf 1859779)) (lf 3211543))) (node (node (node (lf 598041) (lf 3211609) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 8486529193584326639668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 16845930564) (lf 14027432081) (lf 14027432081)) (node (lf 2056429) (lf 8560181050895361425440) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 9371927891819419615318) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 8560172032700990390284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 127555160834096) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 1026943869269082208) (lf 12550627467) (lf 12550627467)) (node (lf 14161633475) (lf 1022398488803180558) (lf 14161633475) (lf 14161633475)) (node (lf 8523604055) (lf 127552879132686) (lf 8523604055) (lf 8523604055)) (lf 1121531563521933528)) (node (node (lf 125906229436579) (lf 8855419034664868462636) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140421) (lf 1022435873407041568) (lf 51132727140421) (lf 51132727140421)) (node (lf 8707908163813707907236) (lf 7969849206241004863510) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 13690830902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 745555) (lf 1022439175700070488) (lf 745555) (lf 745555)) (node (lf 7584194605) (lf 11006312484) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 1116991671687872519) (lf 12013707411) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 9371954915616207143002) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043081) (lf 675618013189423118) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056403) (lf 13959299132) (lf 2056403) (lf 2056403))) (node (node (lf 120957017735316) (lf 15301640199) (lf 120957017735316) (lf 120957017735316)) (node (lf 12027736542807803314182) (lf 1022405086275698708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018337) (lf 96766955749396) (lf 53332690018337) (lf 53332690018337)) (lf 140204310257855)) (node (node (lf 92370185240710) (lf 12080021550) (lf 92370185240710) (lf 92370185240710)) (node (lf 121510062301325) (lf 1044959919126413348) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841)) (lf 3424567))))) (node (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 442414) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 1022425978204897318) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454243881) (lf 87971265249306) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812045835) (lf 3506533) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 14630469686) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1022439175968505948) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 107763145932836) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 112159246352438) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 9371981937213971415130) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008925627905540248) (lf 8117243010447808053262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 14764703804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214813711) (lf 15436128358) (lf 2214813711) (lf 2214813711)) (node (lf 127008023060679) (lf 124804502355988) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 990873288056471572) (lf 53332287299617) (lf 53332287299617)) (lf 1148555359906676926))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 15033172014) (lf 15637815465) (lf 15637815465)) (node (lf 14966939847) (lf 16845766704) (lf 14966939847) (lf 14966939847)) (node (lf 136904835915945) (lf 738678303577374752) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 7969849215037097885734) (lf 17114718439) (lf 17114718439))) (node (node (lf 83573018345606) (lf 12483354682) (lf 83573018345606) (lf 83573018345606)) (node (lf 173726931304492) (lf 136354743648356) (lf 173726931304492) (lf 173726931304492)) (node (lf 122610245066907) (lf 87970459942926) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147447) (lf 120959433146436) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830161) (lf 17046683655) (lf 6509830161) (lf 6509830161)) (node (lf 7047159881) (lf 972859989528608790) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764496) (lf 8191048005539336503318) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260685))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 8264979113515059462196) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395921) (lf 124809468690492) (lf 53331750395921) (lf 53331750395921)) (node (lf 893003) (lf 1044923081459957792) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 9150621000632472748108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 7231916387398939181068) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506789224625) (lf 11811651632) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 1556656) (lf 1022413881831981068) (lf 1556656) (lf 1556656)) (node (lf 123160135155916) (lf 104463134605326) (lf 123160135155916) (lf 123160135155916)) (node (lf 66528305946681) (lf 127557308317776) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013854883) (lf 1144008871808253996) (lf 12013854883) (lf 12013854883)) (node (lf 1679563) (lf 1044959918455324698) (lf 1679563) (lf 1679563)) (node (lf 107598678076773038304280644) (lf 91269531746326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553))) (node (node (node (lf 1253511) (lf 3359067) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 8855473082258443518004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 1044959921408114758) (lf 16174948497) (lf 16174948497)) (node (lf 1958091) (lf 120957017227296) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 112159246352430) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 125358687682646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 8191345237617185357836) (lf 6510288969) (lf 6510288969)) (node (lf 111830139851395718072385586) (lf 13153894456) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 15033475168) (lf 10805797013) (lf 10805797013)) (node (lf 6778626117) (lf 1022408384407977998) (lf 6778626117) (lf 6778626117)) (node (lf 140202833862871) (lf 720657307998093332) (lf 140202833862871) (lf 140202833862871)) (lf 1007707)) (node (node (lf 6641602578041397330052) (lf 125355869110316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 16845635616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798918) (lf 8117459187627968741398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1008918473160097838) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 1044959919260631078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500738633) (lf 10335223834) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3457383) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 15301640246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 16846127196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906480301) (lf 122056797306916) (lf 15906480301) (lf 15906480301))) (node (node (lf 3556941843) (lf 131950455947318) (lf 3556941843) (lf 3556941843)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 7231817309306648477710) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131061) (lf 118760007204926) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612431) (lf 1144040758250029158) (lf 6375612431) (lf 6375612431)) (node (lf 15503909063) (lf 990873288526495764) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738332016672) (lf 107762072190996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3416479))) (node (node (node (lf 106501) (lf 3227975) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 1080990361923141678) (lf 3020251171) (lf 3020251171)) (node (lf 14966907023) (lf 124808529051704) (lf 14966907023) (lf 14966907023)) (node (lf 136904835899593) (lf 90170691190816) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11610988683) (lf 3391859) (lf 11610988683) (lf 11610988683)) (node (lf 12148170915) (lf 136351925076026) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 6051207673089068548108) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 118758396592166) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 1026932871938015239) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 7305658328797149446158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798679) (lf 114362497499206) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319057) (lf 11543101484) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 1022439171270885398) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976446263456) (lf 7231844335302459260950) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178773))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 8855355988668131672116) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632368042000) (lf 972881979761164350) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 909355) (lf 8191210140623480274976) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 99517749035156) (lf 9372026965513663807564) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804653068439) (lf 990868890009927692) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919390896) (lf 114361021104176) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942553) (lf 14362001415) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 114358739402766) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466033208) (lf 127557845188696) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894341157) (lf 8855355984270085161004) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 1022408385615937568) (lf 1663171) (lf 1663171)) (node (lf 130307766132901) (lf 972859988790149142) (lf 130307766132901) (lf 130307766132901)) (lf 3227941))) (node (node (node (lf 1253509) (lf 3490139) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 9150666023434607001652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1022438075651555408) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 7231871364596804927524) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 131950455947310) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9371981935014948159574) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901657) (lf 127552744914956) (lf 8120901657) (lf 8120901657)) (node (lf 2007251) (lf 999920069864292408) (lf 2007251) (lf 2007251))) (node (node (lf 14832328853) (lf 1035953267547095140) (lf 14832328853) (lf 14832328853)) (node (lf 918844288368394372) (lf 1022431474152505358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587355) (lf 6125057704176870785044) (lf 17114587355) (lf 17114587355)) (lf 2056379)) (node (node (lf 8412526040113757855876) (lf 136350985551916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724082829) (lf 124805576065060) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 114359276273686) (lf 128108608413863) (lf 128108608413863)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1080981565829988398) (lf 3825606697) (lf 3825606697)) (node (lf 14966989003) (lf 1022424879364341808) (lf 14966989003) (lf 14966989003)) (node (lf 108807751488355205353373736) (lf 114359544709146) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 16107044918) (lf 11879686289) (lf 11879686289)) (node (lf 6241853461) (lf 15571116136) (lf 6241853461) (lf 6241853461)) (node (lf 8523751535) (lf 8191147093527231856678) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925139) (lf 442375) (lf 12147925139) (lf 12147925139)) (node (lf 105015911211163) (lf 8855473106447699329120) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 84671925010446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114405) (lf 8117459212916736180292) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228079631) (lf 16107233392) (lf 4228079631) (lf 4228079631)) (node (lf 5436416071) (lf 16845537300) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212065) (lf 8191345242015231868948) (lf 123710025212065) (lf 123710025212065)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3457357) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 16643981358) (lf 11611234467) (lf 11611234467)) (node (lf 999913480043151502) (lf 127558583386168) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150666052579048063176) (lf 8560036935707285307424) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 837768498751226002) (lf 8265123241897275113548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038389123694614) (lf 84671790792716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488242360368) (lf 122056931524646) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 13691297868) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (node (lf 6510321755) (lf 96766553096206) (lf 6510321755) (lf 6510321755)) (node (lf 17114800375) (lf 120959567364166) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 7896017206044386557996) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 16845553686) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 87970996813846) (lf 811075) (lf 811075)) (lf 3293461))) (node (node (node (lf 204817) (lf 3490135) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 8486484157588052852788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 990899676805562436) (lf 14027432137) (lf 14027432137)) (node (lf 109412288176133264657432618) (lf 8560172043696106668064) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 8486484176279750525014) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 104463000387596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 8560280138883256778800) (lf 958547) (lf 958547))) (node (node (lf 50031738707979) (lf 1080983766396960858) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 8560280120191559106574) (lf 69825364451415) (lf 69825364451415)) (lf 1121531563521933528)) (node (node (lf 88255274414894044227608580) (lf 117659287601196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504331) (lf 1022424878290599968) (lf 14698504331) (lf 14698504331)) (node (lf 134705543946405) (lf 990874387568099350) (lf 134705543946405) (lf 134705543946405)) (lf 3260711))) (node (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 25841409253391) (lf 9372062981116543303732) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609772716176) (lf 16846028880) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 1105966) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119897) (lf 8412724223781565628506) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 5682272792713718054926) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023635) (lf 12751192124) (lf 2023635) (lf 2023635))) (node (node (lf 14832377997) (lf 1117018060974129252) (lf 14832377997) (lf 14832377997)) (node (lf 1026932878649892996) (lf 15234875406) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690051161) (lf 91269397528596) (lf 53332690051161) (lf 53332690051161)) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 981883680853491758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 1022435873675477028) (lf 130306155323589) (lf 130306155323589)) (node (lf 8781695141208057757862) (lf 120956346138646) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1080983764853276718) (lf 11879653543) (lf 11879653543)) (node (lf 14027382927) (lf 1022439173015715888) (lf 14027382927) (lf 14027382927)) (node (lf 128108608659625) (lf 120956614574106) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 112162668904506) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711205908) (lf 639588116927201292) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8523735087) (lf 1044926379994841126) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838675991) (lf 1026922978548154426) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 139653010145376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825607806998102042) (lf 7231844330904412749838) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 6375530511) (lf 16643981319) (lf 6375530511) (lf 6375530511)) (node (lf 5973286981) (lf 1022413882503069718) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 5903651740395191353366) (lf 123709890961617) (lf 123709890961617)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 1080962874132054068) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770662473870) (lf 124807723647036) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9150666052579047833768) (lf 882793492458700832) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 8855464088253328293964) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 738667308729532428) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507191877809) (lf 1044931877552980016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825475609) (lf 1008923973335646294) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 1022401787203895308) (lf 17114325179) (lf 17114325179)) (node (lf 123709890977997) (lf 990869989521588238) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114783959) (lf 118761215164496) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 98967589650476) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 124804905009178) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 7305658333195195957270) (lf 1859747) (lf 1859747)) (lf 3227927))) (node (node (node (lf 598057) (lf 3227993) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 1022431477910601798) (lf 15101206729) (lf 15101206729)) (node (lf 1941707) (lf 108862389141536) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 11543830572) (lf 11879456911) (lf 11879456911)) (node (lf 65425170178103) (lf 8486511197877514797142) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 120952453562424) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 1026943867054456839) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 8191029990041315360788) (lf 123710025195735) (lf 123710025195735)) (lf 136905708339416)) (node (node (lf 99517413531813) (lf 119858310889516) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 1022438072430329888) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003056068993060733092) (lf 8191210135125922136086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325))) (node (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 981902372551442486) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 680003) (lf 1044959922616074328) (lf 680003) (lf 680003)) (node (lf 7315693645) (lf 990882084149493796) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 8486529214475047567450) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043033) (lf 675618013457858574) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056371) (lf 999917870841004092) (lf 2056371) (lf 2056371))) (node (node (lf 120957017735308) (lf 15301927012) (lf 120957017735308) (lf 120957017735308)) (node (lf 98531217821732469624815622) (lf 1022407285298987028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 972858889278521364) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 1035920284480454790) (lf 1144013269854748718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 15235055652) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243941) (lf 7231844337501482516506) (lf 62129454243941) (lf 62129454243941)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p33780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bee82980608de71bac3798a6320b618d433287b10d9e247c831907b0c42170437f86fb0ce21d0c63b8be701ae41f414f808109fe05240a68b9700623174635839705a60a640f7907f1f36072262ecb970062035c1c8802b06aa31741ce907f976e010c61e813f03fe304c170820d1f8141f637586f30eb541ee82f875a8f77231c3dd50798a0602027d2c8cb115e1b9a613cbb705c2304a3d8c91f20b6298c37986eb184e1d6a3d1c8c90f610a4e3d18fa5052541de03080a520eb41843cc50738f9206a2613c4670d8e18d423185c10eda116c1bb854718ba309c6478081029a126c5cb4c27809201340258c3d184e2edc5bc8c1305c209d44715071a0e214dc29d8abaa0e32bec29e8ab8a0df0524093506d872210fa23ac4750101417653d905d153941ae3948731153941a615382ab14811ff646087fca0cf1c4c458c8c111621b9a42fc8b710bd1eb646387aca0cb1ca434d843b087215241bc877b1fe2179a831c66f0cca416241ec83d20c323243d1505f829e03a4040505d8666281a82cc049009e10e248fc6f30dd6247c82ac6290eb1298e37986650dd618cc36483b70ead24860758080923f417437986eb0eb218d43198c3d189a247c53183210582279c82f8b96923f19943b78921123e415482c808094c71bfc33286eb14c60b4c01c897f0102413c82c505f8ce20a641a6817304d9417637f86f30dd6416c3148c4d0eb630f40a682d3172e0b04531505b8de61bac3ac505988ce1b3a82bc845093d4156490891f209d074e03081d30f9a1e62829c79b116e20fa14dc29b01011f3e45b87cea0a30384040504f853e0a74040504d856a0acc7fa504b8ece0aac0aa8f810a32205e40b882310e141263b5873d0d4e1e0a7c4c769065e21ea433cf8910cd40ce399903286330c643c148539182214a823c0ed010141164118816a0871ffc447c8a9111d3f363b4832f1f9941061c785f2a07f120c2a58516a07b1da40aa854f0a3540ee43a858ca07305847b650378e521a6c3b950358cd61c04298503382420baa818c45b087140be1e38408a05b0ed40404f598ede3d5c18f8f5905660ad47fc479d8f3a01827abc76f0ce608f411f8f56a0571f24403c8b7100d202e439880aa053120c25a50278bde18f2812c6870d910c6637c8318a0471a5c3b950219136195a80fc6a30f01407634483d12015406e39f87809fef1dbc38282b3056a3fdc299501988b216a2804d00910a540563479014a02f08e480ac0b904d9404e46788668ef31d943bc50118ede08fc0b1831ea01f1a94364500d8d461e1a43dc72d0eed1e463c8887a9f7f01847df83008a130404096450589c212d226dc50500fa142226ac4db0dee13523bac69f0eca1cb419c8774a0171a9433a50099182234a803c3d3079e00b2802c38f087e10d407080c2a0071d94394869b0ee917ae2da85eaa00316ec354838f0e8217ea7ffc3c71fd13ff6110821d0bb522562dd85bf03fd1e563ca88950cad3d6e32b827d112e232c3f1486f90de3d6c7cb4ffb8f2221ba434c8cb10d13fe61eb8ff787aa00b27fac3cd079200b27f9c7730f1f1e3c4344ff19fb2234a7f7c5bd0b7e00b241bc8a9106d3fb67ae88a09fd719f47eb86b30fc2233c4504fe98d1e3ea27f3c121096d3f9623e853b0a2d3f8e34b8fe18eca1dd27efc0bd08713f762dc868d1f511fa614486b48f271e4c3f44fdb8bd21f947ecc8c111193f5e116828904f93f56334866506313d867b086569fa71dec7e2827c9fa3195c43688a911353f3e05c826e9f9b0aac1854fcb84660aac1884fc988f612ca3b9c7650ee53f1e43388cf10691f9e45487e69f8b1f9c45488d49f8703e408d4fc185fe01847dfc8090f3b227c3ce45ed809a17b40ff42d9807608740df81ea859f0b3c37882d89f7b013410f81fc9f7703fc07e870680ab016402a808701493ee615683189f6f1be438284d29f6b12e426087069f670424293848e9f4717bc1d78fa29f6306fc0f481e70e360b4a7d7c1bf03d13eb67d486750eda059272ec21f043a09a272bc68b0d0e18ea729ce531cba0e5472b4e5387360e847294fab884e3eac1c8841b06aa10227d5c3a9075610227d4c76f047219d271bc6a91c5b0f1c33a4e259c4a38dc1048e2c9c4b083c10a8e249f4701347d14fa7842e0be2000c0090002084c0e84fa591921faa7d1c20100560e427d0c04f075e02027cfce6b0d5e39823e6c8c90f993e7610e804d037e08027cdc04d043e080a415c8c710553e6623480809f2f1d94396833b0ef53e561dc80809f2722c446088109eef1db42b08f769f2301d42834f8f88f61384259480d919e20327c6c76505561cb41888f730ee93e2e7bf85889f13233c43a478f8f1e234231cc6390a653db63b78f6c9ee316cc38986811ee13e1e15682d69f0b13842c44f838b7217627c0c15506213dfe7ae88749efb0dac0164f7b8356077c0404f798eda12142b58f7787a214aa7bac76d090a15ac1e885329ee72344407c8cb101d3dc60e785ca9edf1dbc18c4f6d84720c727b3c15504663d9c28c4f6b89d23da6177874e9ecf1b941884f658eca1ddc468878f10d20f043418f630dc2145a7b1c7650d3e08b43ba865711a23d8646588969ebf0d541d4871706e53d7646788cc9eb71e4446b4f598a621c1418f4f578a6218e6245848d005918de31b807f0c71) (ReplayFast.packedGroup 6 0x1ec2457c689115d22b639d908491531d9c81f48a78d323f5a44fc68f1f9d22761958fca90f71d9443d48898ece3f92440c4b91f650c363b4830c8b8f16cc2e341138062044a2f3c5b50bcd075601981d483a300cc0e84369806a0da2054c02f015102ae01780aa814b00bc05240a7805e029a056c02f0159048e02181228183010406041f9808a07e20fbc04503ed075e01981d686fb011c1be437f808e0dfa1bdc04706f50e0602383808eef1d943bb45e98b6a17a2423c8cb108d21f646588808f3f233c3cf484f919e2222420c8cf109d1fe646787f88faf227c3eb47d1913e1f423d3c89f0f4d1fbe44f87ee9063227c420482f913e20c2007c8b7001d209e45b88268f7f22dc3df47b3916e1eca411c8b7105d2006411880086a721f41a9485790fa215a426c87d109920e643e88388f8b21f43e2489391524082441c8a9114d21ce46088be8feb23043fa484991822122414c8c111052086410882890cb208443248439042210a419c82110651cd64398734904b21cc449481f90e6207a3f8c8730fe11f6643987d88fa721cc3e94819919220623c5c8c70f151f5646387d48e6b22e439a46e7916a1b9a3d0c8b30dcd1e7e45686e68caf227432b4353904a0d4a030c7a100c11e663cf80608f2f1e64030478d8f2e0182007c78d001d42f61b3867f0e220fa4051826f2177072c2e5430b8ed20c2a188c76906210c3e3b4830e8ef71d943bd451b8ece146a28fc7670a3d145e3b385168a331d9c28c451d8ece14722e4c5b30b91172e2d985caa11316f4844506f809641ba3fbc76b0fed298e3b58a62913716ec44d4dff88b637fa841c6872105405e3479016a01b1dac806501f8ed6407a80dc76b203517b610f85ec9ffb16e47fe4fc380723f0a284c04b0a113ee63b78fb89f5f08747d74fa384423e8a0fec04d03f908060268200840b01341024391809e0e423c2c76b0f091e0e3b587828f0f1dac3c347818ed61e023c4c76b0f11080e026820283d300ec0f4452f8eda14ba296c76d0a5914ce3b685328a571db429545318eda14c20e4c5bf03910d7e2de835e8bf716ec2fd4129809604a2096c04b025904ae025812a8187012406140bb806e02ea08dc0390235049e02581268bb716e42ed45df8b72177a2fcc5bb0bf117de2dd85f68beb16ec2fa45f38b7617ca0f3c03b03cd07be01d81ee83d700ec0f541ed807607b21b8c03d06e10dbe01e836e86eb00f41ba4373807a0dca1bbc03d06ed0c6e3b7831a863b1dbc18e431f8ede0c7a2eec5b90bb917862dc85e0803b00ec00e45d98d0a176281ac76d2069225602688949ebf00f47af50b9849e092c661478b8f16003a85bc1871a6d42d60618099013619d2859c06102261e8c3cc50b19c1638e40c38d309d573ae43578eaaa15f35740c38e22a15b13946f950ab872216f41ad8706a15319b411f823d0e0e429e2438489005942967268efd0b0e3c02851c66d0cd602847f750a1830605f404880baa13f1bb437a8756a13b1d9c3b48aa4a1371c5c3148756a13315542ad8afaa12f1d9c3b28b0ea0831cec35285bb0c42410284ac04f09a9424e34e87290ef5424639d84d70dde1d6a836c69f0d3628c23b0c02507a641b23afc75f0dd21d82847c75502a1423683c85b0a11712248425089875a0ecc1af50798a0241e2843c1490eb5421627f84d89bff1a941e3843a9b5f13fc26a401d80d200740f54d1f9a3e36bc0c88dfe9c07380c6d981911a45420e352845b0d9d42067ae887ea0ff16d434e873103ea17a283ec13b1f8141ee37784bd0eb539b60e781f51cd9416e2dd905a8fef1cdc53147df8fee22a43ef50759d06362c1618ee2a0c71a94231843ca0b7188439c889aa0a70a1c13e4fdb8d4a118c3674f878c4239be35086ca9adf155c3b94beb8ed208cc195830a915f0a64138488580721d8e01d82ce892700e401d8f8683ff0b1c44288a90fed018e3b186210072018c00a803b00e223cc0ff8fdb1fbe1d8c31089870d3a17f401e85d912f616cc01c803b0e26245439881f5054a2fac7378d6f0bd2222c46588af09261b9a7edc03900763f6c7efc2cf11fd3f6e01e85d912f6073c46e8299007600dc1384fc78cd21b3a7c9c7e710253e167c986e685071a7439881f51fb60a0a3f0c8cf0fc13a1e1048c0e98ef41d40304c5d80c241d40564a638d461e0a3b1c03d0bb225ec01d86a50d961b2422d893706ce3a1c01e85d912f61d8c38c88ff039e0a6446e491f8d4a118c36448cd8d4a1b2a44dc6a10be91d8e3b189a5111b1cdc3ac47638d4a1b24220846308b6259c49b87630e3e1ce439d8987129a1a6c2a88773119a233c43a853d1f091d8e01e85d912f61a94364844108c6116c3ab876300de01cc28347638ec624dc33f89670eca14f41b3888d12b20f047f288999f8e0f92446c03d0ad63ca23b1c55512cd17662dc87170c521762379c6f3006e00ec82d891f0ce22234363826b08b618842d9876d0ed61d8c3b789370cfe25644d28925130e23741e082310d36195c44d88a910da118c1e089670a9a3f9244bc8a9110922363798037007a416c31085fd123e1db43b587630cde19943b786cf081a0a1c2d98959134a24944c389370e521a6c14c867f0782237447982310666195c44c88971182232c44687e30f620a041bc8fde8f631a6c2f3479b916e1e6c03046ff88a6)) (q (ReplayFast.packedGroup 6 0x477e12f81e88a0b00f401b840c86330c642a085051635465e3bc8f7f0b19141654b919723be1cb45198af1236a048446988530a0947862fe875ea3bf15ac18c51dd8e7647728cbd197166d47763b782ad0e320c7c3368706a3b71bc418f51d9828e04aa3dec1130f461ef28ebc6a90ce947561529182a32f15bc8cb51c589c2471428251d3867e473a8e8c47b2325473e18d831d0df219a43c151cd8cfe40228e5c7a70f6947261e083e8907b1c843bb40a981a6115441e80a8a38f040409451c58b16210443a51c3854a0ba28d2c8711ff6411446b91a49f031a7c7c051c18d521d041c785f2a37f0eec32051bd839e1c4c2e451bb867621ea8dcc2a5116146de468880f117d46d619e8776a34b0cd43bc87770c9e1b7c188518f867a45a634f8778a1df0cc411988bea0530554187500986ce172a7eac2ad21523ee24c8c2ab065a463a18ccb0b22d22c2c18c8a971faa2cdc4c88545159a46944444991952e0c647ea8b3706761cb45858b1b13222a5c7ea8b370ece14d480490ef14e140263968997132646045198af10d3e04842708f97201240a28d9c6ab0f0d46c60fa9032a35f401c33a51ada1520c7a8d5c459078e44a63549128a3531c6c7c151158e2e44528d3c6510a2d467e23e8518a2a70cfc8a94fd5867e1e143c386f91fa9466e047802c86332a5c18c919723362c2c59b8af1233e46967fd91a391ae3e5c34f8a32a3431ce42fd519f890614d428b83c10a8a2b32884c717221128be34f8a2ea33b1ce4584519b8aca0c628ccc73b1611465e2b48318a32b1cdc58451938242464627184b4a31b138c24e4b098e321d6a574c7310e662ba24cac2ad063d0c6618c90970ae62a5c5858b3706761cb48c68991966a21ec46988d710e61e4458d8b0b1322265429a854707b213a4865870d16121d3a8c6ca97231a2cda8c7c8711ff6411446b88bf0c9e3e5a8c6c997132614d423e90ef14e24604556886f82aa232c28c864f10dd43be23e872d054a1c548c490ef0a2d462e0f285daa1df193432890ef1f2d4626396886b1ff622c446b864b1f2d461e7f8907ea087410c1734b0996121d2a8c2c28503220baa8c1c5b50e6222c28c0c76f0e761c6415690a905a605bc18f517f855a0c6a8bec23f063945b62fe85f4a2d70cb415581550622195481e4ddd82423772584c58b05e20bcc8b54af990361ecc0894319a2da0c6457c4b03855640ca57cd04916062be454b9177161213a450f833703ea3c3c754820322f701fc03d850ea2f307d475443198a6a2a5c18c916714650c668b69049152e2c6c5568b2b14660cdc0fa9177166a13a42b886ab09b60c6411e82051d4d45de39b91758d561e0a8b6d16d161545ce42b84b4a2e30484399850588f614128b7c121205145b619f91698a6a45a454b516b834e0e9437d516994662ab48b3c23322cb11f446551638e320b4a8b0c67304d9457e090873309c240a28aec1210e6640a28adc1490255456624191578466232a8aac6e90de23f543c151538e7e1e128a8c7911189453e03a8476a29b0ab4169514b87a214aa8a4c147024d451e3d18796a28b07948a1c68d0bc1450603a850ea27f1a2c1b9513d8796448a89dc161226544e63a7913790e6204289ac2391edd44ce1e585430a6144c615687068df71bec228512f9ff6235c3bb512d84723ee2895c1d904d143161e590c4a22b1ce488a5129871e10d2893c35906dd449639e86a70f01448e34780b9081d4486151911f8e2a22c288ed0090969446e7ae85170c9a1dca88cc3670cfe1c4423d849d1096211444b88410b8e12cc88bc5fd06f217ca88ac61b220d444e7fd8518a223058418f51078be617e432c8ffd220e07f2887c5fd09be1d2a886c1c303cd442e0b08f58a2131ce430d8758a20f06fc2ed510583e20de42fd51038cfe1384388847b0a7a0d9c24e83e5220320dc425485790ae1b9a87fc70b0906138c83d50fd8d4e1cf41d690fb877617ca87cc22103f943de0d985ae9043208403050f5919e10e2427c84f117543ce7318e5f095e36da878c1b30b6143be7d288d0a0f70d9c83d50ed812e030a875c4e30e9d43a6274874ea1cf1c2c300874ca1cb08e418f50e390e621aa3f8c7f10f3143867358e630e92392286fc7990fe20a4286ec6011f6719fc7d9507b8a7641ec44450db8a8a16c286cc54308111eee09187bb0f193fae39d807b09fe1d7c7f5875aa1af11641e38434a1ab1cdc3c048a98a720f0445450c78a72431a869c5c721a31274867c84d110d42fe1e890bea19b23444348888a19713a429b8588a19312fc28650c78782145a862c53f0a55430e39b90c18d5615a43c050bf8a8214aa85ac73f0ae23f2a849c22303dd422e113863aa10b0a5c14a8080a0f71274424886aa0cb00a4093504b8202049a81fc70d204313a43a5448989aa134c2448126a00b157c242852a9fd71c5c31d4fe584660c427ebc2270c7d3f4e39b8fca886f199c21b4f339d5e17947994fcf86aa0e427e5c6ab0f013ece1b385c69f63138c3a54889878222227d5c76520c93e36354900498bb00bc62e4f818eca3f4a7b3c3311ecd233e02490b48ec300643b048cb865a412a464c2891fd518e63b68638918f00ec7d842838b6a0a0a18cc76b063123060278faa917f1da47c048b9865e3e3245bc765212522d6092908a91671bdc83d47b18b6a) (ReplayFast.packedGroup 6 0x493c5ee8be10af62f6a927d24f18da15f4638524f8b0e15fc63e4b17971a161c5c54b138cf2493a537c5ff14dd2c465898b110c122c5a589c6010c062c4a978c80d0fe52f5e2e28bd6a5df1bd438084d90836135a976cc9719061d2461d52eba5d6161c2c28c7aa5d731bc2c18c6ca5d3195428e52e7844a07aa869c67f06ce434a972cc5b0932320a971c54b09061462970c5b90b7a0dca96fc8250f314b762dd85bd097e0e4296dcc8318ea161c5f2522987ea462e1d88370a04f0b845cd4fa381ce48a23f8c7f1051d319631986c8975f319463e84af175d25d62dc85bb12bf01f403d863a8be3057c0ad802c8baf1a5c3908fe08ba31c6c8c542cd80860b3468544cb8d1a3e0a1c3c3ad0a150b3626580471a9617c42628d53070e0b3467a895f1a923d7c1aa88fd0e3617442eb8d5c92bf0b3467a80471a9617c426284991aa50b361c380471a9617c42628d53099601146988fc3059a1c6438d8d2d1a7a23f46a4895f1aba0884813495f8e9217144ba48fd86aa0dca1c3c0471a9617c42628d53099a356c26580451a620e1c1d783ab07523e746ae8d4f1a9234b42bd85c50932125467a8d591f8605d438d85af12bd17c62f8807d025517c62f88d53008e352c0228d311f46357409684cb005203e467a92db0bae1c6c1b988fa8baf132c69e874911fa12641618d491a5a175c1b952db808e352c7af88fb893235222f8c0471a9601146988fa31aba132c0a483ad0252142c07c87191ebe1c5c67a8d491a7a0b6469682c30b8a23ea265c0451a62011c6a58b7916ee132c0a484c5075a04a401492450be20e424a0c3d10875132e0228d31008e352c5bc8b771282132c2688707248a071c96d820100f6049a96dc047071e352a4a0c0451a62011c6a589410be22ddc5bc9245025925066a980451a62011c6a58fcf1a924b6c7ce8fa31a5a177c6ae85c51282138c4ba52db9f461d7a2f7c5ef0be21d5a7e1c1451f854b660df81e6a5af087c11385f8a3e3120c8f852d5856608f47b752d38bf643e42f952d18bc208947c152cf8d160dac2f052cd8d1e09ba92fc70b24bd3a0639b92b099a7334c740824d1d894b2e07280ed08194b260b085431eb1494e274872124a6162a963c0dd21d94b1636286bf0ce93fde3828ff6a58719cc11e823f0c714b062d781b5036e4b04319875ea583020431a875ea4ff0d9c93f52bf85321b2a95ec3c708b644a292ad25511754aee1e5852aa5731a8431086c8a56f4adc3af85010a061b4e82786d18da6196436852b78b321d7a95ac68708da1b22959c14702514ac619f8782a55f0e3c8e092a709ba17ec8378221255b009c0fe52aba5221ac27fbc53307ae3fda954c48509a54a9e1c7874109a535be3958d6ea54b149c7ac50738f3641ca951c68d04d94a86304874a9c6f16ec71b529f86c2171a94ed04511b23f8294dd25d0b914a662af90c48fd7034414780a520c21faa94bd25d0e954a561b090d2a5271d34948c87311494a3e30c86a10d914a36351901aa5171d2424e5289a3ca3f82943c56922494a16893836f06aa134a941c89710d94a0693e83e8a4ff171c1f2927d9072221a93dc5630f0149e611281eea4ef0ed41bb5275854a1e7a939c3b506e149c630d875ca4df05540908da88daf214c43c85888dab1b5436b870910a612d426f875aa4db08c4185526b837e07f2927c6970e4218249278fe0a4d3116481752678df20b4292bd25711a949962af84d2a4c721f445151f3a3e6234a930c6090b9249743a6525f8c12171a92ec87d1179496e158811705a54966138826d03b208ec016525791061aca92acf5d0ee5494e7bf8772a4a33fb43b950bb86c242ea8c5c68d23153f563b78fd4a49f3fb43584891a0fe07d4448880105d50416082906ea49b278c29b89dea49718d40318080a49311dc070843e820b040c0828ff18eaa1d4c3834125804e00840928ff0a48f0b0c0e85245820a040c38352438f4a208c1bd5241804e452291fc6590cce1032209c63b23421902205c4130cbe102a1f9c40707e619d291ec2b3047a0c7a91dc11305f2202c3db52398d1a176a91bc83f089d38b61b9836f0d1638b291ac5cd07ee0dc2360c6610ce6103a35dc6c10d7619d2919c6850c7910f638d85e0886f10dc21e52318d4e1e22917c5871e9948b60768476a45701d42864f339e663d3a914c3fd08ed0ffe1ff8476a44f150c89e46058cb2199c20741d3806618142ff81d2a44b0e6c3cd5223824247646f952218cbe19cc13443ff87de0ffc33a521f828a03e4093521d842600cc02181350f39486e1e3840ea4330ddc1b785070a16007c3189078a42f223c3d051f781b647da90ac5d506e5041e0838706a427167c28352118ba607aa3e9c5d50c81017e02e805b00be07443e987b70f52483e0898007014948363e987a8a4171e940525209838207a2903c3f506dd4816082812ca4071f4c3db520186aa3f3c30d83728183021406051ff9fc23dcc18551fd844607aa8ebd00723ad40b601e902ca3f70e8c2c380d70dfd47e62ea8376a3ef023c05d51f5878e151489151f390e61d328f8c72509ca152c25951ef8e4e1c9454251ed8f3e22ea8f5c3a318e5302e6308c0b0bca31fa53bc70d0e2a29da7f8d0a709ad1ec639490031fe21ec28f4c10b0059479e11982809f9f0ea47e751e590e6234a8f1c1bb03a1))) (q (q (ReplayFast.packedGroup 6 0x5026015835b27d1501e15690e49f3311bc7cc5405859e4884133816d0a610a1692b85d705160a3446a94050fce01140208284a80b175c46a889724be234c43992570c121c849fe874b0286481c4048fa6a8071a942b0843aa8031a249ffc23904d14ff630493fba3e6175a9fcd23d21ca07a292bc6970cf2175c3049256a08707d482193f78c0241fa8fac45923e94fd62a0910aa7e71c4c30493cca533121494c51fd8d1e4b348fe826ca5274a4c35953f18c124fba98fc6790bfe4c7c9f653ef86724f348f285d688eb11cc23a53ed8bfe41fa936c2a7064249b29f5c287068d4f3617787270e994d0e2da934287ff039c1ff41d38c0e074a925c633249548661d99218a3af16ec8eb51ad8ede46b27d5c5b51f554e3e1d4938e8157082405547d9841e1f62001c047000548ee09d923aa3f705048fd51938e66464a8c4c765231142a63b790a8a157013c8554f678ed23d9a7e6c72d1f994a961d393cc824b01bc09248918e622242290c5212549474639991d090df156c437507b8e2241ea7f5c07d1fd5232634c88c8918f087446353e98d4e4fa29e8c22727a124860258920a66704ec999437d87420df2923c213248d48061da92008633152418c50e78aaa46ea4c8c55b132116de39190e686a716dc1a953cf844a4f3a91ac3b9246937661dc8dd8a4230894908534b829e4d2a9cbc3cd272d4d3e0a2934e8fa708943e9533b876a4cea8f1c20923c5497e33c925ea62f196c98b528f8d0a4a3a060c0c70181477e11191de916b1cec45a529d843e080244ec769113922061ac8880a4d7087493542cd80820b3247ec3a911f948c61d992e0a28b1cf491846f38e36451232ec65d0de53ebe01d8fae9f9b0cbc94e8fcca7d31cf49694d3b8316063469d53b985624ee2826cff5209a056418f52cf8e6e407a11dc71b03ca227c967823b046e00b4158811705ad4f9e1e585430a5d4f9640b830ea7c70eec28753e186e2009405d53df8446079a9eecfa50ff60b9a9c1c36f27060dca9edc3b70a154f6603f807904be477c01180baa7af010c09b879aa7ab079c8d481e8a7a71c5c2ed53d18d86098415051f9876a47e29e7c5d503d54f3610d93cb82861e6a9e4c0df21d94f1e3348673087d4f168309384a78719643348268a783053c075902ca77f1cec26e410981ce04227cac2271f29027e04f809d0ce9105620a8674a77b03b411386c705414eee07584769bb31b1c7eb4cff9bb2063c67f53b9855e00b29dbc02b03d14ed635283c70d0e19d2490c14712414ece39f8a62a2631dbc89853b1a1ca3ea49d7c15d02b23fba9d6c6871bfe4eae06f88cea7531bbc37b875a9167135439d88b309a548ae03c922aa74f1a6414053a58b6a1a543ca53a38ad22a2a9d0c2ad22c54e7e310875ea73b076c0e4513fa27e103a9cdc4850ada14aa9ccc6e90df20b4a9cbc0b3047602829cac23311714e4e3ce886109e94e461b7935d06ae10d29c7c3551c594de60699378a71b41849aa538b8d0a176a084c3f90175041e0848106a7130f849c2c08527094e1e39d850ea70b031c05353838d16176a12ec25d0ce94e061a89350a6ff00d41ce879ca6fb0eb4040537b808e41ca9bcc087014e4dde3d593759086113a9b9c83300c14dc61ec80a6a6df021c9ac536d875a053c25f859b0a0d4dae3d280a707b20dba9b4c08701a631dc9ac53678f6e202c18053378b42053c287427187764cda133c2670cc209c29b2c82b06f54cde0a79336a6c70d441bd5361876a0dca9afc3af07214d761aa83a906dd4d6e1d98506a6b3034c1ef80a6a6af0f840535355810e029a9a9c73f0ae21e129a8c39706f54d3e07c8128a69b08947d0534b876e16942865225808e48929a4c013003602029a3c01100320202907d061241d4d161ab8370a6873e9444585eaa6831aa42fa533f88b2136a049c093012a19d299ec4c326714cee2ea8370a42b0ed490a52d9843a4b621bec3510bca0df299cc149238d4cde01b80e30101109620c84250ce94cd6342891ea41b10a4218867487df039c1f78095017502ae055920d23c54cce07982c302251f4e1da87d2a66305242618128a65f1e6440582f88fb301141cd85e50f321f640fc532d86e600a408d532b805607aa994c10120dd3e4603c8f90a64f0f442985325840220be01180c283ab08240dd81d4800720bc3ce800306f54c8e34384109f2b03b47ca5207806a0e7c3ce4b898762481a5c0cb810bca2e22990c4af17614c7e2e4887d11150bee09f82faa63b31fc2be8c90a637025c7f753199786161c5e053178cda4c5a614c58718612dfe5bf8bef18520b145c2531784de2e1c13653158d5e2f6a989cb7d027a2f72988c3df01a602b2987c2c10276044a980c7a710392b2e1db850e94c316ec530836715962b1e2ff8ac694c3182430083671589297e2dc85bb14bb2974530860314bd3a1e9808e8717f94c360a081391719397672e8200a617036c984c08f01854c1e01d803704dd4c163ce874910120c02981c08701492e1e2dc85bf23f929be0a6850e94d329bc5344b7fa6062e1c15f8b7ea6070b041618bf0a60308541078be8a5ff033c06b8b4ea5fb1e6c3cb87a5241f1e8c90752fb88060dd297cc7b502254bde639858718fd4bd6022804116cd4a4694886b2a5e74bcc610820b181d4bce10c820f18054b761d692dca49f) (ReplayFast.packedGroup 6 0x40a2a17c1e7285e50c2aa7d42f286e0202aa6c6ed0b723ebc168554b902221cc8758ae0aa93234c43d55479e023c2c3a48ee281c3038487655458cfe4022aa1c56d2519550639f8706887b50dc21e553f876210d2a9ec4850ada14caa9dc6730a610b5e01d803905ad54e62b78784aa6f054c7ba500986ce1c34414884920123ecc0e58749059e04342525535871e1d04a99c6a925a554c61c792d2aa5f43343bb552d8df21e22a3ec74123593d6e2da869d03ea3d6a871c55921d6438c44450bd906e225c2d9867f28fa42f27f9cff3111154ae0aa855b234a1462a94c55d15a9549e93b837707621b22a92cffb1111548e6cc8f4b09323c9aa90c1f50bd5547e45891a790d2469aa8ec45b0d99546e34f8fe0aa331a7c8f355178c12497c24a874a816f116c9da94f9081202dc47e90f4a907400ca4188d0aa2b350c0c78e4caa273c0477c84991b1527964f2855b13b554461d9850eaa1f02e40bf550da75a420aa85c687007a00dca77550982c245faa83c73f0ada1e12a82ce632a07354c0c58df2aa0315bc7e54dad94b636b454554ff8ada406aa7ecf091a86067c6ed54fb8c321b32a7cc68708b6486aa7bc4e31bb953d640b919ea9e723f4a78c0b70162030c21c54ef88b653b61e3840ca9d7116c1e39122a7630ab411c93b1113e076482654e987620ddaa73c15528e9539643494751575538ea378410a4eb1c9c93a54e18e4a47b47d854df87660dda691c1551a4553767da84daa86f00f401d85e0887b50dc21e486790ce2222a6dc0dd119d53662fe91c0a9af099c0bc82cea0f711f483d53f38d324fcaa6ac48d226551fe23d947ea32311ec8c854d3906e0f92a68c74b092a171a945cfb306ce4a2aa67c1f1113553367d894cba9821272234c40f08d21042a64c66b0e0d531e39d8719055a42a44ca4ff9855e3fe2a62c541294d14be1e8852ea71f4e3c21a54c3874a1e6a2e7c5cf0d2153062fe83611f0552fe39c85f2a9470d9ca5154bd8de21be43ae54bb8b5205f426f949ca97306446aa44918e96124492f54b7809a013c2fd54b582a61462a59c161280d52c60fa88a6a95f51d40c488888bd31a5430187230bd14aa639f92a8a95b03cc08954ab806200d42514827907e209c1b454a98e3646b2397c5b50e5d529e1e885610a5d5296388867b24c63ecaa51c4a32392528608680a302f5527ea0c85f4a93b043424f549b8d02171aa4cc117059d525e05c86c1202949f693e91c8a85716cca1546e7893a213437348c7918e0b3a8e4c53b23915256015836b28493ec63868fb0a1d71c34875549388f64632a41c70d290552461b3925e9f631c947d8548f80fa01ec320528186ce4a0492f548d8c121d2c46188971106497c35c836108821022867c70d06ce497c86784a2a91719e423e870d07820d9ca1f925f02a6221c41c884d07d2128c051810d03014f969f29474a913204428e94878ca222c2a11c5f5284617ea397c72f1161521608e84dca7e719e4304929127e545b63f3888304fa1acc0f8916ca60f151405c945d260d520e2da8723284d348e23e869904661da433d94751a461b6c3719478a9031a9c39e85f4a8ff138c24f547d8456224aa3dc0fb023551e63b4886b10e222c48228653062151de1d9836ea8eb14eca28545d835a0464a2e54738ed20554691c53b0782348a983c68f0cd21814966930703be3e62a38c5690f0951be32f867304dd50a6a148164a8db00ec01b8266a8d7059407d8182a8d302dc05880c2a8cf1a9c2fa546583e217d221ec43d28c2176a8c8c725232111a62348372a8c71bcc2e89461876a0dbaa2fc67b0cf22b0aa24c459243546e601481649fa3041c0b24e4b84ce05b41674dd386ce51326d9c53b289136b639391b89b574d742ee4d418e82226a69dc0e50175348e7e894509a3b34746d6819f1c95346e6918db3033e399267fccff031a062c6a04cfd99fa39146d5819f1a3533f669d8dd3031e33f2a2ec5450172060aa16cd351daa067c6e452c383ea50b27fbd2c31fee0c7a7bec71b1ef9516e59a9459964a180459554578c122cba202c6f70a650fc61f884050ce94f762da873103ea4f72a24c71106ce5124a28c47d28a1515639d84d6a8a7225c41b90bca4c319e4930545187821472a27c2e90ff222eaa26c6790c12498c92f543f8a7650fa931d2630d65512e3cf887ea8934a0c2e554478cb251163338408a8870d5c1ba544187660dcaa1fc7110cf2182423e83670782171c941851ca87b1a64359543b8e7217d2a1cc18301ca42827bec68b1f063df42ed543783ba00b29bad37500c143ae39290eaa1f7053408d438d809e0e3401643878a160e1c87d54358bfe2cca87ac6690cda19cc87a5433a6ba3e0c1d792d086bb0d742474fb79f6e41bc26e54318c7e176a968d2d10c7e3e0aa17d42500fe0ed40f385daa85b1c8c34a86030bd2213c3a6542ba84e22f2a14c025091d509e3b3847d1f493df60ee8f7ca84b178496881e6a8470ebc320542185321a24367541f84660aaca0ec1f50fff0b9c13e87e70ffd499e3749266a25708dc89553eba7d6495aa0dc8971106172412586b2a83317f4359541781320c7aa0ac12b028a0b4aa09c1210ab237ea7fcc70505623fe4299452da82217c4296852f091a0f5c016541189160f54295540f879602e4a06c68f0821502e016804f27d1)) (q (ReplayFast.packedGroup 6 0xbbc96192930ffe2c642fe81f128cd24ae2dc896712d215b439f84850eda1c6c38382af05623fe40a9889d10261f9c44788a72afa07c458c86ab12554516393870d0e861a8c5538a2729fe1da415584db15c211ec27181211902488c7318dab1f4a386c428818923a13f56aac8ae0989f0b5c1948aa713c62c7c6278ae11f0b556431cc55d10a65522245c5d103ca518c37983b50056122c1aa93e91fae0f56a6b9404802f12142e894630de60ed400b801f00560f54a7b86389b570aac0a98509113a2e9c7c24af79be62ade096850929a92956304941a942b08dc9e749db8a86543a4b2c6a10965257692d812c92570e342fd42d785ae2a2a289c70d28fd0b5e28982d7225a285452d82ef226a1be45318b1b0e1a24ac8a28b192586289a495c51305ae3db40ae912d142a296c17791350df2298c58d8ab702a60ad438192d50e1a289c49592c31631254e033811a92571a9c9f4842707163f747f4940b12ba24ac4a9943f12c90b5e2898ab715ee41c42a38a5505ae1c9c38689db063a0c6c33086f10df2278c5138afb16362aec52d82890cfa1a64a4582ef25262c5496185fd220e2c6257bca5505ae144c3a18af713b61a2c96a831d063619a411f86f10df20ad46d549db942a289c9a989da95ef295416b89e3144e2c5458d8a5b05124fca55bc513142a058418d86f92a7129562898a15276629548e94789a106116c9e4843885af144ca84917f02a61e245138513055a0b5c50a896913b61cfc7ea4a55944e276e19b8a548f13144c7dc8669142a1c9c374871b14c61e242a48b1b144e1a64a2689cd13b653944f188a3051252324edc69913b62bdcab68ab6a89b2c6c34c8afb08fa278c33e8289289a14d4ab8544d88fa1a6433e8289289a55c628c886d1106523635986091629513633986610e1a2c54a2684952919525603a82a09b5750dca4a8daaa9ef4d74ac19284a57b1a5ca504a0f941e156ca9750438532405a6eeca5b054a0bbc34f83390ece1c9c2d990431b5a2c6446992bd0ef5285658f8ddd142a11f43b3870d0e4e289c19c951b18a236b44694dab9b5652dc0164ddd9bba2852a67c47d0a220cec84c95710eed377628982ad06363ee411f86730cd24b54288872702b20cec4b489672132295401687772a5e429c46a8abb111e377458a836b284b0e241af4ddd944e4fdc1c48b190e824b4a6d5c68b286e50bca4a8069005929563a184db0a1253dc5704a1594aa2bec28992d52a1205847b6831d0636198433486730de21be4382942522764d749698b1f0e0a14c429a8f751429295657d851302c23dd452a4ad58c321a8434292d3113649ac6d54a2596320b9c2fe8741299d285637882a30e86136c39387652af22854512847b0b6a533252ac74309b6144c3869593212e2bf457b8ad52b1216cc2718ddd14aa0bbc93a88bb21d5377656a917f143a142419c8ddcab27144c0b0831b05462c7c3a184db0e4e1d9451395798672546c469957915c1546e19c951aa8030a64a0054cd89c61c34a6651079f064d748835537aa6e2272ac8c0a307cd563e390870d2b014dce9b99350ab0f0cbc155852b0a6215240a995870eed563624885d6ab1311f423d8ad4ab0b234c3bd556982924f8aaacc55d23a1144e5458513065a2a9a56fc5b50c065382289caa70a262b7caac51ef8d0a55a256fcadf163e313c4f1948315162c6480188d5111e562414c8346989f2a2c627900da9062c62627c69b2b092b7e80687690e1a4124a838adf15162c6457091ef08f63e944458c4f2b132c6c301907f144d56161189537117155e63869588a90712142b595851ee940361558a8a8a27144c5534c4f8e864ecc8068ae109b61524abc4adf8e86136c2da8c4f09c62b7a289ca8b0e4e563484e870d18a22beca1388d12b1e2c7ca418f890bae3f8458c8b1b0c9e4af428985471e21563e9a995598e862b8426d9558ab1b2a2c1558aa6a5d34ba4188558b9f12547c469864b11614af658f85490aae4af4570451388fa509c45888d110223e242898310a52f182494b925eab1311ec2718c4f1161437638690dcab0f3dcc18855858e820e3c9539583a6521372ac0c55b2af555fe1108202aafb07d42f4557b865a0aac3b4847d02aa51e428f86550ca23e1445f55798556138c23d87270e1a0cb48c98c4f10ad51e619682ab02aa51e26b7c72120451e3e3c78d6eaa3f1d9c3b988d32a3e2342a70c70d08f65382abbc5bb0c6e325aa60c87310921c3425294c10e9553363cf884511765332abac33d1fc155ce47e8408a5e30a9c11881cf061e4bc416451ff86661a7c11991fea0af1c3423d84e30f3e415aab8c78f0a3155be34f94a18ab63fca4e6c67d0cf62732940c8b110d6145a248c6090b661c843b2870d11aa234c44b8873092222c2867c67b078211f4a1f90cf2502054ca50556d86ce0a24a26556b901a21faa43c1550ed243bca3c8811290e147aab4c6190d95559e14c834aa34b1d9457d909908fa05548d287770a3e521c469556588fa54aaab1cf7902d63dd2ab0c5431ef1557e334826ca577150c95d555d8d0a3e0aaadc55d142955662718f0eaaaf0dac1af43d782be0f5c299510fa382443c95355558d1209b288bc5351ef117ae34d85eaa177104485d88ae89671c94271847b10a621cc25991171f61554e2a1940eaaa303cc91d5431901a) (q (ReplayFast.packedGroup 6 0x3dd4a274fe18d2e1ac2370c6e111ae1e4446a8fe111261a0c23d8f7513ad408633d89d09fc30efc299854909d21622254c70d09521db495487271f1240847f085430d1e0f2ca07913d07624b841b983592822561c11590bb884219d27f0c727255212a47c488d511a621cc155832f20423dac874888f0ed23f849118153201216cc9fb88b108f213a4ac6847b0e961d3c2fe90bb15922b3455a82991a8249ac1ea50bb8a7a5512804d1c31eea2b9a7f0ca2b2012284a7b5c72725523e2446988731ed53e261978fe11f12546c836855129062862810d2a90e4e234c43990bb204243a625489fd2446054c7ba948aa1770bbc954872711a621cc87450098cfe3da629e90088a2b520c56444a98e1a4aa41978727055612a4ac488d30ffa21cc28a8a212042296417793cd05ce1d3c2fe81f509ca53ac58245158e4e4aa4ac488d1101e21a47b4916a89533da428a92a9065e1c9c155876921762c0455c85b30cfe562451088d511a6223c3fe887311624fdc58293eb0e4e0bbc9e682e90e9e17f425494eba3822b6a9f5d00914b142eeaa592a89ed31454954857520e1192684c8f888a2b4aa4393958911a623444398869101e145485d8f690c9142ee28a872725525624468880f10d2234c43988d5111e02e419782ab0ed23da45808a210b664fdc274958d11622c143a58b0b08f617f44578adb24d635027b4d16b2551145639392a92b12234c43985152b1e19264ac895b047613a47b48a588c8b0f1c20845158a6a1c9c954958911a2203c469832f05561da485d86490c8a0c444588515160255e4a758b0aa17714d439392a92b12235444b88d10d1e02e419793eb160228842d995792a722c2c1df90baab133e24a8d854d14414fae407853529d60cbc1558771060643bc1a08a3327d628aaa7dc6a129f54a7e36684090bfa4a7a810c5d10bfa4082804c873201146be35291aeab070f4429955798bae234c4398b130b024a82ab8c04500860baaab6c4630b5d4aa618192a8aacf21a481ec3c10a7240f2aa5c54d1f122344434880f22d555263338410aa2f1c9c3869516aa731da434f82331125402627490090e9d54c638793ccaa3b1da4118867d1125545e15587690a6e153423e958aa5431c2c950550f8a3e195445f54458d0e11b41dd83b3288a4ad2866d0cd0ef51ffe3ff8f9caa170aac188889d046226baa84c12113ad53de0908adaa953118ca5454e589ca1622a6bc3a70f3553562ae8ada91b3411446c88151ff6120c2ab877b0c9a147aa67ca5322de2962a54c541295153162a690c6a9770e3c26e54a98ac216b2a46c06f023250e2974c53f25d1522e8e18a52a91310ac33a547f8cbe199c3654fd58a7e4314a3185ab0dde1c147ea546783660d22a32c1b32545518e2d593db0b59513e8e189d6a89b09641308674a87f06cc1a0834aa8670d041a3541b83660d32a05cfbd0699501607d90faa79f0a649e745f78d4217da9f9c1b30682559a9e7c6891fb54aa69548dd2a7671a8495a52178b6a485c83f53958a8a4ba623685aca55306cc3b892a386820d22949d1c315b547be2fe91ee8dcf16cc1b386e6a4471a7c9ca51efa3822c128d5c5652355470e19d8f84a34b52ec0bf84412b21313e39382ef054a313a8a2c23925454036a418b209ff30584a624fd5829a0b4a6eec5411ef1374e16b8a8a9b5b0bbc8e148c98c0607d446447f18e7e15b424294ff251a449433394332a7a560c954444988921fc258ac74128c9289635087410c3217ca31cc6a52a19122e3a0861911350b5e24582d7067e18e458f4a0f8e4e138c2ac916e8c73374c23e876709160b5c39383290e1a283c512896912ce18e45138b1b2a362354469888f2afa2c643a08ddd1b5a2c547ea8a5b29b24fba6d6c5b324ae36b4144940713c5377651387272a362354447957d1632234c43988970ede0b5c0a98317299e3dec58a868b1c6d283e507956f157528966e9847d0ece122c16b833f0e4e0ca438690432a163fe491e8639144e278ca8d88d511a61f9c44787fd10e6377458a900d14b636b417782a5279a16d4512500d845a1a7c4b48687055a265438d866928fa2c640fa907f04fa17f4143951c9bbb223c5138ddd27ee265458c86690e8254c27fcc76f062e05740ac89691fde4ed27eac2ad29513dee38695169ba72bec24582d7067e374c58f49538036254a6e9c1611eea18e26d5c2ab0ece0554a3c948925d110162b783d1080a54024edc10302591ffe35091ee89172a9c3ff848b0e4e1c3485a8afb15c227362ac957a92bb1a2414c86cb28420ee405c8471115e3dec1a647ff89162a9c155872705ae0ca438691a5163d122e39382d706521c343a187ff12ba45145538b1b144e1da415589cd09b62b8423d84e3024236ac91189db15762bdc58a848b14b60bbc627d44f21d52bde3868367252d27364ae91450ffe2c6c242856d25760f5c2b6873f0e1a2a9c55d8a27139a2c5400b8a5b05de4b0c80649cda92221fc40695368c732b8416b83290c723f524aec34105ad1ffe62791450ffe2a9a495c6e92a011ffe3ff8b1b0e86136c4f18a2715c20a2434c84e302422bdc55d8dd3162a25744958a5a92bb0b5c19482ef2a9649b2495c71b12ba37ca3ffc4850ada4aec1eb8b1b139a1cfc155872705ae0ca438689e3144e2aec11882890d32374c58a892b14b6) (ReplayFast.packedGroup 6 0x11fc00b83d502b52eae38d8acf89d21c347d290e882b71d0c00b815b09b60b5c56784e919012b3e3b482ab0e4e11fc00b815b05ae2bd4274870d11623e94a70905710f222f42fe810d0e9e0bbc5d58acf166e2b4c53c8b2915be111438d82cf05a62ccc2c894cd03ba1be40d18659281617d25d5c15b05ae13a43a1801709b611fc7a5854318ae2c3a0adc01708fe056c1eac47b15e9056e1ea81b302b6150400b847f0e4e2bd42718b3725562ca43f88c79294e4ce40908baa8fe3138c386847f0e4e0aac3b488b11f4a1e7c82b8811117a211408690eb093a0bbc1b08a790de627c40be823102a6187e19683108adb0aac196818506210f560ad8017156e150423f8af5024237da0adc70d08fe1c9c587847d1ed1005e30f91170c3e056c2b6928d0c3e056c2b680170e1a1c9ca7f91250cce4e6c2a082d709d20f543f884450cf6461439382ab14d628c4177832b0e9e22f445d88c5101e1fe43c8889d05d206542c447f18c3e056c2b684852576284c8d4851487ab1c9c5198a7105de1d3c45e880f2a6d005e30f815b0ada4a3400b815b0c3e53fc333939b0cb215b424287432576150416b83d50e361fc21eac61f02b615b424292bb09d21c9c1ea832b1ed63df459289e7119240327bec4e915ee4974a418b2a9ed72b345618f6b13a2517c144869925224a8200bc61f02b615b439f84850e1a1c9c94694ff2a0e449432c86690cce1a4c194939b2a7a054c2a082d709d20f5c95d8171002e09b41ea82870466227440988110fce21cc13e903f0e9e07d47b5954516413dae566843d8c122b0a1eaca3314562bdc509415b82b6445c30f415b82b610f416b84e907a910f692f861f0606157c0d985410b56137c9f9843c82b70c0c7b5946502b60b5a7b5c61f255212142af81b30a8216b4733852b1ea210640c78d5887ab0f5421ec70d08fe1c9c53c89f105de0cb489c926c87ab1c34274925f0c3e0a64a3683d508fe1c9c1558a7905de0cb43a78f6b11790f5623f89a882b7497c342871b286e16e430f84850eda11fc39382ab060626a41968f7d07aa1a941e8856b1eea19d41eb815b087a00ac12043d5853207941ea4f7d935244cc11d815302be056c4f88f7d046217f41889137207d3dae4078f6aa5530b5c30f847f0e4e4aa4594925d27994aa623f92a915a5503e30c85dca7d712546c7525d8c02437492e903ea253157c24283d11ef24a9c2cf9128a28301e48a052938a7a2b4a92fd2a90c3e497c16b929308fe1c9c569867b088a46149e6d48316654aae57b8ad2a553558430f529388fe2cda92fcddd0c3d488e0ed9220a30b1a543019184a3db1a5435851b7865627fa7c6cf8d0cbe17828d4c7270c0655f4427c84f207d469605c82668c3f42d430f50198e1a1c9c155876916162c1480c8a20a30b4aac81f50198c06485a30fc47f0c3e2c3c8c282d70e1a1c9c23e9018a30b11f4386847f0e4e0aac8c2853b15a606cc9ca8a3b0a920caca43518588fa1c348b5c7271ed1433e3a782ef14f1187e23f8b0f0e1a1c9c23e861f05ae406629b8f69865a36aa62bc53709d211fc39382ab22d61a2c5c7461f8c3e151423e870d08fe1c9c569815528f251d25f5c2ab17d5187e23f861f1ed214ec59b8ad3203211fc38687270556509c45e874b0c06315a7b4c70d08fe1c9c15590cf166e2b4c0d98c8b1ed1433e30f90cf0d1611fc5c790198b6a315e8d58b32971f11f4386847f0e4e0aac3b494270f3e22f4422874b0e9e12742fe82ef06c246a453c461f88fe137c30f853b20322b4a30fd185219e1c3423f872705562cdc4d289a915a606cc7b485b51666137c2b291c1071e4a9c2d4861f0c3a135489384650102315c0a28499171d3da633d83c108fa1da43cf88b1106a211443594510aca3da2867c2ab0e4e11fc867916b8e1a2cdc594942b2541433e3b482ab0e4e11fc0d9916b230a2ca459b90cf15a5461626f9019836640628b5c47d0e1a125459b8b2924be16cca2550198aca4062874c79f117a2114a65903e959f1c3430486e7159d3eb62d991ed25413e262b3928c9ed71a2435283d1090a15ac7ba83d702a6056c1888fef04563eb27b4c15323491fa63a094ba8dc30d541b84649901e21a4a8744a98ba22c0223fd2a90aea11fc32486e1065e0aac2548231236d1b86155832f11a2203c254823106221c9c46987fd10e623543f3847f2552288434f9293207e17f48e08b0503ea46122fbc6a5087112a623f84a92552545c4ef447fa5521c9c7c4832f09522344407950b0ed20aac469847f0e161c9c2d988b108f2054c9548f6b226643a43408f7508f61c2c55a8f6914a511fe19784a911a2203ca8581530eda4aa42ba87710e860c0c23f854322664f9c81a86ef0e0a53741a084e91e1d176e573895114a63df42fe903e88ff0cbc25488d1101e542c0a988d511064aa42ba8743060643a4118926d1eea136c3f4847f23862ad223fc47f0d3e470c50c447f865e12a4468880f2a164aa43b491c302a6234c439884911aa223c3938a1915ce294c342871b0e1a13a481f853d0e9e17f4a6082f31f06176c08680f302260d849ae926b05a61ebc24e85f70e0a20ac370847f22d62bb23f4d22315e21a5c3f48ab4a4471dc427283411e1d1fa63418af1143211143f4516ba6a2548289ec4450cf61ad2874c32f09522344407950b02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ece5d9836724f93eb61e38f7d88b610227b5c45b0d4a409216bc68705ad3da61e088929d5f16e4abb4c8b8e065532640c46328050496033812498f31a14a7d4c4f8e2247322f5c7290bd530e634394ee97671c447d94bab8d0246f2576c5fd0c0217cc5994acf80ee19024aec3c10a720f9a0ffc681237a073c0ff472f8d0e1b2a2edc34d0532428223cc6f71f950b5e23686ce82b7089416740178ed20aac393815f12ba176c177847902b6005c16b853d14a1005e3b482ab0e4e25742ed82ef0366005a2edc47b0e1a176a00bc95d08f2057c0ad80170e1a11fc3a18a7908f614d4155876914a214ec52c8563224a16aca318a6b13fa01ec0a4872f065608cc0fa820310220c446e381851c71257623c815b002e257416b853d1569257600b815b02be11e452982ef0a6a1d0c7b581b31d5e158c892946315da286403d81f504063a8223cc0170e1a1c9c3a182ab0ed211e416b84db09d232045d9847905ae13a43a1801709b6057c52982ef1dd9176e87588bd18723e9223cc47902b614d40d98c7912b911e6567815f02b614d400b870d0e4e0aac3b48a5305de06cc2ed84df0e9e22f461c94271f4a2b6c23c85632575176e2d585631915123619089f088df0484627415f82b6005c38687270e860aac3b4846f05ae136c274853d02be32045d98ab482bf11bc16b84e90e86005c26d8acf057232042468ab71be6048416b84e90e86005c26d8c81091a28642b78233002e0cb4386872705561da489292bb02be2bb423c8601242d12360ad8537002e1c3439382ab0ed22ecc56d415f929a4aec9f3848d02a6057c2ed913706212576271847b002e1c3439382ab0ed22eaa237cacf02b614d400b8743036611bc2b18fd51ed111be3a1801702b614d4386872705561da42378eaf08f6138c7b485492af653dc4ae4f69836616aca31806f00ea05341a68183059e097c8504eaf95b614ec55a446f8e86005c0ad8535159e15a40d985ad28c64e54237807b28ba36ae150834c99172b6cabd8c798a92315e22c85ac959f005c386847f0e4e1d0c1558769159e0b5c26d84e919022bd45d9c47b21d12eae090895c971f04846f04acf860651924aed1d110a23e94640915b176507762b7914a82b7077423d847d02b6005c393874312ba0b5c26d84e91e962b6c2a18ace95bf07141024acf956a2b3c2b786a309d21c9c892878115da2864374925d03ea2b9c75786851ffa080a567cab515e2111433d918515da1cf4a80438b87164b4a4aec01702b6077423d847d08f22b6c2b190be8dcf1a8ca1043d584460d320eec0170e1a1c9c3a182ab0ed20f5437381dd05ae136c64090e9171d07760ad870d0e4e0aac3b48acf03ba315c7d241dd83ba06cc37383d50e1a1c9c45e874f05de0cb46d594a914b11b9e0ee815b07aa005c38687270e860aac3b48adf05ae136c6408fa50f3e214445e88450e96127c08682cf1756403401d85fd0d461c344a88ae70dce180455a8aed12ba1cf47d7889a97571a145d54adf83ba056c1ea870d0e4e0aac3b48acf15be315e2da8c8b0b2615048928f6916092b7e0d986a30e1a3e943cf88bd108a1d2c24f85fd021a0d3495a82cf05320a7c01d90a10b264e6480f4acf836607741ea870d0e4e0aac3b48c811e96398c458879f0a8a2044422849f021a0d341a482990652542c0a9818702f647dc6a941dd802e1c343a183d515be0b5c26d81dd171e32045674b8f8e4e0aac3b48a5305de1d3c45e8c811f4907761ea8743002e2b7c26d82d702b61c9c155876919022e3c0ee8af0971f2b7c16b8acf8e1a1c9c155876921d107763868fad15ce1c6c7d2879f159e22f442286590e96127c2fe8603021a0b3c57681e303ba1cf40fe85f495bf0f540ad80170e1a1c9c1558769171e31e47d28c5710a222f43a782ef14e22b7c53586a70e7a449493d8549299d31e63938c8b190215047be4c57971e1da4155872702b60f540d985750e1a22c47d2879f29c2415c40887fb117a2114018810d0e9e127417982f107420d341a482cf065255c462b854118f23df62c991251ed2406263cc2231cc641cc06280cf0542097c6724c57830605f412f81532a152e3e3b482ab0e4e056c1ea80170e1a2e3c52982ef0e9e22f47d285b5191631e46404b8f802e1da4155872702b60f54578870d171e315c2da8c8b18f32bb42c9912498af1c347d2879f117a21143a5849f0bfa180c0868aed059e1a9c39e926b0be90f560ad80170e1a1c9c26f84e909c60f546e94b8f8e4e0f560d98b8f0a820f525c7c5ab0ac60f561968dab15b5056e23f801707aa056a3f8d10107d1056e00b874318f2138c3f884db1902056c23f870d0e4e1da427182ab18ae2b4c3738b290d0a3e94a6688bd0e36433a3f8c01702b6315c63c84e30e1a11fc39382ab0ed22b4c3738b290fe216d46408c8b1666167c94747f182b611fc38687270ed2005c62b8c7909c60aac56986e716521a140d98b8f161e15043f84c7988fe2bd262bc15b18ae3dac7be90f10a8631e2878c70d08fe45ac5874c798e86005c2ba84db0e1a1c9c155876918f243a67d28851201b154c8c94f7d802e1c9c3a182ab0ed2374c236854503663d2c7a18c8b1cce511428580d729c2415c09c814903520e940188ef11bee1f2417880430f353dae23f801715e9315e26f84e91ba611b42a290f082b7) (ReplayFast.packedGroup 6 0x1ccc4e640b78e3228dc19e83090e321c240d386ad1336267c32a88b7161a156c30a8ad1016e2abc51b8771133a268438d86ed0dd61a949da8fff047e08f44f788b915ce116c1e386a50d0e069c38d87090dda1bac1b088fd08724eac36685fd231e4204a4d4ae788b60f1c35286870de21bbc61c840902f205c4a348545087215cc266838923d122e622d83c70d4a37fc21a946911fa30e245bc719016e2abc45b8af30ad62b9a45bc719034e22dc5688367016e2abc51b899d13421c24395855d236a234c42488b927ea2c7245cc53d217922de38c80b722ae2aba05bc719146e22dc579855d0e5646d445c80b7161a234c42483090e36400c2a1830908b60f2c34387190e121bbc7bb8409163a0d8485e500388b61a941e586870a6a497ca7c40b78e3228dc45b8af30aba1cac8da88d110d211ec18488b90d0e1c6c37686eb02aa467c28f8535077e02da45bc8b90e3228dc8018b0d0ab6055488891b5116e1b7c59790ef102a3fec8cf853723562c72888c71908fa0c2434381a70e121bb437588d511a2225c434919f0a3e14d429b8647077e1a9422d8b1d253e15949d65003aac222e638c8ad10e321bbc0d385b30caa28dc34f867f28e62c344be8b1d0a7a1c241b3900311a6212485e8af311723dd285ec47b2179400e8c790030aba15545978af322522c72251c47d06ce14ec25147bd81e204c43de50bd89c21272449cf97153118561e0853b08fa19fc1b387650b664734444907b10da21ac44b8837112621245d983e907ca1a6c2518215074a034c09e8614a0131bb437593b48cab1c6432a89ef045a28da32ac719146e1c648048b0d133a26841198aaf0caa14dc29d8b1d25be2b4232ac71904662abca03815306121a248048b0d08fa1954327822b0eca069c37686eb0a3a21b485e93b515a1402638c9009155e1bc41159110a0131c6493e4d2385d60de4a4248998a8206cc2d6430991320c2438c8b0d1a46402458e4d238aaa348a44cc71928462c744ce89a12856226469181a7251a2abc54c91bb11aa235c44b8791284e4b245685427888a14f4a13528d8e32508c58e8d2311321a5c0d3928d15a2111429e83350ef2235446b88970f22509e5d98589284e51162708af2a51b50ac69188990e321a5c377928d226522e60a988b8a51b054c946542b86121c64586542386121c648048b0c91331c6459a4363843e1bc437582cf118e09840df82591c6e0802184d4231a46069c38c8b35163a15341b1830915a10d8e33c853706ce0f04444844511310c26691871928462c742a68b350d2e069c33c853708fa267c4cd871b05721c24a158637165e17fc39490372a3e2354468889710d2171c2e4919f0a2e0d8c0de80f7078a003c40d8f0b06120c92a15cd230e32508c58e854d166a1a5c0d386790dda1ba43548a3728562abc7ff89ef051208b454c872d0eea0ce47c088d503e2220ca4f542b963a14dcab254278bfa17fc8e08b2ea8471c2438c81a71a46508c37686e9166a2a64557847d0d2e1cb451b8339284e2b442ad8f9711aa234c3f3888f10a64fb459786a923563ffc57989ef0242229c882d105096d509eab78a36a8472a643969580a8231a5c3bc53a785124e9a8afc54f22bd45ce23d84e122e5455e377913a9a47348c8ab9410a2e71da415581210e6645ca8abc7190dde455c586854303b9455e38c86e922071aac23e8fcb21821e0c51b8549163a0cfc29b8aaf22ae2a62691c719146e1c6459a9411034e1c6456887090dd224ac58683c11a4651c49a98b1d15e611148814d2386520cfc6918aaea8231c6459c54038a8a3c1a9f9c47d29454f9e2b79582a79b1a7caba510f8e121bbc88752df8d1e4b7a9d8c3af044a1902957c6a9255d4e6e93581df28454ce63618674a60f3d642cb8ff6a5bf4c1c9d85253806200d425250c782ce0d3285fc38909b94026377897c964f162c2c4813f01ae4cba573c6f10dde058418f86730a6528ae351927a92fb158485f49798986136a0d3c71b0e322c9c0d38b290dd245d419f92de834f1c6c5158719164e1c8499c8dd30dd215548da88d310e640fc2fe81a7164a180c59091c10d5212cc57341a78e361c6459393391ba61c842aa8a2b236a234c439903f0e1213a43a7821b11ae1e4446888690d3e25e44be86ad151e005c1798aa92736494c2c481a7074a01844219009160211f48638450a013005c554816120114e6e4bf897b0a6e14f458092c915854e6606e80c2a6731c6c374933921822ca28aac33f22a94ce60d9871b26722c042ad8719164e1c84515956f236a2b0c469854510a62a3c5078ae708b24e562b285aca6731c6c38c8b2712f625fc9fa92df9552005c54752ab90d252d2954c6ef1eed4a4600b8a9c9ef72354469889710e63dea946d27d117322e454c527d846628da92fd4f3081143163778561218947ce39091f31add497630185ff164d415638b873720a9185696f86149ef71c847bd4f7f9efe1dda90bcd6f088a3e2a8e8c7372a0147364449283189d46f63558434a35310d48c9c3ad072145ae14c95549fa3027c7e8514b849e33aa89cc09702c944de06c9374a22f15949a751019ab6062c6fd50f18366315a875c5510e56408a874c2a50e2a3e92867c687153d428610f9057838a07f2812c12b024e1cec92250199da635f424c8eca9fab396473184991ad9)) (q (ReplayFast.packedGroup 6 0x222442988d5111e003c1798dd3037a283c05b81a7200648f45098ab52a6a26220dec45101ee234443480b71112003c1798dd3200629f207bc0b70e421dcc34f91bb140d023600784510df60a1405b82f31ba61c6c384808d23762212046c47d11a6234442488691112145c54f90cf077e11b42a2901f081215941b0918d1545003e05b87210fde114423e86fb016e0bcc6e987210eca069c2d982b90e12235446988d1112e223c441884910a621cc45888692956467c4448517011a03dc323864d07860c34304848123e61ac435985c909da03642278217037a20fc3e7800f03a20a2447a430d816e069c5198a97141e4fdc578830d1655114637d8285016e0bcc6e981a70e12114424888c1016e114439087ef9ade1ddc372c33d146512465568aa51ade1824240849123e6235446984e30dca225c4248aa325164a6454f4451850a1fbc5528451237629ea228c1a7050a114454f80b705e6374c37488d511a6225c86e8aab12ca44a45514451816e0bcc6e9853f08a11fbe05b82f31ba6400c05b82f31ba61bbc48f87ef1441247e0d380b7130a247c1b386a10df61c8438d86e90d3e1dcc46a88d3112e55145d985fd0be623f4773491f94fa470c48f4985816e1c840d3906d0ee623544478985142629f44c4d3f71591261605b872120da1dcc46a889705e6374c0d386ef21ba1fbc582491f9572520c55a48c1816e0bcc6e981a7130a235414280b705e6374c0d387090d3e220c44b891f0cf21824a4886b30512172414388c10396392ca03498591a621cc46a88971466288430494911f62284c94c8a18910b0a1453d445188a202da37dc0b70a6a0a141798dd30dde221429d86fb1eee2a9237dc8850a7614d405b81a70dde1bec54391bb2386235456d889721ba47bc5d9491f955a264c4cb93f5161522160d380b7123e0a141798dd30e421c6c3848885155a2a5c4c98997159a46ec8e188d511a62bc496f889710e627b434094d123565162442c88508fa14d414280b705e6374c39081a70e12261454f8a7d2376470c46a88d311a22ad444b887310d226240a9851f0c8e5344186860115912626a038995283606cc11f8d3b02fd261629a80b705e6374c23686870e36253ea2483c724d251a447e85f6910b069c05b891f050a0bcc6e9894f110a2a9453d8a9f2532470c551491f9ef635ba442c535016e0bcc6e98721034e16cc48f8681110a2ae453e833b23862ad480283bf1ec6284a442c1a70d0202dc1798dd30e421c244428a8723762354469889710e653442fe860127662c12442c0b705e622146e9494f952e2c2c56691c325322bc248fc0b705e6374c9e788c193be27444e29299289d221637787ef8a821bee0b0953b13290cce37786e924c90c362b2910e850b0a1405b847f140d0a3e09f81a920560be2142c0b705e6374c0d98333050a08cc390869f0ef62344407830d11aa1f9c1818771287e0a1c8f381871c990a1605b847f140e02dc1798dd303660a1414784e309be1c848da88d110d2203c23185b10b5e14d42a08f67060f159456d428f850a02dc1798dd3200602dc1798dd303660a1423f8721051e46d4a5487ee851f234c42988d50fce02dc1798dd303660a141478299050e069c19a847f0e421a9423194a90df60c1c05e95190fdf069c53e907b14411bee44b85b30cbe0efc48f85fd1766284c4e886812a710c1e21d84390aca0de47e48ab520f62b6a147c0b705e6506c6e94285834e02dc14284ef09020a3c05b4285834e02dc19a847f050a495c54b4285816e1c2415c81a7066a0a14147c47f152d0a1623f87211ade19e434b958d27fa2c4c46a8307042e3e9c06c8a55050a20243f7828e88a30bcc9548dd285e7114417980b70e4213a40d382b90e1212943bb88d311ae212442988730f22494c81f874f0bfa183c3008611164e010c4c49191129d129619e8a0689031c846b791e52541114617988c10a6a14dc29e8a870de21bbc89d8161127224dc7ab831e85e702dc4608721034e46ec19d8f8511a621cc81f85fd0c020bcc29a85370a7a114444285350dde53ac89d8939221511464c5898722162c12179c0b70e121c8427491bb11a621cc3a782f3034e40fc30886010c1e4a8446b8791109216242c5925301ae12044c48061108655142284481816e1c242748721034e46ec4698873254240fc2fe88d70f2216242c580d710921d3c17986110c1e235444b833b1f0a0ae4929894f0f2e1bec3d18367251612942408112929f47044a748c1816e1c840d388c123760cec23f88d310e63e1481f8aa30bfa18048e08aaa9183069c05b90bd11a621cc390903f0c0213a495088c10d521a9459548c1816e069c85e88d310e61c8481f86110c02183c38484e90e9e4a8446b87910e360ae486d8b2b1312261459385350a6e14f48818b0515920f2c34388b908b653e446094f0a20714d429b8f791609436e37480b7217a234c3908873207e17f425991c1150942f605b87210eee0cd453d50818aaa463a801c46d0d0e1c6c37686eb276a420c14f900321e9407e1e386a508da1a1c21a90038a8a23f49344d3f9d8634fc13a8ea294c70a641a6430984a23be205bca6306121c6405b8b390d46069c2d987090dd222dc93d901f29fe2a645578b1d0a9245cc5794a638e3202dc59c86e922062c3245bc33f14c5195623690da8c2b) (ReplayFast.packedGroup 6 0x1ac287487d8d4e1cf4a5b484f80ce01ac285484b8d4a197c20b86c890830eb41db8434907f1884a5f47ef80764d323f0c04b009e13723c0c6f91f6d17ae39481f50eea0ce446a88d3111e1ff469185ea8ea30cd48da8f731fc9105620e84148e37013c9be471986760cf450246fb867e193e2b491b284fb1a7413e4647865a2c0a31ec0c321da45f2308c6ab087d0c462ab848311b2192418888d10c9e1dea2fac3ab072114ce3b694c90a65179e394877a8b8f1bdc29387808b6f11f488f44ef81621042250c5bb0b7218f2240d02b03510d96395855d0ef509f61958beb03ea3e4c13e430d844a07a2184cddb0316350a0d3c0910059057e897851a816f17ec9d885f4801f02dc25084e302be1c9438481a70e9622ec420855922de22f44078869001e1ba4184848114f63d9c29b93a31f95069e0d380b70c0218242fe815f0942156487f830d1ed613ba0afc365016e12842718725001e069c37485b7108222ec9508b0b116e2a940af8a868b6f128405b86e9001e43046e9847b201a2a1a186c30d1591162e3938601109e4fda29fc33f26a5128625080b706121062282cd3d1baa062c72444ef801e02dc8aa8490894342d4007441988322a12248ca97002e2ab2240c00f016e281c00b91551415106600b8aa287d351bc20643c38d1e538a1b2c92b001d0d8e24181550a3d0cce0b091d28613455400742858d424b4a046c54521e1003e00780b70612138c57a84ef09da137c1998575034e0a1459b86791346269c04687090dde1ba42b292a709a62ccc1bc87230d2a179c4458fd9111e21f445288c32922172435986b10b6e084c89b43098666003c1848b0f034e0a1459b808d016e1c241b18727002e2bdc94b874b15622b4c1b088bb0a8a1164934884108161984507899515ea05a49ca4363801e2a72199c00f06122c3c4d189a7050a2cdc04680b7034e0ae43848dd301ee0ccc81f872715390cce23e854f0a6e19e446188bd118a225c4418869108e1e442e385c90a2e146424f85890b160d9432680f3089a069435981130422451a184c1a7050a003c59b8679011a02dc38c87090dde0c2419980f72266150cab08af509b61c947d88f4b252e230c24d8361112e3654aa985c902da27c4780825119c90cce8628309834e003c04680b70e121bbc569836307850a16142808d001e069c3788ad3176621fc80983e906122c3ca3a94e702a60c7c5584309850a003c05b808d034e2b4c5d9889711863ec457a870906c6374c184871b11fa537c1994309816e1c240d3808d001e0a1456983631ba62ecc44b88c31f622bd418480b70e12069c046800f050a2b4c1b18dd31766225c4618fb115ea157c1b38f290a8206cc2d68e590832063c6a443e9801e02dc38481a7011a0a1456983631ba62ecc44b88c31f622bd433983e906122c3a1f4c661050a19a438d800f016e1c240d3808d15a60d8c6e99527176621fc80983670dda1baca3a888903323f6c9d58d4886c72ecc44b88c309d214f481f86dd21a50a1622d828485af07041204285850a0b5c1b090090ce60d8a16bc45b016e0b5c07b8dd3050a402433986690d0e023400781a70e361c2437886e9244e27c4a4d8887112e2134461903f0dba1c8c24e84a1166614d4086840911fa231c2fd42d7850a402433986690d0e023400780b7034e1c2423692990a7e103c57a82d71f62096c46189f1112e526a142c00f161e02dc1f48549050a153c6e943e9a006003c4d189a713521a1c804867308b6141423e808d016e069c38d87091ba603dc29b83e90a2e467c3238155156208fc11e88b9252a2b9a1f4c53708fa19cc15c886b202621244398875093e127481f8751021a0d841b28727164e10341678207017248221c3c3cb06c71a1c86c427f8d124afa046c1a7016e1804304800f0e361ba459b8b33090223f40468dd304fe14d429e8537061a2c3c34383cb1ef909fe05b800f011a03dc6e9871b0dd2069c24088fd06f2182459b85fd0c022ccc13f8363161d0e169488ab086c702dc00780f71ba61a840d386e923822bd43928363070a2b4a1b1c3d10d0e116c86c427f8dd2226c350800f016e069c384847d23822bd42a591f104fe214418688470d0e116c24f86cd021a0d8a1c2c55322310c262a0900484ff138c3929118811b1ba405b81a70c12003c59b85fd0c022ccc44d84910da2087c14386a10d92197c38c942113e24ad456981f10e36120447e89a513521c24377829f147609fc29a853b011a2c3c2af838684ff08b43048b370c022ccc35085fd256a2b4c1b3867f0aea1844307830910fe221c3f0883904fe0f941f480d3134626944d389a90dfe0e140978080861308b43048b370c022ccc35085fd256a2b4c1b3867f189e1bec42588370fce09fc18483e884ff19341e0827f161e02f464046fb86ce4704a498af48923069c00780b70c12118c59b44818c02182459b8b330d422bb2186c0b7061a2a7c228c01714f90c360078ad30d4e1ba4958400f816e003c18686ef0aaa0f0e4be8dd2870f470495391292ad21fa2186c00f0ab6003c2a480b7034e1bbc3748a87144215743ba8adb11aa4abc44793f716090bce552847f150d0a1638d901e84a7095c0688252837b404c88d40f789d2374a046c1b30d420a74a468475070e16c2007c08d0df6114407b88d110d2467c0a980b711a6))) (q (q (ReplayFast.packedGroup 6 0x440c5758baf019e00bc62d85b911fa4dec6334aeb98b62c4487f8aeb112a2ebc067802f252a440c8f5937b18592bae44a8baf019e00bc37a86ed0eba4a5462d8b110b7216f45758af7171a0dd447e83d918c248943d28b7095ef1d2458e8c5b0b7216f42a2837495d722545d780a30dea1bb43ae929518b62c4487f910323d62bac3a48af716392bae5758c60912b2ebc94a8c5b162243fc88185b925ee2f0c58b889518622bac47e8c6095d7086c5d780cf005e316c02392250f4a00bc3cb87a30b7216fc2de92e106ea01fc1ec80a718ba001c121811303d2305a44acbaf18b62c4487f92f717862c5c067802f0dea1bb43ae9295007a1c042dd8587185e1d2410d8c2924d2317c91287a509c2497c9708b6f00d601fc573889509b231cc5755269a3d6316a614cbaf18b62c4487f80cf263230a48f58c5e9853021c01785b90b7a48943d2926897872ebc067802f252a316c58890ff0b7216f41ba88fd07b205bc98c8087014e1e945e1922518c2161c62f4bc3a53e086c6144b71814e4e140438b7117d22f0a94fc21b185d4a662dc85bb0c12180c4b847d780961f5a588cc5b0b7216f49b08b10a4130e648394b1198b64824588529781aa033c5a351ef828204cc5d44c07808e01146034b1196222eba84fd1ef18c52c4697581a30cc6196c2d8909f163a1b245888c96a52b0504948c13f1861443e10388951d0d30ae5e38185176129a663f932118cd299e602910f1855297e2dd8a5f14d244443048a66a4d34dc41ba4bafa4d22f9462d923118b647c462d929116ee2ebc0d9929494d316ec5348a5ea52b16e42de842f252a05ac0bb929707b20dd294bcc6918ea320c64b8b591792011c01780d326aa1e949528c3aa52b196c33186c9213e320c63a8c97191a16048d94baf8366196c33186c9213e325c5d791b2a523482462d528d8cc616e432d85bb0c6e40c4367528b8dea198c1a18782a4fb082c12782750fd549ee07882e1247549a662d920918b602f4331866b23d610e2932c7a70149497e2dc85bd092e0dd463783d908064e145a752538cc619ac21c51f38b7216ec8f9522987324f2a904c3b125c147ce363908aa3e316e42de9360a3df31ec2578bac9903325c6408c74a3d716e447e4baf98ea324c2bd8c8297472ebc8f584ab095a2e8a8f5cc6109622ea28e3c147238d069e0258101034d47a633586630875479e9bb9384a36f1bd4380804b009e13628d5c66b0cb646aa58ccb190a6e2c128d9cb11163946ae0b9841120e1466e024919aa31b0edc537517d876e1432588c5b90b762c423ebc0f91fdd07de09a82e103ee0bfc3eb880897d301245f445f58b7616f42fa516f81ee13d20d3c5bf0b7a00dc0d35157810e03440525155810a029289bc5990a0d44be1d78434a25301141078796a23f0024052511b8e061bb41698b86a16703c4859511984a2478a0fbc20d05c207da802c0c901aa2da27abc6630cb640147ab86caa22318042ff8b349ef73dec0c2818716bd263651d8a9d066e2632887c2e3174142f637a86ed0eb21d6c0a688c0a04f198c32d86cf01d6492a4c6c98d15392bb637a85b90b761bb4576875896472c8c5e94f7b973606445b14be9807216fc2de809701f600b2246cab1091a29e24c6c98d14752cc65ce8bb10bca2e8a591d027179d26362dd85bf040a304459181f50b76263448e8fb096472c8c2dd85bf040a443c6084b23860650cc37686f516621d643ad83bb222216ec2df82050e0616e4845829920560b4459181f51ef62fa2591c5b90b762c8c4f590bd14d92cc62dd8b310b7616fc1028c10a22316ec2df820518221bd437685fd0eb216ec598c0171661443e55581f514192cc65988a9b03ea28e25c0cb81172531ce6398c5ea1e343c45ec5103a2060e9c1d28c6ca20747ac63f50ff8b7216f49144c7398e6179460450f1979e17945f1498f931e325a86ec4af2725263e60885e518d1247648e898f03ea23e286dc5c517ed436664b8c5b0b8a2ffa867cbd717c52e0e5c18c1a9f6319b43818fb0a18b2a7451d832b1561292e8db8a4aa0b3198c3359058a17b2eacab5926ca0a30eec818c227094140ae2dc85bf18b12fce5fa8b4307be2fca80fcbd104962f527bdcf7b14f130fe5a58c3f07be310257bc5b90b7a4b841ba854515ed2e669728b9496c32e645b0818b177140361dd84a0a013087c44a50058b7616fc14e8200a0071bd4376875a9fb31b1c1a6429b8b7216fc01d8223053607a27dbc7491f813ec69d7831e97af2f5c5e64f938a722c3a7c2d43516513df61448a3a9ef72ca40e789f09eef0b0c91d4f738e061bb41694f678066084c83944ef8cd6196c2774f63844a1fbc1dd84129c9716fc2de8e4a982f0b0c5fb4b839706126460b4c2597fe30941268b589eaf088444a4e7f80f201dc31d4e4b8be240d2691c16b063d32063578c2498b3088c0f44b2797c64c545e84b0397f2171462c4af78cd616e432d85bd0762103c1ba4aed8eb60eec8454ae782024c6a52ac3bb0c75281616082c31cfd27b615282e69347198433486ca93130edc23a850e930b0edc82849659ba62c7248fce671e96161c7a148f58d1a186c9e948d98b0a160c79f48c7876a4e42462c54f0a3523063198635010122de6ac8df70316399a308c3d10c21226e03580670a0d222e352804f00920f1c818488580ce) (ReplayFast.packedGroup 6 0x1de44518d728ef301b424980710ef20a84572897b0e26264c33c86f307b623cc34f803700762454396877517062354492889711062dc42e586b5197e0f7c49b48a38582146a3bcc6f307b600ec73b46f38926264c33bc67711e50f6e249899311e60f6c33bc2870ef10f6e01c803b1fbe124c4c986f307b62374572897b0cf200e401e867711422d8c2e28d8f058a3be233bc8f31eba1dd448a43db8de6124c4c988f30d3e1d940368037007a01c4121822d0cfa073c150897b1d96333461187170cee2d94451893707b63d82379c037133a1bcc666946d11ba2dbe1288ec68de7124c4c988f30de625ec92b8b5d86722452379c06d092601c4150899311e600ec01e868d0de617842ee88ff0e1217f49f7891492cf1c3c9f889148ef30a24a3688dc8cef00ec01e94370bbe19dca0c449389262ddc01b877912ce093466a496796ee124c5bd8779806e00ec85c46dd807200ec15f82c11ae5146e01c803b1cfa0b146c24493807200ec7ef849311e62ddc01c8037007a0c84492833d0a36068c0d98967210215544688869187224dc36e895902c2558c0c08915129a14d4396812123891b7629c94c50dba3d9228dc8f316ee124c1908925067a1a7c01c8037007a060c0bd853502a605844ac855b0ef22344434851b078230e449b449391e62ddc11686ad09262df45ae897b16de2e044c34b83854e47fa5c0c99d0e4223fc34f891515220ce4152941c96fb124c47f8b77039e2dee01d8e82892723cc5bb822d0d3e124c48a8fcd12492dde01b803b115e23725b8c037007608e4966483f8d4220fa5b7c685007600f4a074493801e124a5b6c2a516992dae01c8037036615040c14b6991aa220c7f04b67801e1d625b2c03b007a1a2c2f04b638d2e1aca5afc6790d652b9601d803d15c92d7601e897b0bb2264a24cc4991e491eee02187ba96af1b748114b4d8b66419a42bc48310ae457259fc24f1ce92cf60cc81911b692cee692819519f12cc671382c51c792c8e0b0817a95cf185409086d495cb1c5c8a14ab3827e35fa465c53711952a4648a88ff05de2672546c71121a52a0e1b38f7094cf118c87b46e187521b824a2d24724064cca485c0cd26fd167633f927e89df069c44a859d09de2e6c0bb8173175a126c5bd44ef8b3a13bc0d3817317c913be2ce81a7112a13bc0b4817116fa126c5ef44ef8b3a069c38087030216251454687010e06042c485859d006e19ac0bb853114ce03340658ab30b4a2a0c5a7900909de06445e244ef912a0d842dd8b1920e213bc7f7804f173e2e02541c1911779299e0bb8895128a2d7424d8b72921716745338a83152205dc44a890b171a126c63d4ab383222f02485c895121612545c84a91834e2a367bd8bb8950722540d3816917ba12645be4a678b3a03143808703128a43b40854945806e16fc2de919a9217126444a459d834e22541b08b5901a216744858bd1183625140ba8b82928b225424a8c1c9217242c5a7859d25de17d45ac80c7034e1bd42dd86ed0eba40244a28a6717522ec45d08b310e922a42533d0090dea2d3c376875d25de17d42dd92ed15222a0c60584af1746108c5b64945a0122c8c4a28bb505c230424a2d0090686299a485cb3b16b116765ac80d318ea242c5ac80d1018e2da420f8945029e0edc2ce8a8c921725142ce8b59018e242c20f8b769217242c5a7900915662dd45b685e516cd242e5a783b72012242c559c14f076e2a3637a870108461374283490b912a16e42dd8b5f16ea2d9c5b582e1121a2a3448585c520be088c5b2494596b2034406381a716c62f44211841f034e2d3c80490f117c62f640248b9b112a0d8437a87010b7216ec5f084dd09622b944a28bd70446446c0a689848b3b2d6406880c701a6069c44a83610cd6196c2dd859d15ce2cec2d285f50b3e16645cd8bd117b22f7c5f08b4f201212c41f190f108222aca59dc0d318e92b9e63a86f50e0216942cc8b63083e13722cec6f50e0216742b284d68b3b2d6406881a7112a2b9c59d8b3f0b3a2cf45cd85a3092a2eb22cec8950b762f7460d859d0b462d3c8048ba318f6302c1f18ab2967f22541b0866b0cb610442d18be4967b03440d388950b7216ec59e8bd117b22d3c80484af21e22acc1b38ae4967b22542d1849519192cee5738b5901a6069c331866b17b62cec2cb8434967731b444a849518dd2b9e5ac80c701a622542fa8ba516de31b42178c71032a2f045f48499171525be7bc9070834f033c0648b7125fe2cec0d38b3d084606345aa41a7819e2dc40d392ff169e2d5c0648b3b20122d1420f8b4d0bca25bc0248ae7167d25be44a85b90b7600ec5d7896e967f2dc406780c916764bfc59f842303122d525d7c5c516852dc60648b7116ed2e7e24d889486231cb4155831096e3023c06280c2969f0ee48f941a781aa4a5c80280d71832069c0c68423183d069e5cf81a708462ef40c48c1e9693472c9aa4b17872e1e72588c39b0f39225662d923118b647c444a4af78b7216fc97991df1d0d2bae9c68796912b316c58885b90b7a2bac44a8af725f62d5a57bcc5b16222bac44a86f50dda1d745d790ff0b7216f41ba840316a22d3c5a487490b0e151458e4aeb8cda16e432d85bb0b7e081c575821b042a083c5f78c051cba07a2575c2070b7616fc61b820d0402303a44ac895175e4a5462d8b1121fe)) (q (ReplayFast.packedGroup 6 0x16e438b87068bcf179c2a69112a09f179c2a69524a09b05349ad504782e23de2820c3471463088c03947778e5a179c7fd854d0eca14dc23e85170c9a19443bd90e911a1179e2a688d70bce1dda43dc7170eb1179e2a688d72822179c3968a968bcf179c82388d70a9a21ea2f3d04d0a9a235c2f38a3090f71ddc43d872b208141362a688d722d1411e2a688d7107a2a642a688d710f541068208a848bcf1a6c2f345cb8b660b1415e944b0b95408e0a1932ea00f024c05d5005877211da7fbc28928793da63b38f689feb02e4a3791229f2b06bc0d588c094571cdc51547f1805e00d429d83c10cf61fc47ca4fef8aba048488e8fa09fbf03941504fcd9f7643ea7d9c71709f21cec3ad4fb18c524cd27d0c55d1f2d3e6601980350e26172a7cac47d29551f7e16487df04ad31de068820b18ee455a7c7c7b502253e1e10582e11ed70b0491d4011802242f23ebc0110fad261600889849ecb00447d84e4b8022392a4c4c0111311230600888c08e37004438d46d380221b4a7b0c011260d176e00885da9ebb00448d74f5980223fda78ac01128f93a1e00894c6871b00441c64e75802250e2296c0110a5911d60088474924300444904e6f8022413211dc011047539b600893b89cbb00448854e3d80224b222f8c0110be138b600892c09c4f00447ca4db380224ada6bfc01124b1148600885209a9b004490c4cf98022475a65fc0112359328e0089180993700448534c7b802242a2639c011214531c6008908498bf00448464c5b802241e2618c01120bd30be008904e985b00447ac4c298022401a611c0111fe9307e0088fee983700447d0402d802200b2040c01101013066127824b19352a4666a824d1d0522eea988a911175305e3b5954097df080c110875e97d316cc38982a51f492f5e00883b7208d2f0e2a991728f130f1c3c4494d808e25322dbc7670b6d2f0619b91b096cb011c91441f7841a07da3c0c7050f0119c63388b64825314e4094490b8082242a251c71109452ef633f8fb2975f15648ae4ae586422b925d0c67f1b65044e0988112973f03cc9874b8f872a4d8a5c6c2ad00e52e2e06f80c29707121ca1246118ade18425c0c00f22992df6007913096f7003c92d42d3801e0b4a38ec00f0e392dde007921096e305343af47898d4a1e225b7c331290d2dae391918496cb198487a4b5d801e505258bd2e11c592bae3a092ae83ff1c4c0ff4ae58e264bc2548c70f24e929863859260934b1c849fd499d94c222524b3c0110776089c82f411381e2044a4a6c0d7162d070e1ef81c2922b01240278437129a15cc1e884390d4a265c4b4804f009210dc4a68573122a489c0278049086e25342b983d1135210e4349899d0a9240dc46a88d310a6220c3f3872912a223dc46f833d1f1e19f41448967114d2456024804f135210dc4ce8549206e235c3c88915127126764a6804f009210dc2b983d108721aa44c54915888a14f448a494d929a3de44ad494d929a26a4024804f086e152449c89190e5a0ceca974993a06e46ec48649879bee06446ac497b830e341a4acc7292add25364a6804f00920f1c21c86a90cd23de44d484370a92262c4ac895a92cf17943594959a06e234443488d30e5216d43b2847d233e54ac0a98927132a0c7c8908902929b25a47bc89458a6e256a49bc6590cbe10e2492c6e90dde136248ac049009637b46a6818b0b1923fe027804b090a4efa479c88925062eca46ecf6b2106116c34383c70d4a16f42dd889526be0d8421c8c3925964c22457c0111ed6420c113845b0d4a0f1c6ff84352a1a037c1d78fa10dda1c0437a84a109fe421c26b41bb83762512219c43329110b5600782d49147130c8ad4787801e3f0a3bcc43327551d8e343905b0b7619747c392b921420f1c96246238c4639ba379c24f22ad1b760178aea8cef00bc069879883f306ec0ea860103f1146e1ce803501ae04fc3cb44eb805e031c3c64493805e1e6c3c687a510564e141bd83d9069e0dba1f4c0cf01ae338a168c04709d613849b941c3819e4d52094c4451152152c809887529c901ce00782d080e3032c0688ca280df051c825406d80223e648914063802202041138758807b00447ca87588077003c16782d30446070c0f440398cb219a4137401180721d8c00840159aba3c5413c8eb8802719cc206401180da269400986770021004e00a899280231aac008801315221cdc3c1401391e623fc194833f122a2a4449282a50e6e3f4c1199501216a15244ac894d090622fc3998121290e1b544084011802a264c479806f002600ec2b78571129a04a40088915066e2e3a008c9590026004419f8915124a0594937403b91e61a64355878706520cfc48a8925007644944c3403b8e62507a01bc4830a39005603988ff00c6196401b803b115e01b400a89a511ba3a041908924802b2454038801503fa416c01e85d9006e00ec45788f311ba25ec736898680e7267447f84930a360fa4039451b807200dc009801116d606cc1a4817b067e0592039c06f00e6143c07b8f00892701b44d243e98dba146a13ec23304f90f6e73b8b6f199901b601c803b059e23fc37983db092601b401d807107d20a8473b43e98ef226743798493132623cc34f8037007600f45ae89670bae25ec46a868d110617742fe86b30d6e19ec22083e9126d1de61ed80390076) (q (ReplayFast.packedGroup 6 0x198400943cd881600941e6913ea5ef14942a352f3881205e474f52f1879a0282975c0431bcd102632d866b081137b632d866b082106de16981b7059d368638187011b412f8673682d297b33d040c68dec950316ec5f08bd317b22e6c5e790f109620b8454043918d5621041c84cd98086336203dc07f00f54b9603c80750a1532a601a802f195101ee03d850aa5bb46046d252cd826204d46c052c98d1a4b42950c227198135963558d64a4a74b74929529b878e50327dfc13f1f7d09be32d866d04dd497612d82630ce9492632d866d04d9458632f9160a3731964aaf4abd8c12180c55e4d698cf21c2c94d92a09acf4d249a3816484cb30a421c425d84ca09726b2d24923792cc65988d651ace0afc6b450218cfa4082590d25d28ae2c82697c047008a01046974d0380464b32655c031006a00bc6554cd9808e340a663c20704063a4a1c8c391237932a666c8cc6964f1ab42dd8637164d30860188033005e32a260ac02523712fb621b83ad25912d1e44a8267168e30546108da717d943261d690c8a5c30f1c21c51439a763a648a152df84824b360138164a443488421d4da18216307a67dc04319f5343e687818b1b4133de0c78cf6a5931aac21d8437079e0e42960c0d7074a41ca958c03501ae4ac26dfc0431b7d33761138f3099b333743578cd8a57f0104042802f0f3603043d2828901494ade04f802ca56b00941c852b1873a41ca275c15d0059030606084ea947b179451e4dbf808e01146df4cfb808a010467d4e29809a087c0404b3196620b041618e28a55f010468352a9885e3b3294fd1630df22c2294bcd371c1a06446e652959c7606146e64f45a4d63d1ca054a0d941a3d12941c21b24ad2ace8dd8ab29e8f0abc16a47858f0a1e0c32c87788b9f09842e746b781ae1ada5a4cec71d9e3b047658d7d199a38345cf80d307be2d22660c04919813cbe0628c99009202023d6c04d010103063d680c085fb0b8417e4cb999723d1c1cd8f2e99730e941cb8f389943088c1674c99994232e406980cd193132e665c80c71a41328606780d701923282940ce071a4e06446db46b99a9e062c6f740db8092036c04046b78192353a0d8c1ad03620202321c6b90c861ada322c64508ed49fe09a8d60a4eb375470781911a7949a670b8e61030a37ba90bc34d029e485a798c63f10fa0202348c691200d368e1cb8f309a57062c6d14d038082340a126c24d1a55498601080baa4bf03c4091525b9bfa062c6ae4d5f831e062c6af4cb3831632ca92cc5bf0cb61c0c9ea82d49623011c5885257874e4c12918c0e708ed146e3d1851aa45f1334096522996f6049a7d6c6871f59489e2578946a433053c9ad5217835e020275fc39d26d13a7e32d866b08190b2e00782cb0e0d3a6612f8d3a9d273a64749821904163a7a749ce991d26083c75f4e99841a086c10b8e98a4233a841058ec0a40706fc7de4e459c8a083471a51ff85820c8a7f7c4c924093d9e09f8f669c0b052438d4d9f8436530a699c59507f6434a694c25f27bd34363958fee9a130ad43c04a03867a0cec5014c9d85de07d446e4b3d96762cf40c281891a112cee64e8b3d167532766868d9f033e381260ccc191a6632741288d289e3f3c7c8ff8ceb07ba337a8ffc3df07c23c9a78fcf1f19c60f8c7a150b98426085c73b43db87b62a4685c8a90a3e733d46b181911ac140a629b90288c9b1934a8f51f1a9022aaa8f6c6f90de21d628f5c3b108ed308e02491f7011e308c1af802ca3af308c7f4431182aa0c428e6c5b90d1a19d28e2d1870ee926160248984a37704f40a081431acd46c601080c2a35f00c497e51ad8baa4edc99d4827873a209c227519b837e17b402683b50baa3ebca268c23268946160a78506967b061c59e49d380f652524e1c9c30242274a8c0c11d1c0606140c58d12a2e70a2413e51698b0e364a660c0df01012bf68bb857295c72b746608ae30ab22bf28aece491dda161c77551578baa49e28a8c3c70d5210e28a7c2a50e5a547a814c54f02aa53d4814514d86f24452898c04d0442020251fc6e12a7e0dda4fdca3f13f61cb4ab74cd3a4f21d7a2f3c47d0bcd332e7c59410856f059401182b688cb119422f808094cb1c4438a8a649983156ca944b3f99a62cfc125825119952cfe59f8cc09e8b48bc7a2448189020c022e4c7110b91369e1288d2b8b8a279a68ac07900fe0a8264fce0d1c2e1abc7114c19983234ac1268c9e95bb15542a9854f15b928362bf857d1e7d27ce19d833d13e52806506833b1401237639682e6915f369c0c58d148da701fc03d85068c7322bc46e8638836f0abc0f441b5836e06d489888c10a0216943695131836e06d4460875e982f121460b51218ace406a88ec21720e5432e0b58e3a933307c4800496d8bfe2eaa2c4d1510b11219e43390ca927724ec4cc844512d9444e17787270e9d442e33d84450d71434623e83c106ce313c8e690d1110e15ec41c83e4a1a30d9c8688c4ea20714dc2a78518a1ff0f0429c88c4a1eb14f490b50d380fa453a85ec9370d9d42a633d844523d9429ea5b8982a1470a9c5a64a2f8d361a5c517508d846e4e721acc3b506b20dca07fc53101fe046a525ca4b065e0ce44fa4f7781e63dda842c073055e07f2840c0f1261d41e609b8399095e45ba833c31f247a1c0c15a8f5c8c9b19343259280a0bf) (ReplayFast.packedGroup 6 0x137611281c886b31cec6c087590c620d6426e4d87928a25a226ec8fd09b9360639d86ef1ebe13726b8cde91bf217946e24ce1944e14dc5104cdb87761d4c2854abd99b63d0467383df1e491d8655e876096c73f8c7f68b6299b735c466d83dd19c135c61f083e31e3535966aa8e65031637d262bd26b040a0abc0394b31862a0d02563c223056d2b066c38d81057e35c2420c03120f90f4e92886b4856f06dc0f740138026449415b814d1fa61aac97293db0a162fb442083d3018525d64ba8e071b6e06547344975966206140c48dfa8ec32b1c560452782da38021bec3db260500ee76b803b19910ade8ad82b70a4e15141be85270d5a3a0407280b90da60a82293c2b706fa004c89286ad1fa6315a15bce57002625d4293897506fa3a040728e57002644943b586ad1f961aac6b286e90dea16b41db8dd90ec2098c12d825f119e19d491c9345056e38c23b0d1f70ec202ea6b2cfcb0dea44947128d64856f0adc761c18f031a342a66cc1711c01315e66c930b17d9149e99f85ad09b50ade71882b71ea2126c6cd437d92ea3b0c29380131d8625d426d8c57029e4d2c1be850a9d93033c0534e57802625d48928e569d87004c4ba91251cae3a0476193c902f53b0e009912512ea395c3568bed19b2060a740c9750026449472b834c9ce73f2c37a86ab0ed62fb497292fa9acb48ac6b24e578d564d2c5f680dd018600941e991a89c8f06cc26d4e319b6e39a40cf8d268b9b173431b4e25876e4a026d5c0d101a63b3a6a6cef50d5e3baa66cc3b70b3e4a02654c213041a39c243dd441242a21ea5a4c139027e3612598cda9031a38824bac0131fa514a61db840a80773b0c7398da71d91004e857803b002603ec0a6811b001e1cdc2b4850707761d62184c3091c99149e2a284da86fb0ecc2054059a4b639aa01dc56909b615a4009803b00b205a435683b70d56039c3b5834d0da62d2202cc0130076108c1db87370e864cf43b586ad0da63e448c285071ca6106c09783d9078e1aac2b785271d0214a469983f51fa2027c33a834d0eaa059485082a1289a03bc121850506fa01644468b311ada018c91d437d8a0a32ac66c837d056e496c1d0821b18ba3f0465a82e119890df67128b3106f9223606480cf194d14a601d83b71c61149e37689750eb102ae15f80aa86bb14e451042b79a92062c6f2403b8d5a22341dd86d31f2246146d5888d00261dac35683bb0a0e25d48c2803b06921dfc15b834d0a52497215bc77f0e6e1d543b5810701220eec0b283151a9a4c2c7f890ab06ba10e201dc88d0eaa0eec39b80130ed61ab48c2850712ea041c1a4877f067e149c7f88e470a4a151c6548fd1056e0d34347803a9c8f22341dd8e31a30a060a293c5272851353639b87550ed6041c18a8ff12812123a654c7550b72186c0839139182a3f448c98936911b004c4468171195245dc7c886d3113622341e3877f26161ab421c9123075a0a8490b4ca98ade223400992f7261632a499e9071116d22362b780131f2243b43698ca90e6e1ab48ba888d0d560cfc38b8c15288235341e38439081a1c6c34789d30699353697b81829a3f43b421c46b98d723982654c01302d232a40b59219081532a68bb83431a3d004e2b4801280c739246db82e11c71004e3b586ad09b61b4c7c88013076e46143558063069a2d2657682a104b60ffa031c013076e141c0a6918502f5004e00980632616456c70083c71f221b4c0a7921902ee1c6ca2384388027136c39b8f910da6018c3569175078e004c1a182a10d1e05ec826840c8027018c35584db0e6e1b4c8ad8f910ed6004c7238e011c6210bc06188cf0776008c9698e568027018c1e386d322b63e440a7918524321c6c1c990fd0776004c205840d202a080c0ba868b036e07bc6df8ca919de327c6c98b4907b63aac63b8d2b826204ec6ea4b619ef62d82690c68f04d93446099813f1ba92bf66fe8dcd0d5e37ba32cc6592a911a4617182e11dc914066f08dc705b63752031d0af0ed61ab439b8afd0b3616642c985010a0605f40bf930b1a423e7c68880e500d20a541a4806315da1dfc38b86909a431cdc3aa834d0692018c072877f003235348a14d11a6161ab47cf80e50542316c12f895323da01ca682cd211a0a061c6954d059a2206146824afd95fa456c2b7854720e205fc985897a95fb4bf41a1856f15f94bf67c886ad1ca6347e2b791850776151c68f514381ca38a403191430eb201a4027841299bb039466e52dd92d224e429c895aa52b14e44ef52699a9e385c0c88dee9c83120c5b74987930e387a031c0e500c538c67188c9f030a49a472086af1bf933be6668cef0d5e338a85bc06b00ce14326c9cd931af942be2b484da9f3f38c485b8f9f0d5e42ba940d0d30a19364e6ce86af1b25347e8388d0f9e863b643578f529a03347c6878187030a34028c0ced91afa126c76550b79c62327c0c38d4e9f3f42dc64f4e019c024a02729c3b708ed391e35685bb0b7229546404e019c02345c0c58da89c03061c0c28d0a9b63037c0314d219b6234840c88e009c834a547064e03a4623d0a4bdd2dd230225ec7014e3f8c4e0202718cf9f1c750df672980610f3220cc40583011c62391c720837d1c7d3e1e0788f869acb1aac3b58bed119e030c32f80251082464c6b252fb919e030c32f8025235144fe04880ba8027)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c650380171415472e1d593baa22713948894f8b9f1640da8c1caaf13de2cd48b9ca37153245cc5974b078e1e444a544ca23160e07d4544478f89061e3a7d2c7211fe51a6e0fa83390d3616d4152872b23063e949a187fb09620baa5b6c73316d9460e34f8339054a460cac251a7a77a1d7a56cc697234d29fe53f801715b135a63048d689e533d446cd849b1e51469e39585572199106620c8af296432c84a2d4a3f8e562a1247ad443147d07960f288f4a2c70ce45b1514b90261a9c70351478d5250ea893c6f90eb541e63bd85b791a623448d385b6895b3c046ed84ad1e11401e73f863b18360ee421b4f358e721c5c93848b18e660aac45842b3847a0acc0e440c180820302792c65f0cce1b2277fc00f05a61be43ac4ee18dde1bdc3ac484b909617da76ac08524f93a7e0189147173d39a610682171d35399644680c71a4d393e44a83611d3d377e11f80a09b1313a4a224d83842e08647704d5f813a4b7a6aacb81182a2f82218c4311aa9283665e858719c510c650684309aab28347314cbb9976386a6a2c225056d18b60688217194918ae316862b010107060e08c5899e70ec4893408b810e022c6534cb399663882673c6c50d7e4eaa659ccb31db532ee7698f011dda339463c8d94996733b46cd8f0918f23bca652c24f05261bca63ccb9f23961bca5ecc53d12712da61da9130957b3c1c8a58ed8938703b436390048c0b198433486cc886339a42bd8e6088531afc946437181ca497480342fb9abe33ca15dd231057622545718573190e125463e42bba6760aec72e8ae285774a8c15d817d02fe4d3c985832e85774cec9518b6905763c0c7328f4902820bec1b883d90c0a05b467380cf03521f1c8309385015a10a46aa42fb9e9239940a082b9055a10c40b6934f19ce37d44b280cf0e8606a40398eef0f9249ac4038eb105c20bea218c2ad22c625921b8cf491cca0504302816d269e339c6fa80cf03521f1c3e4906110be41e479a8bd91cca339c067934f1bea3c0c1b889c325f610a612793c91da90dc6673876f048608e405280ad010a35549e4841f086248342148267157a1a341b84bd9a69e339c7328f0325f64f2420f8ed518f22f6412793111e491b0611c916a8c0b060c98585091a350aee99d8e5d057605b483892a3269e05743b783c7194a102c30286c1271d329622e80c31c61194665d8cb31949147e6a28ddf0316393a15dd2a30a3e0aec6c48efe8a3f2e0499d42bba67639745b48a5b0e2a2c7c570872b08f62bec0a99097254633848da88d110d2147c3288fa505760af46c1452f8a5e2b8a99dcb6924622a9c5708b1f15f60c445455335823218cc6174d89892e3622995c4ab073213d2990c55d15c148c65b492a307a248c429546d98db22f0298dc2a305a54a8e9518572a62b000c3e552778ebe1d6c38b9276a6134f241a65231a75225928c5c3b9246142ee1fb90ba8dc3048457e43718dc2462c21c8371261243b28c5d18b23d64c26015807703d50dde52d89e306422a9a108c37706ea01fc995420b84160844738530789363652982c25f158d4bfe10d9224a5fb3d2c6fb84af1e6d4a36362829925194bee9a78d1a98f31b8463c8fcea52b4a544e84b69a54615cc2384acf96d2504203cc079159d4baea8489c49e570e6c795441389ba104a525c9f31496290a941c14325054b9668a922ca547397495152b78cea024c16b4d1f9fb21d7a1c2c38516710dc61b886e100f2347a939ca9f15a211fc53e525f935e27148e289e8a4ab0cd419e8a0a8e9b1c8492a874ca14749cc8c586cc9ccf3234641858317c91e3e34b878f0a3d247e3b490a291b3236448f4471a4be399a235c47108d60202940c1c104464f52733ce671e9615f47a848d991b2398c2c08e60a03b1db480e525fa4be4a02946c0e7200d4a0673485831e99497e2bb85791cc5402e344900aa4b7197c33386cea36746cc7575253912a0d845ff8c1116fe43640ea50af8d4a116c8579082a4a3198c32d928d0d9137b644a8361017237b2326c54d0a6e11f43264e1d9bea52e470e522b9bd637f42f28dc6a3d3340c60a8101256d3c5e1cd83a11e2d0d761ae8a12a3cf0eec1db86cca35b342c13a8dc6a3530e5c1ce8f1685e72c341798b0ea2db0534a88514387760edc3684529876614a2633c89507420e54633510192c20d9c49650afa75610e2855c049009e10da83ec6a525c10fb61f686cea08f225c7b84ff78a6e2c2a615cc2b17c536c60248db09fdb0b746c24a01865a0ce45004fe39fc6065e7f68193032e342a7f6cd17033a36a27f1cd471bc206447094cf7871e454259dcf750a8d22be415837e865f0cbc59d88af031a33da7e8cbcb030a2eda68ecd1d191938c67618e309f3f32dc65a819319ad3b0e76191009ef7064c70f4de79e2237dc0ce8d589a3b392c8384cff872e379a59eccff1a392ace09c8ab28bcf14dc2f3432f82a62cf2188c32f0621173e36185ce9e83411c7ba4f1b8cfa3fda740d25323d139be098925e9caf08948d643c98792555a5c1c3cf1705124e06384929c4b19fc9f94e078d3245b26f4c1e5273507e610781f88dbb033c36e4de781a6479a6b2c6731cdd346e68d8de91ac9378e6f18b8f1bcd37e671c8dc7031634c26f4c18d031e341a6ecd24d051233826e2c04725d51996332866f087d360638b86310eb1) (ReplayFast.packedGroup 6 0x2f940e185f5083e028497741c398c22ea422a41bb803a168c1a640a9803a167c5cc401d8376393c331801d002222542dc865b0b7602a482886c9192e31d45ac899d07be0a6a0ddc179003a196c33180110e0616e42df80a923be414416a851a815300742d0834c803b06cc2a28c6d0aea004444a85b90b7600745cc816f0c5a06ec0e18bdb16824adc5dc8be307be40ac0438761048602a20e1c1bb034e1bca0ddc01120620ebc5d485bb0b72198c31b942120563d5c3568c6d0aea487c2778b9b23de2f3c0d3889506c247bc0dd81a917e61f1c1049061168a2eec0e18c088de72f7463685750b5e445c8048b4b173a47ba36ed2b7112a0d842dc8c3f18862efc49786dc8c5b2e640b7801d0aea00442dc89030de62d045ea8bb9164e2f443168bd28de72f74336865b04da250c63681a90f8e4184576898d19163a4c8f78045168a300c3798bba931b196c33186cd002216e42dd8fc3164230aa481c0110cc616e432d85bb0d9e18da28dc6c91f8d00762a2817902e215d42dc85bb0b7e00748ef890323ee4a7497a851a920716e42df91df01ca31b400886630b7602bca108c1f0c6e443c804930d23624bd45f28455912a00d40d3907285371d8455f41bb83762f3c0d487cb106211545fa41bb912a00d40309073108611545ed401d8022198c2dc865b0b761b3c31b8c8125da2cd2008c01d0022240c0b390350376400c14d85a5009601244c649038cd606ec44a83610536196c00e9003002216944818411009e012c2dc910118762f644168c45175a2e443d190811865240e80180110536169400e81bb0092012c52a429ba0060a6c0dd401d802206ec0ba87030b720b4c00e8b7f120529560b49035131b361c5e28bad03222dca322cba3125106ee4c680112006053c5e480eb076e02042d2865b112a0d8437a86ed007a1d648138221044a19140b98169172a311460e8c33181a2fe45c88bc5049606ea4c6c01117921bd43769003029e00f400881750b7e1c0c16985b902ee4c5c0f68b7f1eca400c0a784df1792168c29a84410dea1bb43ac902714aa42d41a3898d0652312c1bb8555199629c25aacb55188d2f265f88bc9180a004437a86ed0eb20eec0bb8e4f0b42151cab19184980b22541b08c0508122fc468e4bfb892a320a5aac8950b7232445aa8da717f53016008817517312fc60d98010977f22545f885c518912d2e5a5821b041e30125a5cc37041a303a36ec89518922d2c5df83a10db92bb644a8c411696070c5df450384263efa008c34d0dea1bb43ac8b4f0022400c14dc0491d0100461a686f50dda1d645a7900307762bb4281829b00222f2644a83610812347214dc70305a601cc0a6829a80230d3437a86ed0eb22d3c576865b200622541b0866b17924b2c20680112496052405881711b412f261a68b870a061bd43768759169e400c2dd85bf0b7a407c27f814d0a8e464c2f88bc8a03f0d3437a86ed0eb2400c1dd8c2f15d9140e1a686f50dda1d6480183bb15da140c6174c3b912a16e444d9101094e2f645c78c62984b09bc5ffc8950b72312c64b8b591b4e2ffa5a1c24b049e2d0a5cac89509362e5252ac59f0b7216ec3698a54970b04e409f8b8497932ea428dc89517ca31d45ff8b95179230ec109851b266509ae336865b04d622541b085b918492ea68048c06974b4c640c28fc3174a161c5d44bcd979a433c80f89e6a56f09bc44a85b92691093644a85b916962fc41268c48a523069c5e880d11681250e0d38bdb01b22f42494c8950b7224a41b3894298c3318444a51ef912a00d43cb907320c22f6c5dc936f16812f3e5e68209179d310e5ea814118852e6e8f78b9a97bb4adc9488bdc98db22541ce839f18d94c369869312973322541b08b98990f321c637857f17bd4d2e1128072a6932f345ea8b411b4e2f8a95bc14302822f4a5cdcbdd026e2e6a5cec04500862e725facc0904122fd212ec25d256d4d1e8a1850ca68b136c15d53438bca251a99cc3a727ad258658e89610c02258a612d0d9184a279a3ebc06b00d21282050c0a10fad057e1e0815e9e1f3c342c38f0ea4231af499c446b853a11aa280c50105ba0b8a7a3c135027e36da1f6c68707da19d2315c29f0cd21984617862b0d920ec4aae462385ae3d1c12041c58cc207143114e699cd2484299fcd61031633d299dc0e9054107ae8dc826722c23f740f552fb8d4a19d420b86cea5bf1d247a946919d521a446f052a39e0e3c042c08efca4671b4491986ce98c30e541cf8c60a51b00ac1b75273a4e62b4a938d44124e1368e1d283a31b4528561338a1504d94a268dc91610871135e38d84d68e9f1c84944874e9e9f3d3c79f527f841e2c42391c7270e4549f6695927ea443084c10d8e909b1f00c401a8d8ea3773bd46ce82c31d210b8e1718ea09f8f3abc5bf8a5e911b22347328cbc9e9f1abc7a742818d3e0a02506ca0d19c9188e31181fc93d719847e346238c4608124d8c9b1138e07d44f54e798436085473c50bf89ae3c643828cbe8e471c8c54a4f21856a042a78ec02d193642fa78cc6e90dde135a24ccd9709323d226b5cd6b1e3a3cf41d08f189ad70e8c7904ab3956646ec6b54e43a78648826b5ce43027604fc6b54f21873a0e947904f1d873e0e9c78e49bb89fe13f404049b9938226ec2a689b89c7f189471f527191fa136292ec22503cd)) (q (ReplayFast.packedGroup 6 0x2b6c5828a21230e3e821dec55b29a90ebe37891268743155c3c74369909610da1b0c4e921e908061528200815314dc054435d93b62d720e2d0a103890bf60518e6485ab0aac30f403f826a00fa168c55322e10a6e3908722838309640e040418082124a137c7111c4900ee133803a84db0e5c168426b8e66215a126c7130b9508560178c7684030ce464e41c380623afa0ddc76f20cd02a638890d080db151403640a186ba289a01fc20d05f900761098f768023004400e806b00ce028428781ba803b093401f801d029e02840088aca803b2e6400e8e4b0152028401f889506c246aa0d3c0d1194902860d9803f802216ec0d3804d009e1f5c01f90f1131500fe0d380110fae019c034806b0142007444a83610b72196c2dd85bf0386258401f8583040237b49ea850f00221f5c027804d112a16e42dd8bf7181617144b84201807e069c00885bb014216e40e189610a7a09ba01fc1a70142004416a803f094e42da0e1c1a700221f5c0258bb10092062c5ba403f80221f5c0278c67009613bc026803f003a225401a8bad181a318c6448133041e0d442f288af0f19069e050801d002222541b0826d038610241db8a6f003a070c44a83611bda09b40d380a10022196c2df820122f617f49ea925916fe3eb452f4201802222548bd829b09362e4a0d3c01d17be069c13680a1002222541b084db228245ec253829b12ca0ebc040871b076e318c6378c87008e0d444bc8bad0266080420482148403011c44a801d19120e8401a85bb0b7e0f7c5c78b5310561e341008af6842b225400e8c8907422f7c0d383610cc616e432d85bf04d61b3410a93d527b2090c5a990091696317210ac8950742007401a836116062fe41b4821510410ebe44a801d053632241d080350b7616fc097814d02922e446198bad01e2086c3dd82e10402303214dc011201909b600e80a10022399c4b241c3803a3474050c29b03860284331804f0cd601242cc843e814322542dc80a108da09b41b3897e81430b5400887d7009e013444a86f50cc602841d79299092a302c85343af912a125463f42d5a36e00443eb804f009a012c00e85bb19123034631909f26850a6e82c81c284df00442dc85bb126a24cc300893084db013c00887d7236e24a402685bb126a24cc2718c0a838709b412681bb0386196c33186cb076e30bc0a6911b20121152136c0110b7616e431b865b037641447ed426b802216ec2dc8761157e4444562424d849a198c32d86c9038700440e18eae849b06ec00890511205070e00885b90b762c820ddc89517f602a6646801d803a02a4008806700d6143c00e91b700221f5c027804d009616ec6418bb5131e489c63440a9803a013c02580110dea1c042a280a90fc2213c32240a98a8a004400e87d7009e012c03585b90b26165492891b7014224a45349299133a25da050d1b700221f5c027804b0b7216ec4a4897313024444534401d815206ec0ba80a1003a0044126918d169e00440e1424d837605e416a41c3a5da0ebc58e40a1837605d40e181bb015200740088895006a0d8437a87010cda1c0c2dc865b0b7e16f4376929102de09b429982d5231a028412693d503da3ebc5ee82070572045c2a3802d18e60f64041841f18ce134c6038797269e09bc3cd90610f92029c54081a90afa2d42126c66d0cb609b400885b905362d1c5aa824d1686279c135896485ab1c0c376870101521bd40dd816f0a660074727854684df225401a8c91186a495c63e426b912a4c742be90da838705e40ddc1c304d606ec25041c38cda196c135826d0376070c331865b0d960b52135c17704de02a413583bd0943446c6124455912a00d45f28c971822494c0d38b8507421f3489443bd8022198c3358b4f225e40c21d7cc9317ca15f4641426f8e061bb438080a90dea05c4299801d04de0ff42a3426f803a02a413583af04de198c32d86c8875f09bc2dc85bf23be0b52137c01120a22d3c927896484d702a400e86630cb609ac13786cb05aa070c92480e707fa394c5cc426f802216e42dd8fd90c6d09ae331865b0d9e00448d98c9318ea15fc5f240a984d60ef4054817502ee446c1378b4f17fd02a613583bd015205e40b78b4f184a2e1c5bd83ae815309ac88d8f73077a2d3c00e8455169e446c5bf8f730836319c5d480110cc605c41fe85f50846297c13f8d3b004202a42a343bd84d60ef40ba8f6525160d0c88d8b7f0e060b4c5258c52877b09ac00e889506c2146c250817902de4bcc36e8b87205604645bd8c710a8e31cc008889506c215ac21784db07791b7644a8361003a09ac7b284a125e605bc0bc851b00221b7459d84da8dbb09bc95b870300e61bcc6248e790db91bce5d283768943146c88d8f73094118b60108d3a8beb31245f18c3717fa2e4c5e381a7170a084c74f42d5992e004444a83610e0616e42dd90d905aa2dfc52e451b8022414496d896489430044331865b0a35115698b8bfe84d709ac0ba834c875f108c639429b8cda196c134889506c216e45e6426b97320044331865b069a09ac8f3933684d719b432d817704da00442dc85bb0c6e09ac0e1c7030b7216fc16981ec837700740088b99077645ec25040a996c23d0409640a1802216ec2dc86370cc6196c7ec86ce803b007405481bb169e167c2d185750cd619b42dd85bf02f205bc5ee929d1696) (ReplayFast.packedGroup 6 0x3ec43b98b0114c623541b3904713bd0f7e24483df1c5912a62a48a668927283c42888470a2604345c0447388e62e04a0d8119185d0f7e94f834d266a36ca19ac1d900e5045e08b83350a822a1c1ef8aa5002e430c58643df867e0d2219ac1170a8a0cd45668a9707be42d457843df8ab222244358853141e430c59a4335a16a15042a2853508fa430c19a8a7d15a22ad400b8a0f0ab22a7c42892ab23a50cd637d84190ab22224438904510d6214c436867b119e48c450786990dc629ea08bc541022e2c2c19a8b0d0a822c3c2a283df11aa2ae444b94911602220c33d8697150e470c56d85650b5e124c22086ef19e6288435a8fe1051217f426589de87bf2c3c39093cd14410cd62a0811709520cd21b2cbb316010cd65878aa5066a234c46a888f16161a5c1b285bd150d0d96587909715b611ec2ab875f0bfa0f7a19aca8716161a5c19a836515b6466452c82a71f2e15244b08fb3160a4244580811d0bfe224451044a98a82045c5858a8709a6235446987e7111e12a42deca210b72258458244a98ffa2c3c543909715b6288423d8557160a1b642544557950e46748848a5916da2c02254ca2115b62a1c19d8697160a0f7c34d94b127da17f452c84a913bd134e5438b0f16161a5c7cb854909a624bc2d782390db913ae0ac84ea88ab1c9c6d641178a8a14d408b84550aad117e2ad845f1111115622a9565153d115622a8aad152e2644a7344558d2e49542ad8ad908aa43343968729150a258454945578a8a2b4c08b8ab102aa2a74a738871208a227451d4489a53e0d343af81191c4d117e7fd88d7282108ae4798b28822f151429a81170456117c2ab8489152e2cd4386855b08fa22244988a708913156c22a445f88be29f456891c3156a15942e7445f904e222422a8ffb23462a5a22ac8891ff6235c2de422b8a8a2b4c08b897714ee151423e8541212e08ac22a8a97166a0c6453990f705de0a9451a833727ba117c2448b2c88ab425c22a854921ee152453b847d14762a7453c8b39066e0bbc152845f27ba12245994979a00229b2244c741071e4a9ca9a91c120024a1424486ef0046523c9358f8c88ab222443587fd10da223c51d8a9d14f22ce419b8455054a0bbc3938b3313320b9a115c4a1045525de2a28ad312ee0c642e74977822e25dc41389788b9f43dc15685ce92f32224436888f055a003c51d8a9d167255f45998f15200205bc7a249778456209e156854921ee173ea0d8b8100e60464111846484572224435885315ea2a745078b38822f151429a81170b9e08ac2abc55b140611f4413847d0d2e29f42ab8a50904f2a5c5088a4f0e5a0a9434f90788457209c2ad847d111208ac54b89fb12e71c5449846db86724332115c67b0d2e22247fd88d710da1dcc36d8f69045624ba413c8270ab61c5423e888912e624c454b497391123fec46b86970ee63e5c51f482793e627ec56c8a528b9f173c4138239125f159449790910d7625c61d7831e904f173c2b2882692c31594497c38f1165173e2a28ad30b9e24bc87b845f075e0d348728c7102de14240a8492f8a82425c08b847d0a9222244358a79125e1ce41a486a906522bd454e82a510a61ff43998121220a40ca497ca79153a1c542a4888910d611f48ea8b328b9f151408b8541212e173c413d0f70dbb469c1a645cf8a920c648108ad308fa0f04444886b1ff628ec41385cf0dba0cdc5214827911221b444b886b08fa29e454e882715064424594482793b22db488489e68b9f222443687e71ff621ac1e0847d0b9e1b7638a8b3323aa24bc11689c68b9f290c53694b11381045e3b78541212e15142ba8ca3055a4a7c5848349233a0d341ae816f023205e49d481170e3e499c194875f280e0c7c91e85cf044647e42fe8e271a2a08ac3348673047e070401686dd21ee3cbc2e0834f06be15241bc8827145e3eac8668ac8904f152418c902112c234144138d0092c311f41e0888910d63fec4298961141224bc54a496192c224bc7f38aee92c33f9c50d46d590d61cdc36a49438d321b8a49ac5690b5d24c61529188925f16d434e86568dc708cc87786e31ed124a623d8b6c9207268c18f48cf8812156457948afa1da38c235dcfeb209503860708e308023004435d4895802248421f6c01107d9224e00894da90af004497d437180220dc2427c01119cd0b2e00882ca9097004485d4429802210a2410c011215d1f86008901c8faf0044805425d802209723c7c01123d11e1600887848ef300448eb47618022305a391c01123351c1e0088fcc8e0700443bc43f180220fc2219c01108651c06008944c882b004420a46f580224092379c0111eb91bb60088ffe813f004404f46dd80224eaa367c01127691b260088b7c8127004404941078022041a33ac0112419109600884248cdb0044962466b802249121ffc01107fd0416008810487e700441f9466380223fc232dc011119d19160088fba8c3f00447f4460180223ed22fac0111f51172e00886748b7f004438345bd8d2e35bc44945bb94fe2a822dcd1e120fd16560fa8df88aaf1cb4299c2a50b6e3e5a28dc6610cd21b22277c4911669134e1de84a088131024586415f8ab6057a0ddc689047206ea250caf50ab22c3a249c33b0bae23544478493254e2c12249c60320fe288222ad57d147510265578af31532456451b43df950e))) (q (q (ReplayFast.packedGroup 6 0x1022238c569250e0b9c2cf8e7287570bac19f8343075618b434d84ee8757090419f841908f6009409087330d56024c155834312ca136c6c4855308e2236425a877d08362164400864703e217ec7a58ce117822c62174c2e90e8e12d2120c56f08ea127c12086ab2a0218444a086f707564aec916449fa7921012120c29f06860f7c19f954305321a8c1a1876b243e090223ac2eb067e0d0c2b185bd093e13bc14f829d25d211d40a685410bb511d62b184751131127e1a182eb0ac616f46ee801283bb1aac20285c703b90fce2ac8e4085e719ac8374025868613940129543053e188a012c4e5053e0d0c1f985751f124e8c23182f3250e00921f9c34305d6024c27283f30532281c54c89c5150e2a2c2a781550e1a03dc29b847d0912467c520886b10e22124822849f21de043498d43f3853a0a7c14c83f309a627145438a8b09122902272c09305d60d0c1948a9709ca281c8e88a870d360554545854f216a004c8ca90691fca1a7629b94f489cb2a5c175834309ca1a6e85a85690d3513964b2834301262a5c85a801315322a1427285531e9a398c2b78a8702aa386c98485091aa6062c8564093867e024c53d44d3a0aa1cdc269469b802616f2316c4630ad216b21b2c6dd0b61024e1b28093067e430c85a8737050e2ab4009875b0ebe1c5c2fe8aa3154e0b4442a888314162aa434c8b5e86cb024c39b82eb06860a6414f829d20aa0fcc1b284d3801e46540db8759029a23021f9cc5b05ce1b7462f436585320bac049905521260cfc1a1836515563e6c14e829f09a60fcc90f90b50c5a27d45238a4503ea04842708dc087e70a7c04982eb0ebe230439b875b0686423c19f834305321a8c3b590b504831424096817b02fa009c0108d3b04820fca269c9bb22b618b44fa8a47148a134c4da462d9396282c5548aa303ea073c0908db886cb4b3c14e829f05321a8c310943b107e4e7ca05871b029a008c3b180bb0ade0d92311c56f080a173e28483de89a707d434e822d09a61f9442982d08b7b0b9c2d545959c723adc0c4818f1c164c246984283884e1c0208ec21f07ed024e19f80930e7a2aac39f877d0e3e0d0c194811d05320a7c4e58aaf14162a8c11681f50d3a048426987e50ffa36b4524835d07bd047619f80930e7a2aac7cd8343065204741438aaf14162ab42ca8603017a0a0a08ec0930e7e0bac19f83430652047490f850922b616f2049c0931f9515b62188964812715b4451832906860cfc1758093243e04742de90b50a1116f65058aad0d322abc393828702fa05ec08b8aa70b7a097c05c82cf153e292489e8dad0ff222822dec0e5155a282c5578d1513a6272c66e8e29119247c2049d21f1f96228c0498f8905ce14240be4093955e228c14c86a3243e1dac55385bd0d0e173c3c7817b02fa024c1fe83f322ba188c1778a488b9f550c55b45bd853e0a6490f85db0b7a550c292812d0c5a05ea2dec9cb153e1a0c505822d243e0a1c552909d07823d6c55585bd02f634ec0118021245e4fa22dec5091a0613349f4456d867e2abc19f856d155616f455690b500262a8c09090ad250e2a9a2dec343067e15b455591250d4e16dca808e01053244943b58d031abe4fa4a059481084e22522dbc0df018610bc01192d28adb0cfc50581f50bc63e6c1a182870652165405e93c905063f2c2fe842f1c7248ac0c28e0a85d70cfc1a1804b0092013443e82eb155623942ca890485d70d0c1948919055621f40268049131623dc39881f50d3a08cc26987e50fc61ff440782eb1fca15b40c88d188aaf3e543ac4533954a277c1908a588a270b9c2d444d386920d3419490528997012c84a438788b61a1c1e592b90c7220841c3856b1f9d12a6009919489270ca48bb448b82fe05f4985921f12f5122611882a7064240a222ac721107a479481f4335855e0cd21fbd26b21090fae007873b16121d6427f88c087230fdc1f585ca804b2fb4061802501360e421efc8af12e90d96681817a860f2a1c586801715490b9e08b82e704fd0bce231893485cf118c2b490f684ff09fc17982e7070a2ce454e8541161e045c29a847321ee124c2b28af485cf09fc1ef811684ff0bcc2a08b0f08fa2a742a28ad3212e045c53c8715054a09fc59c82ef14760cdc9ee8b3305ce21ac18342e785de1c9c152847d0ffa214c5a682e7141e2ca40f8848b15e909fe1798a9d0a8a150408b8b0f08fa2b4c84b827f060f12a4444427f8e2a21b4435889723aa2ccc35086210e7209fc84d89f115062ca2179c5410a8a122422a85350a8a150408b848906ca0bcc254830708e643dc2658ad10926159455a44cb899628dc24985651431132e396869f0db50c1e23e872d09964954a9742f38a6a15142a0811709120d941798b0d08e6288487b869f09a6234c4299559060d0d961b28455950e29f454c87212ade281a1b2c72d06ca11f4254845514a2284c15285b72369115639684552ade27f222ac88908fa25ca1b2c72d15722964586833b05de0a94510869f09a6235446988970ffa115410082e729ee2c140f88d410bfa18641b244d389523e5a244c11707be045c2a0854509122a1c53e939f140e25645494489822e151429a872d091211f4231939f1c5a41b42a484d30a662942269c72d06764332265c86f153d122639681170a82151455c8a5908c64e7c716906d0a92) (ReplayFast.packedGroup 6 0x19c03584a7095e12c46a98d5b226e012c685804f1a9612bc6a984a7009a024c698820d026a019c03584471012142c3a182fe888f013c6a58d4f072e0134025809311b6342c2588d5b095e354c698820d026a0b344a6879d1a4e166c484844d088e243c83e89068413013469882090096342c09a809308d233d44a982b903aa1f3440282f888d30b0c22bc7bd1cdd107610682e10f750dae3c3817a8083107471d836b1b9a010c0208e0d252e065476d8ec1026a127c0b98ccd005e108c7678dab08d2115c3d2879b1b3e39a485c8edd037e43e2234c0411c1a107471d849f02e6333404381751db211a4767449f883a38ec1b58041252e127c9858ccc893f35f420e8e3b06d601046e68e0d1d8203d476382c121021ed426581ab093e48ea265c41d1c760dac02092971b9a383476081951db60b8474d842324d63b3c6d58e7708ae487224fcd7d083a38ec1b58041252e37347068ec11d8e42043da87a701ba01241038e692172086c02a80811dba090c992861d1a89010620e8e3b09ca107471d836b1b9a010476d819f1a6e132c6be849f009214d424b91811da6053c1d985810a1e0d6490b4041883a38ec0b48ccd1d8e0dac6e681671afa04c401885fb0b6e3b348c08041084634dc04280c71d8242043da87a709d6029c0528edd07b2090c72b83da8083107471d81ab0c463b4c2fd816723020ecc2c084a7035e05a4666836b1b9a35f409885b71d9a3b3c1cb92c71a6e010410387ad1cd1188e20e8e3b02ce35f42fd86228b6f16dc2fdc41d219516de76c841d1c76059c6be84971da612fc2c0c41d1c76127c90c918087930b049b3908086e70504a6b436b828e412c90f8d7d06d604ec760436b9d82487c1b58ecf06e60edc1d8901886e738342c087af10560dac76780eb028e012c24f808106e63b2c1e486d3094e13145c78ecc87930dcc90f901886e7051c09583c91c1a3b4c0a3804b06d63b3c0758081040e16043da921f1afa00c42fd8373099a3b34023879d0b6e188e24b8ed88b6f108c0bb85b71a6d17ee769849f1db6171c4b285771db20fd4832836e8b8f1cec3ad8f5f11650f260a3804b06d63b3c0758081040e38342c087b71016487c6be849f0a1e1d0c1e483008b03487c6be8b9f1d8d0dae90f8d7d1d823b1c0378e0d173e47642e384c31da61ee443284cd1d9a0e64253849f027645bc2c08ed9008e012c0a38127005200845f087b50f4e06bc0bb8ccd01a6021c0528e9f26b2090c1b58eca8b8f051c0378e0d024e008476d8199273234da2dbc0c7199913ae10d8b10893f06cc24f44e582d63b62265c19502ce383224fc41d1c7511a66d5935688af0e5c954441d83460d32206c4e91f7d0f261608ec686e70e6420d8ecc86d70dac8ab8b6919510dae106821b24424b6475c42fba2d23652097c1a30d72161ca81406d8dda08e444f806d03b600ac05c868f0cce04bc2a28468825f199c036923d202e4f2496a8239113e06fc0ed802b01720f640d68243025e448c91f816f02d6485447e837328823264697807d0726049c3af8ab312ca37e402c820f18ba2832097d017067e0d0c80b86bf0472227c11180b90d1e1dbc71b84570842107431d812f06e64a6a097c239113e405c11180ed010234bc71e80b907b2090c0b783f5195638c428481490d7616544b2812f05fa02b43d282fb1e9a3bcc9528f5485f715542a78a88825f33b465e857d19c901b680b8e3d01721a3c0d6823923fa35943bc806d093e410c0ae93c91f7a00b41b5840d0822132c0b7816b226a0cfc09786ef079104be1b58cab0d1e10341ec823904861dbc1818f830772389c71b8b830842107409792c915c614246df874319fa2cf432882fb1c8a349471a8e5b1caa031c1ca8fc105c236d217dc0cf05f602b498091fe89971c141e4c41d0791127e80b81ad208602e411c91fd0ef21a3c3b78f6d21ca0d0c378817f02f63f0c08d90fb00fa0ebc24f83f51c6e4b4224fc68f247e0dac01693970e0625d20d6c2b502b24392036cd651fba08e444f9017044602e40368545035a19640bf836b09d5121e35490010b963ff482b447583e207d48008b2e88e3164c17342eb8d8e16c213ec4f90ebe1594319827d0c6a06c427c956c84fb13e42b284ca848325fc4ad88f31271036e25e84bb090e121425c86fd09fa1cec27f8db109f2129c21a8673078e2c5c83885471e863b6479b8f271bee37148d480d9171e00d4416883320c2036c1038061026a3bc206dc4ff09fa036c55e931119d5056e1dd815b0101024e69882e11a15009612087372a020904049802505560bac19f834304fa11c423a90ef093e2042269c5491fa5127e39b90c3216a3f4c570854915cd11d60498343067e0bac012824104fa430c513447181260d0c19f82eb004a090413e90c315f509f613e84710e6e1da458590b515b6004c399847b05a246543ad885114b21c5c5f48b0088e315d40aa854f081233848cf886b10a6457c85a8a188813153c20443ab8d3a43ba13ec57505324b3c2a4827d0756102629b9166875733844d7823122c909f65108299053e0a74269853320aa4b3c35185750e6e1da4143827d17d6204485a83ab1146102482d85b72816340c3b1854720e225ea204ca5715ae24a457f43ab9a3e4292120d0b50482009404982eb067e0d0c20c83ab0a6a11c44b28553002e)) (q (ReplayFast.packedGroup 6 0x13600a8c30809700546174049802a30b2016c0151851007e00a802c8037005404040198d2e0f4a00ac01f11ee1a7c00c804d0e560cf43bd88d1009e249c40788d500360054231899708b224e433d81b30ee2012402586e312b615841a0851e809f21a400d801508b200647fc85fa8033007c2ad801f0aba152400d81b300320124025893d0a8209ec68d401b92d2007c026855100360cbc4c5903711a6214c1688918809b00644a8401b8032254400f801b00321cac2a4896509f6019c00a917d0882012402582091be6062c0ce8f7f0b1d006e00c896509f6019c00a917d003e15547a6401980ce013c025806b0032135400d85a9003625a4027804b0032135426f801f002a11044ad854d009a0cbc4c58d871f15013600d804f0096006444284d48037012c00c8049036638c200cc019036625a400d81a30a920054220804d11ae1e442c6856b11164b72026c969003e439c48c401b803206cc00f804d002a40042a4899311ae1e440d18441003616344b4401b803200540358065036611dcab08d8680330efc2b2801500ca108420b83a105fa0064ab0801b02ca187c3b78049009601a4150834b062e172c1fd8d87116d0efe00a845b0743159417e856b25ba4bdc024804b116d0bf602482fc865f1aa4027804d234109ee00a84590a6a254449c8f790a76256a120c16d2aa9007e00f89a90366013c00d80190092012c2b4864f0c220cfc0b2832e803f26a400a801f08b6013c02486110a8e090200fc04f0092184485a887d00ce019400d801f00d201ac44d848f07420efc798827a877f1dac39b83af20bd0e8603580690c7609ee44d804f009a25a44c5895109c23cca120c04f009242d4308827b12d2265c4a88013128a090213dc04f0092184485a80150882116c0248209009624e44b4895112b64b74454854b1bee404c0c5903a8483013c02592fc832f04d420e40158482265c00a804d0092012c13d8915032e38c46fc8e010a4a12cc1df88f6832f0054120827b074224540248209009e0134025816b02ea05dc0cb8fe324d20d0c0668e6923e6010469586af0926110c1cb844b125a1ec48a8896289270124104804b257e32d40c88cb687430124027804b09261ae41d091511275124e0278065009223e43388915009605ac7f19269068624ec0209015051223821d0c04d0092012c48e8df884f700544d4804b009209040d98e31009a37e4700815300920824032806911ee15842b2827512b6254402083a105420f048fa8938802b09040278049086e124c13d801500ce01940268049009601a403586ab0ade15c42f08d671fc649a401280410c42111455a89070c3a239a310c04d0092012c49f890911da187609091ac892700540338065009601a40358923215615bc2b889571292359c937890e877f262c0fa8918802b09ec19f861d077e187419f801510fa258c85586ab0ade15c43c189550bc2251c39b89330252260a00ac33f002a124c02691788c3b0cfc00a849310fa01344c0917911dd005619f890f10fa01a403588e30d561e0c39b863f0029124e30e8493066e243a249c61d065221f4034806b092618fc19b801590fa01340248911002a243230ec32911de0efe85586ab0ade15c42b487830bc223ac47488ed0e6e239c09488f084f715a485540158c06005213bc2890081090612080490412013402588f704ee09e40ce8dc684ef012402785f707a2256c3b388f7077e222c49c86a521561524104804d18a23aa413d82772842237c34186571ff617ea120c04f009209042a4843684830904024804f0d4a42f401289a884830904194888b0092013c2fb83d1134220f446888690bf724e4444895a8483222c027804906d217dc2fe862907a209022f0c04f00924b822dbc6a9234116a647f850e89f703dc270894a896740042b9448787a214ac0b5958288cb0d0c96391b922c210ea22ec73d096510d60bf940503050886a8a8f0881b71d043549001238252dc11083bb01b613ec2d484650102418c21a80df24b5036e06d87e9029247049f186a92382400411080db0fd205243aa845d130a1994179445d886a19bc37a40dba3820eec80082210e821aa4a5b848727c6020431084bd01b611744c293bb1c61121e25e86fd0d5201d40a78487086a10dc32f865a890f36bc8e08fd90dfa1bbc8e0948f21a60f1c345848681b71bbc06d84368b53470480082210e821aa4a5b84f921ae13ec8df8465086a231c32f8aeb24d61bbc2f040e781ce02ea28bc3c70a2d16060078e6d0b7d08de34782370b95145e34785ca89d7487c0c044e585561cb43a844cb8a9a21b446a8b570a2d12c608b85a8894304fc06a911c893f2c3c250888888d3392470781891de5115e92a90c4889b3c3c7284447902e40f2219c099086501e680091c100f244c2179c2f3098e456a1c3c65d070e15ca158c2b105a50bfe0b78d588413082469e42fd80963802104c04d0096342c04982ff089a082422b8cf48413012c685820902e605b469381851a2d0826653802f05fe013c6a5801f088e0bf4234839b072a35746a4921526c234b42e0820888d31134026804b012634c41068d0b026a0b349974447889a0bfc026804b0126342c09a81671a2e03d409187c310163e9c223444d889a33d41608d42889b0ae44a94447832601041a18d4685ff012c685804f1a96) (q (ReplayFast.packedGroup 6 0x49ac75241cd9dc63134106821704363a9476381cd1e150b2602382cd01eb10bc77d40a9826a010c10980330396059c0b98e1119aa03d415481970f2e3a9483080a906f90aa606980c70551095e01983b304ae393415e8043059205342858743030a384407d811b1dc60ae428142dfa5420c22164c3b304ae393415e82c79b16072c7719075243a3e3a15ec0d701920aa677e826f8846350a12bc59b23090956784825382ce0654708424d82d63842122c223255908c606b839726e908be1ea807283ff1ab486941f3808e0e64250404d844601320e7c3b70b4a46120e6d21500521c8a0cec7390e82142a0abd3870a0d023e0478b8a827b089c0ce4111876e484a054c21f0099017e098803100860e6486e400381ae000a004c04304260b0c8d7811300be1ed40049264811332d4653818b197901462e0805101121a1c054846d0a8a253a085c10b003d02a602880890d0e1a9422d80a901720a64a768a150d9902a602880890a22170408880a9163d044645c857302221dbc367823f047a01a422d868711fa0e24266902f1872007c0bc81711e4104463b78687078e2082054ca7902222ac2044c0a9011201440368ab0815327c40548f7d166d02a653c89f10d0217045328b3714761a640548b1f027a2ccc7c2926312d904f62d98b370ece04f44528a9d054a3c6c2fe91c115ea152c270826a827b11f43b3813d153902a64f880a9147608b459b8a79039e1a0423e85c114ca01443b38157153a028c98f8255166604f43ee41578a8a06cc21a8364827b20a45b68bab29b22bd2054ca79166e2ce423e85b30ece182445d8a9c811329e459b808900a20c0c2e08a65091a27c415383d9046250c40544111891227c2054c231039e19e4153887f0fb61fcc7cc8bab04a60b244d3860b0c1a04440ab408980a2055423e8a7914760a9c877881523ea3fec8818b1e80a3022453c847d15a601442fe87670a222ccc54e91c115ea2db4435849e811311f4569853b14f20144054808904720f043b385ff20d604f4a298689166d04f638985b30f420a9454e408995622b4c0f98845106a01440ff85c514f207342e18033054e02a41218713078211f429d91c9094604f424e83e501a60b141d389a70f2e418498180a501124f920ffc1f310fe313c56941f395a6404ca73415784620c8415381cf0d0211f4389879b0f4a055c0f982570fba1f6c3fa891f101a0b1c936874505be21020f9c1f3014d055e1188321054e073c340871315ca1f7c0ab80a683e70c8404383c5061d02a653c8ad303e627c40e7867f01522c7a0f9c9f115a606cc53c81cf0a762a0c5d0888702a620e4426826e80a30144569410f8ab20d8a028c8f30ab214ec53c87130782167422080510d5a11f454684df11e61524087851d01ed043e3b3847d177a23cc29d8a8d0e260f042ce80d3088a0e8c5d9887f202651d4443884d094604f41b3810f010e11042a487f10b6613d4431885b10ba21944159061014a066c0ca81f303fe1e7c15282a9045e0e041a9891b0f1508be5d9887f0cf209120ffcbb309ea218c43f86790d5a1b7c0ff822f0e6a091634a93a5048a5292117c4df05da4e4c28e896a83e720ac3fc86790492093415e82c1274a1cd41c082e506a601143c581f300c10146569847d14f21c4c1e0853b177a23cc5d98a8d0b3a221c1d1857b109a04f4028869b10c215648b7405194f22ecc443884d177a14ec23e8713027a23cc54683c10b3a15ec1d180d3005e01444d386fe80a329e45d98bbd10fe404ca3a853b08fa23cc54683c10e2616742bd83a301a6014498187ab1086114a028c7670b6611f41e083670cfe2ef44798a790e2614ec2ce8bb310fe221c54683a30af621348099475010e128c08781cd040e1524069802f0b82090c0f78453107601443ca869311ea52bc34e4051840e090c0f78051045e1e2ca57834f06ea1a760d98e2a8d37034c41884528a3b06cc258413d88fa14ec1b384a3027a1272187c47d04620a9c572830f1026205444b8ffb1ee2126c28e45bb92ca153c2a985ba8d070a248b1466f8626019a238c59708e119ae454886b10a6457a13dc67b088a2daa059c0b304f50e2e354838a8ccf3c6420d89248ccb14dc29e8a4c8cbf15cc26685f68caf005c54b46458c8a046a328d1c1156918fe0ed80808c7706cc316463588c2006a2b3c56722a5036e2b2838f01b518ce1d183a71e59160614f852086170aac1854015802a1602258c0150961056e00a815a88e300542384513802a144a2dec0150b79155e00a855680db0054036462d802a1a6a13fc01504fd0fae00a83ea822f005408b42e7802a0b9a239c01508e506ee00a81ba8c570054315446b802a11aa132c01504c9188e00a93448c43005471f461f802a26ea30ec0151e39184600a90be8bf700546aa42bb802a0aea2f8c0150f1d06c600a81b08bc3005490b41b5802a06d22d4c0151f29163e00a8bd68a8300544b3403d802a00f2296c0151311148600a88c08a3f00547b044fb802a1bca249c0151eb1123e00a954e883b005474343fb802a14b21e9c01527810efe00a8d648477005411d4271802a09c21d0c0151cb90d2e00a8e3c865f00542f842fd802a389a13dc0151afd082600a8520833b00548164081802a33e2035c015197d01a600a8c9a80cf005463d4065802a31c2027c01518b5) (ReplayFast.packedGroup 6 0x5bc783858302da3354017830908464f2477e80410746035a01fce4d0006376c09c81f31df20ecc07c80d50b323bf472681410b2605340018ddb0266010c0b6888119aa10d401782b9043a142c77181cd0e86088466d819d24ce3c2c7ce83a51d4a1e64405803e84430ecc0a6850b001e000c6ed8c4d0eb20b2c9008e831df60e5c12b421d81f203ec00184c10abe1b2489c830883e739340018ddb048a03e406a85991dfa164c1ce80351c9a15d40018ddb008605fc18493c90082035e2508ee281ab000c6ed8e4d043a3b8c72680d51dfa035c78381f312ca05340018ddb0266010c11081570ea60e4c1d98f0b1df2086c01a83dd26e9088606a8efd1e0e07cc0a680031bb6393409980430442141c82683ad07763be477d8f0b006a0f7410d82308443393406a8efd01ae07cc4b2814d01f2000c6ed8133008612fc27e81851df638441cb816d19aa10d4017800f223a1d6416f8ec681ab07cc4b28dd3029a03e40018ddb1c9a04cc62683b70a0e055c25c8ee301aa43ec07d813881ab053415c800f059600f402090b901aa12020f9c14d1c9a088478385851dfa0edc0ab80f90a1e0b2466a84350846003c01e81f28593000c6ed8e4d048b05b409c42219c9a000c6ed821d82de04e60c28e1081f3000c6ed8e4d014f0634784400b9e0e3c0424a8ef88007002c07c8e4d014e3c24001857f0af215f477e8f071e0205240884003800604e4780414181ae088477e400381f2029c26f85bd01f239340a084df0016029c7848dd312ca4d3c6c59513092e3c1c0238efb073212ac995885b10c220ac418838106f60d3c5c480031df9011e7e78f5f240217bc8a3400b81f239340538f09008e04e4780857d00163bec268821d1ba6544c7e18b09163908760538f0901f2393409c8f010afa011c10e400b81f2393409c8f010282029c784857d008e129c1cc916f10b621744159061171e0dec77c834f0016091477e83b106de39341ec83f91d923352122c4a702723c041cc80f91c9a050402380a71e1215f48b7885b10560e041bd834f171e3be443088310007035c0018453089e181c1ec94611e1508562f28ea4827303e472680a71e124ca40c48e10808f129c07c8e4d014e15d410a8efd0b5e035c2628efb008e0e5c90f8d8b006204e4164937500c20f644198244859303e405382150b5e13dc0a48f09040e5454660804104b7085c7714245a7024d4477c834f28ed085607c80a7042a16ac2318116842b167c90f93290429088606a80cf01923b1c66a8d4308b2096a10ac17d01f308840b38e1101f23c0410a8efd0746029c784857b02ea05cc7838cd507c24de2110c1b301f2085405391d91e023bf4784857b2a2608762e38964842b085407c8175229200a45c49512842b03e490f82208337107c77d414782d60d4a07cc1b3028e313416484a7098a131c25e8efb008e01bc708819b076e03ac49091490052009c010810301f200541b38d8b1df20e54771813b048a0d0c020837526663a0c24d821d0a1e3c1c752905f02ee07b466a824304290dd63d7882b171d091677b83471df615046508e29009a4b5c7718f0b1d4a41d416d8a3c8337029c16484c51df63bf41cb806f008e12f426384a7028e3134837921f0052040c6c5803103360d0c02080d906ce3be45c788331dc6091409d806086cf0ecca20905f0a1d066e7848e1103363bda164c2c925650d9611290748593471c70880a71e120b2406e91b086c7121c57142c98332350a053c8a3014d0916771820d042e084c7528ec7048a3a0a0e1c1c324323be2053c0a705920aa466a42c986c605dc0b982219b160d4c780414388463bf2053cf0106c6029c66a817306c605dc78384971b15029e78080a71df61334110934f005e3b8c78081432a260b2421781cd26ba350c3cb83d92789029e1b28e11010e00bc7718f0102860d8c023839906ce2d943ce87990f4a1ed44129303014e090c1ec921f1b16544c24b9333295a3c1c74182b90b2e47e410892d901ee3c2c2e08ea50bca184a1b3d21f039a544a1b2c06f06c70d8c2848e4d06ca228c8528e11030e09ba1b2c3671df610bc1b38efb06ea3c041108e4d06c60af4166934f06c90dd61b38efb267a38447268187085e350a1b3c8a306c64d3c78083991c9a011c15e83659b1600c47268f010282544c83981cd9dc6084c0e643639c9a0af426184cd099e3c0477d80470732487c6c580311dc60d9466a83670942125c7638f0706ea0d8ca8941cd839a3a0a1bacc4d07b2544c1fa84011dfa33fc3818d4286cf3c041cc80471c9a05042ba90a50b063c1c1ba836707ea544a1bad0a5084607ca1b3cee31b1600c44e180ed1e16551c10d8799104a544ca7491eb0b821ab430b4365a43e130c7808e4d099e0d94852858308463c1c6a18171030e38421b2cd8b1e02125c783951308060d8e93b856512c90d4e24b8f0684430e8c20d8efc83e7350c7268ee30082061c18482211c2207cc752827502024cc47808d43042e393409f922f1df60e6406041f382024cc47808e4d00820214051802f042e0354825922f1df62d940f987a50aea42949c280a507b2090c1ed90d30ffe3eba187c1951e11098e08b85aa84b747dc626825b04c61092176c4231e11025e08690751dc6376c7268309031a3c241728e6f094e025c98580c31f22164c0c142e585c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef206bc2fd0b1e1d7a06ac5010d2101861a180d700c24b540548fbd0d2102a603780a880c3035c1a18ee50006035c06a834300c2044c1608a4880c30354160813b01f2035c1a18103023e01849358fbd1d0a009c0dc82132292378484087b50f6e1f4440592470602090c23f848c80c30b0409d8ea900c208340fa806f23b2384c5cf87b710160c0423f8978823f41247cd8ea903ea29aa081c0d70686044a07cc0d701aa0d0c07c80030206044e08e809700c1040e16089fc81f3035c1a18ee481af03a41a180d701f2000c089806f2292008408180c306363a847078d3d060a09e450541138686035c07c82e31ba903e67de8f9b25aa412450090c481eb36f41288cb481af035406b82c10005035e16d82dd0686035c5c092d513e63ef419b89ff239e01bc6e340d7865a03d206ac0d501ae0b6c6c240d59aee0d0c6c6800b01aa01bc6b183050686428418e80f5866e282a06bc3431b1903561a18d8d1fda3582069c33d066e2a6a030c0611bc102a618d82b52291029e38286f909ae1e0204bd21f05624522030c2e11d51017e77892df1e950136317875e808f02e41338ff507860ec4032403f877644c2001c0031bb6011c0058e4d057a029a005c0470006376c0058d43018e06440998cd4801700fc780800b1b16051c01f8f010016362c0018ddb1c220654784804d02ee0d4a026c04719aa034c0a14047808e350c01f8f010006376c0058d8b061206440a38e10808f011c01f8f01009a3c242bd8efd00be0e640cd405f807e3c04023804d1e1215ec77e85771e0e000c2568ddb0016362c09880310086544c1fa8b89039a4d741a7878d26ca3bea026c03f1e0204e4023803f085e3bec2118efd214a4a8c0b580dd007e3c040018ddb095e002c6c581310062010c708817719aa013402f807f076a3c2c0618023039a1e3441581fd042a0e0202fc04d008e00fc780800b1b16000c6ed81cd0062021c02f834f04d9017e01893d726d5013601f800b2a25011e01f8f01008e3bec0058d8b092e3c1c0018ddb009a39340c28e1106124f24020825b00be0b9c07b404d807e3c040058d8b092e3c1c12680471df600fc780800b1b16125c78395130006376c026859701ee073402f404d80060c3c6ed4047807e3c040058d8b008e125c783951326ba0f641fa8efd074648dc01f8f010006376c0058d8b026200c43df885f27ae39bc27a82f11dc5011e01f8f010006376c2578efb094e002ca8984e3009a011c58e404d807e3c040018ddb095e3bec0058d8b2a26125ca01935c807f00d401f8e4d028215d40018ddb0016362c098803100860c240c28e112792010412d9073007e39340018ddb009a3bf40c68f0906120e5c07a403f836600d601a8efd0006376c01f8e4d0612061470893c9008201847c8825b0006376c726818d1e12061470884bf1df639340018ddb0016362c0988031129a1ed43e08097022501860018ddb1c9a0c240c290ed1c2100fe0a780351dfa002c6c5803f1e0e126c77c83b3230a143c054806101a6033466a930b1a8502a61d9814f000653f406e8359003501860058d8b007e3c1c24d8ef90766461425380351dfa000c6ed80f1026200c49b68efb072e01840e687ba80c34db401a8efd1df60e5c00580031bb63b8c16382e51d0500fe01a8efd0006376c0058d8b026200c4021816b02ee384466a81950326034c7848ef726da0d0c77d80411dc60e5c10b82c70f3a070c74187c1094e0b947374035807e00d4708403f809a05ac026816919aa00fc03083d9076e03ac0a7801b040e000c6ed800b1b1604c401892c71a8653f40639385097e1e9477d87b3244a044c1b28f0a80c325bc783404d9c9a000c6ed8309031a0bb201fc03f039e108c0018308807f3c240018ddb039e0634726400b807e06740058efd006b000c6ed8195032209bc784400b807e002c06e8d4303e6384400181911bb5002e01a81f31c221104005803f02ea01342cd8173209a335477c840b1e3e021c069839d26b22ad4830803f02e63354017814b0006376c021811f03261e5c77b82070686006c02083bb1b050136001821c806b00fc0ba80f91e020e8c66a80d31e0e0f8422092a303e638449aa87a510be000c6ed8f01026e00fc0d9896522de125406a8ef88053008408d400b806a00a401f8175001500d60148ef9006a0eb477d8351076e3bf41c9803f02ce3844253817319aa021c9219358806b00fc0b38e1100523be401a84a70006376c02181751e0e05cc66a83e3032a3c2406b82a91dc602a49aa81351d061e943cd804d042e0102014c03f0006376c03081671c2200a42cd830e8053313401f8061076605d478381670296000c6ed916d02ae09540b984b9044200a41ab90fb0a62003c16587590a82099c1ed924c844305cc1d98175288251dc43d87171b024e0c38383d3079a0052030c00300c20876784803f04a6376a0f9c167007d06760b38e1080c3000c6ed803f02ce3844030819d032209ba0cec03f02ea4a8a030c03f02ce384407c8cd50006376c78084a70322064c6a18ef70aca00fc09c802f0006376c09b804322de0d0c43284231b56073403041398746050a099c1691c2103e60b9803e81af0e7c1ca8f01097e3bea01fce4d007e384400181851bb5035678080031bb6129c25780471df500fe01f8f0101f2000c6ed8e4d0086) (ReplayFast.packedGroup 6 0xb84777419383661bc405482ad0df24c2c2ab875900da09c48c582251c8502a611c8d2103260674054834d0b42151a054c19b032602a421a41b7836e3c0a054c23904ce45140c9814f03360b64aaa91b9015206bc7b140a980aa064c05481c3035e08e4aaa8d211ca647b4232831e8387066c0c981b3086906760b084928327067405482392aaa34840e681c30962066c0c941cd84ce08e491e9407063e07ac11294bc8387070c0ce80a904720ebc69185a6838702a411c8d21228a099c1d7831f02c2059c0b58b81042241c4a91419d815206743af41b79b2e0b04777419d84ce08941dc82392aaa34841a681b12775066e1a680a92742059ca034159842e083474b410794b22a1c1778b0c815308e405486f91ede0c7caaa8d2122c246e41a692c7036611948e5843e816f366c6fd8ef31f0e3ada054c2392aaa451413391b9020e0b6405b86370152066c90f81591eaa37f40ca8e2282b3431c0cd4107833605640db8266815308e4aaa91b9228a099c3b785fd033a02dc2f982d9037e003ca0386c9020e0d6c05441b7a80e0764364811902de059c0ae806928c6188a0cec2392aaa4514590419b847255548a2826723722e0416c80b70c6e0d340d6819b2292000c6fe80411dea3ae47c38d9c8337099c8a291b9047255545c082d9016e2c820acd1b9067e05620c1c06f243e060a0c9c1930742060c90f907128f601d48768d1a832705842a34159aa5a44d20a8d3c9116d051e58f8f9315a5012e0a6804b07760a742c7829f0e360da20a1caf9064504e609c95228283010c9574139892e4faa09bc2e70b61036606c80d119c5045e2cf85a3022d046e86988d881ff116ca7440fd8d4a196a06bc0610b5201840da804f0ebe450c85a918480c30d34027c04f004a1fda027c29d00160a7c32e804f00c2035c1c3863881d303c47b540d781d2002c14f829d009e197406b80fd0852151c02a8b23068103f607f80e900160a7c14e804f053203f402585811dc23c943af851b21121c6c1d98547107e176410181ef23da07241978055063e0d0207ec0d701d20184005829f053a013c14c807d0a8e01541a08161247a05ec24981fd23ee34ec291905b256a17da06bc29d053203f49de8b7101ad03f607f80e900160a7c14e804f00c205bc2a380550682124c9a7865d01fa1b0c3818e0081fb2dc428d811b01fa0c7a07fc0e9053a03fc08c816f00aa035c2c083410a36265207fc29d053203fa099c769116104961e3884a823f00ac1c5411d873218ca02ac055068d04563b3826a8207257c80340f38ece1932049c0931a7903a6005829f053a013c03080e9020610d4079817d0bb60e1c2e7411382b20d02079c29f0532053487d80f324c1040e005829f053a03a402780610532003c07f814d209a012c2c080d70e3603cc2ec87591e4a499c9ec817f261217da07fc1b70c523bfa079c687053a012c06b83b3288e3192074c00b053e0a7402780610575013e027827f05d61d7a054c15d003d021e1c184d880c3002c1a4829f053a187c3af8521273e55fc36186c70d7a0ebc39d909b05320fac669865d00c2049432d80a90ce610ea030c29d053e187c9cf875f2afe14841d7873b21360a641f58cd30cba018445a8341010e0c5c054c895039200b2043c29f053a187c3af8521275201844568341116a1b0c32e86bd0cb61b1c1d7873b04fa0c7c91e8673047e197c00f835f227649da030c29d053e187c3af865d0a421cec84d800b099a054447e842717060d0444a823d047e045400f405580160d2200ecb2900a22c3a005c01d00c206cc5458a870a6e002a00ec01d01520772005c0a90016025c5bd81ab00aa00741a181dd010d02a60058097003a1dac1a1817502d60b4c7f186f90f09021e7888de71bee44e47bd400b810e0074005806103660d0c07492d5239e0ccc9ef816702d205ac5458a870a6e02a2074c08700160184055c9c514f60c845204087801601840748343010e03fc52080f91dca03cc160825f1b1a335c90f817502ce02aa07fc01d068644d437c9174810f01841a1801d20923e6c0d5800b0572015404b808701f329ec1988a06815303546758e8d04a226ca00ec0a901fe0d0c00e81b301d203e47b6863d207201b40b590711bcd03fe02a814b170103e61a180a925aa002c0308a9d035601549ef8a41094a03ce77282bf1d0902a600e8061068602a415c800b023a115c043c0e91dca37847548043026a083417c880510161e8c3e690811b1a052c0b9817502ce335c78891191d0a088c043801b05420e4c23086771e1902a600e800b00c206cc0748343153a06ac054817302ea059c07992551f3e3b94055cf11010f384c0438de118aa090c0ca8fe31e26030c3818423004609847868fbd1d0a0f840558ea881e70ddc2aa92551fc63c4c709842b01fe14cc0aa8a7a815301840058a9d068649547728d8d0582290202ac00f06864b548968fb9055a4104039933b0c56316200ec09700aa01bc00580a900c20d0c24692551f86384c7728d8d003a03cc160923b25b20834754405580de002c05480610686487c02a85350302097c82e801c80ab090c02a90c524aa01567728f111c2605d40bb8d8d19ae2e7c16095510f6a1e9c02a40d59b320b0477840a9868602a200ecd8d1dca3a1400e8e1280c3018490f816701d20d0c06a8fe3105e)) (q (ReplayFast.packedGroup 6 0x44ac059801e834320543e28ffb1022214c5d792e30b0606820d2c47d0a9e232a0afc447117d02f60698287202e2b4405e853507422c3429d80bd81a606b41439017017a28dc54c8ad10d320a2c1468337034a2c7437d8ff903e62ce458681530e5a057a0d2d01715a219ec4cf899b060611140d28b0d20720584249833f0a922ce40018acf05ca332c19383731035069680b8ad1088a0c0c2a781a5067e3db40a98215202621d42c681a3068906962a78445133e2ce400182e51996077419381a5240e207210ac3c1118907ce0d9848b08e207cc4ba420fa28a0b620d0c1210aa60682069c9ef017b0bac17682430d5a01044e9800b00aa0d043b780bd26164f2406f80c3047e0c7c37886f9055a19140bd40bd8d5a090c176804100aa0d0400589d3017a380491e812b1f7a42c454c8475146d02f6356824305da02f4069804100aa000c1a0800b13a605c482580891c6209240b0854908e215cc54c8a37167211d43968f80817b015414982ed0682034c121867d0d5a01044e9821507422a644cd899f146e2ce4586822d0e5a1dd42ad8b6311aa3e0400c820f0fce07c40fa93a700c62cbc05e8ec31a224b042ba84b281a71c640698a3885e30c8455742ed86120c1418482f1146e08b414482ed0c9e2c7433e8a9906560c2c3538e0710aa4d4c1688af2861728dc1788a9906560c8453a869905120bb43278b1d048619f43568b2f18ae07d4a588e950f2634544e9800b1156143c71986b50b0e3a9a184c2f1146e0bb43278b1d0e7e1cf40098309064229d454c8b2f18ae0cac0fa8d891d4d0c2639e917305e10c161788303146e08b4144867d04861ab454c91830656452c18542f181fe2aba176c02500820bae1448a3685cb15548cb42e3804a193a149c00b008104766d18293023a3cf216fc12105de3752070c0e112e90b76872831f030208fc05d40b5816a45aa16dc0f7160d0b1e0d781b3058d0b4e7108dfb0322356a163c2c700a90b2e9498b1e858f052c0b9817502ce0b1c02491d315c615cc16185068593002c2d491ed12050b1e005814b06820b1c06b9346858f05d40b9904d058e073c20542c78026394c78f8acc858714a48388f5083d707ac9a342bd84ce3c7c1ed89ce857736a40cf8d16856305342c742a984ea3562151caad05562a5a14ec0d120ed0a4e1d283a71e550a0695d8df1024229f213fce1f1ea206646ac427d810a031c14980a4848b13840908244802f29d45248017148109e628492052b05064e0c98ac084df09bc58f855315e909be2aa932084db470410241c989fa13fc00d826d04de07248988ee0839312e43828ee1044a01540e483410cd2406a137c7050dde13f427f801b0e76019c770803f09b909b613684bb097213f427c84ff0e7601a477080550a4209bc0ae8fcb068109be21b93c708ee02c4978426d89721c14377873b258e01ac7e5825484d70574872425b9f8a0a0212bc5531e7504ce23d87110265047e39c811e84ab0d0402a41dd8cf60772129c9dd139227344ea41398272548c9838f22849b076c84686f1247109165d38bc282ff1c940bf41e184be3f7a0efc1b304c505fe38782a707e5011e34780b902fe06040d5800b035e011ca4b916108220ec400d81df03c24cb20c1c18309d509061dc80eb003508f60ca81991a0d08c669c8eef033e3742117c14d00c908864028300843b097c11183ef1fbe10a433686c507f24a0210ad21f024e04040be4007800e482a103c0f7037907ce8a4834c837b14dc38687210a9a03cc23e82a3037a0b4c422949c83c7279c02889e083870f4400841c19cfa3a2c3a48e90822315941c780db2a6a1354920851280c3078c030803d026e070401e81e3022227ac156831f00c204dc3b789650862070c97b407780fe01dc0f7d34b003507a609881ee83c704448a18061055a00f44f5831f0da2003c3b782d3029a4f8c0a6816f0a1618042d64111970204645c082ad00e60a7c030803d001e044418f90ed009605bc2d881c191b22592088c62b0381039e112801a807b0ab4169803d08ce118407381190035039e156822f02ea0e8201ec0ff01ce00f4156847308ce116c230811100162e04039816702960c7c00d8225134504462a382ba81ff0cfc02a40e788ce0ab4073831f01fe078c11740ff822218d2073c111055a003c11c823d01ce28c431581e900e5039e08886610cd207cc07382ad02221984334823d03e608fc03b807316f603fc00f41f387721b2a0f1c16705a503fe00d81e301fe2e0a088c119170100f6156803d05a5039e233801a807b0ab40a680e7007a14b4156814d01ce04449a589a282230ab418f8167045d039e518858e807b00f415687531346081c18f403d829a003c01e82ad01ce439411c824081cf085407382071329039e156814d076e003c11f831700ce07cc0e7811108da039c0bf4215a2fe081e0b3806083e70534287841d0a0d07be0218031216507ae29086d083bb0f0429c844529a6132a0ecccad0586330a0e6cd13033e36920e1c6a507d9064e5028e7b058a3b7a071cd791aea09d467840a7815208e405380e302d225c2071c0a7015208e40d69017036605a40bb9149063a0c7c249833f0df22594838861115ba3d42053c0a90326053c0718239035a06cc0b4906f063e45ec05384da832702a411c819302d20c7a0cdcdf51d62) (q (ReplayFast.packedGroup 6 0x29d204ac30900c2002c0c4802506820c0c04180f50162025411f831f0de2008406182cd0ede00e47008143024e41bc03e89d3112a4e2c9f08d6b1ece04760c381f281eb000c0bd831d243e094408e40c3804a0d0418181890612000c030800b01be023c0618083063a094465b817b030a487c07a4189819e071c9e4808f07d232dc211818919d907461f7821f214219b47ef41c78016223401c86b701922de40128341028638040488171021205440b68d4909360c120a1c3ef243e045c18b904b0cda274a08bc00b042a05f421481171a2a3e8a08eccb5030a32da000c7cd20c20afc12880010149046e7f58fd680c3046c7388309195200e4012834102860a7c0e38d2d03a2002c030804f061200e4001921f1ae60b0453a811d26523a2c14980f6823b047469641c78d5a011460093c9011e213c0618e0919863a240108185005e36f48fd906f1d15050e4e981431a5a037c9e480c31c1200840c281271b79050e0c58dbd209604760c38e08823700e47de8027061648f49e48d2d0236274c09381d082373ef4185923d279234b40e38027043e080c0278c010316063c6de8e8f025a3fbc267922f0b7e289438e409b85e229d201cc309000600940058243052a0a641858303171a08e401c82cd00ae026c09f80c9023a046c7de8249004e075c6b982c1028647fc078881d1032227c0b08dbd0f4e1f1c8378127061e06a4745807d0cca05c42ba85871c05046e001811b058235cc0ebd21f03a3062c6de411b9ce232a4064813f04720c0c12180030646227c40d881d1032201c3d387c705f20c3c0c381a905c238242ba8dbd20964ca40b8811a823b000c01982bf04260c8c40d88070f9e1e6c18081d103ae478c1c987430c1e06e42e0864128163ae204dc0031a5a0afc191881b0f9e07448f181b9281634c202bc0031c5e0afc191881b0f9e07448f181b9281638e201cc30b04720c0c14c8297052a090c1848003004a002c9e480c3011e0c7c12480390042020c04d8ca91fba047402b831b057e0c8c0bd881b243e201c3e782f923c6018c0678cc4863738bc0678cc2823b32a418d831d1c5e38246618e71005e011409f86f90de206140c48dbd1d1e1e5c21189db20de049c3ad84cd291e047218ec2bf0646206c40e87cf0f4e478c0528cc48637418440c80a506460afc66141d1857e084c0e8430f9a5a4554661430b804a0d02184c30b19a2002c724830f0612023c69e81871c1e4cf4776800b061e0c2c66881711de2487c24b8d84861730f40058e4906160c3c18488a322ba3bb42c18ef1084634f40c38e0f082e108418d8317209619b469985ca8637002c8ae83091c923bb42c18ef1187a108c69e81871c1e1494210830f0be21b14699904a861339247798469031e0c22185c00b06160c3e6ea8e490a0a06149e48e0e8617000c0058e49019e0c3c0d487c720c20c2c1288e7d0446090c3e5802f004a487c15b8341170249ac9ef910d1d42008c0138b8b1a7a0c6c0c78ef2863704b461e922f0992133c77485bf24fe174c77a430f9692487c688430ba6060294707808506134f2469e41e184460782182d33f1ad900e601c82a0858f19cc334866107f20dc20f9c1f31a4d0b0ea0b80c2851713148ad425380063b9c77a8cd11b4e39f210cd21f1ad9073e1f88d3a82b7392473192831cd5042e825932921a610c206cc055035e0b1c0d9800b021607ac723815b000a1dac00980d70e6e2a5c06c877f039e01fc1dd83b7075a0a2c87e82c31dc21d6482f8ae90e12086489983c70ce210e428b930b056e0f6c1294219952e08640c0930b080a41c4182827114e10c165058a170c2a287a138cd3f01c60b0469c8e9d04ea3aea10cc56f0a8d073e0d9918481b3391c7e98004806b391c2698005858e391c0f581b3000a05dc369918504e20ecc77093270ae62b8c7944005836600d400580411c8e1d0c0f582c7039e46141c983bb0766363c0028eeb1dea383c66882190d5e069a002c04101b2085c17682c102760c0440288090f461e74002930e85db01046b18d93034e32b2161d0fd040507ae0d984db0e8607ac8e381b302d206bc163800b1cd2010401a82bd01a2093c1618d611baa34ac160920f04410b0e0208035057a39a41618ea11daa43b469e42c3a4fa0f246bb8ed521da33d215eccc5195a32d47c38cd083d7471c0b581b3029e05a408581af058e002c01f8e4702b6073c8c281eb076614a49358267006a3c7c15e80ab0dc22ad2104caa313ae0c845294159955629ac19089e8821706bc0d9833f05da05641048023247a030c0b4816b02c2042c161918484131b4c0fe4159836606bc0ac90ed0186026418f84db051646120acc1b3067e0bb48ec82c70016042c0ac80b70069042e8ec833f058e06cc2b9820902c20e841e884db230a05dc91e90891bbe0a2c08541599d7a35ec6e58ec51d2e0564160927a85db15240ce8ae282b7053c0ad8efe85d71554aad42e7a52a278a172cd8912c90b6601e8061001627ac4ca816717010a4e32a82e71ce90a3e007804f22860d340a781570aad06c60d885bc851b1d7c1a686270c4a06ac0d7801a808f151402340e78ebe334c02680e685170ebc1dd91ec84933ef491e8340847b37dc7a881951c3d08560bd83fd02f907ce6a985871a9d0776106828e839b387411e81cc826716cc09940b38d1e) (ReplayFast.packedGroup 6 0x2943d287b3009e012c022801f079e1c02027c0ef01f64c3c6b0404580160c247a38db7000200e412f8cb5019e090c1308bb7052e0f7c3818d0b010a029483087c703521ea440f87a5059a00bc0018025008a1e6c1c9806506820c0c8ff8d61029a1084097404b80160c247a38db7000200e412f8cb5019e090c1308bb7052e0f7c3818d0b010a029483087c7035215d43d28e01059a00bc14c80250046027c022879b072601941a08163085a108465c85730bda12cc08d4045843608346fe85ed1b8d00e6000822300962edc02d8309009601746e3820d008a002c6db8039196a033c0178bb71e8e00046858e311c02013c3cb907320c215d49c283d900c20f642ba8e011c6236dc35c858525ee37da030d2e50d8a1afc20b809f0cda0c5c16b404f804a0d040058e011c62012c6db8039196a033c1848f470002088c18b807320c21f1c0d480610d72013c2c2844b053e018a030c0ed00c101ce0058e01062e012c6858039196a00049c28061001638c468580ed053e1ae49c4844300c70c646fb40619c622edc11182a1009e37bc20b866c80bb49ac000404b800249ac184804b041a002c6fc83090096083410d8eb90002088c00580df05424f44030404b8096002c184800100c63ebc02e82e1030a37e49e48e0a80c7012c021803900160c247a380010446000c03189d31a2a0a8466080c501da01cc074818b0112380435c8305005e020c0d4858505fd020e7a387c90f96367c9bf80590baa3522039c2e124d637e2031c00b0612000414f868500ba0b849358061982603f46fc405d809600941948287138a281c54e818b031a463c116825a809700e400583091e8e00041118be70066012c02dc0df0542016c34280fc80b7037c4178c588097002c0008309009608349358e388097002c65e802f111a016c7308d27010a010c0008309000603a46b6804b1cd601741cb839d1cbe39641aa921480bb00bc3cb932f20c20ae49ac91571cb1012e0058e61197a349c042888d005e000418485fd074a367c7e0932f0f4a438415c938526b2012c9ef83d91cb23454946405b8086000411183090006002c07693bd054239ac10d80e91ada012c73190e1074e3f0202bc393176e106c23b8deb07220e546f2404f87260e8c1d2839d003637cc02c8de5029a17546a240398072000418481e1011e013c02b926b0126016c613805280b7062c166800b1e8e371c6f7820d00b6161466c8df680b737bc34292b11bca17548074057811e00040f080390612000c027805702e202440b6805b277a014c08486eb2ab9016e00586b7251e3e740a883050d7237e42c282c103b9015e0058e0080a74ef410e404f809e002c8498ac718b2012c0118e990caa05e408c896508d6236201cc00b000236dc019808f0a4e00040f083090006002c6b6930501e23dac10d820d1cd638e430c8f9c8067480c03140018612000c012800b007201845f38e2f057e084c041805b00ba000465e80571ada00cc0398db701e248ec031821f1f7a428410181d11fbe008c3508e61039e0e7472c40338016018401283090106016c02e8001197a014c0018e2f057e00cc5f38e6302b60e8c1cf83991cc2396472f82c706aa48d420a40738612002c0308057004a00e4041805b00ba000465e80e507262f9c0a493290036045c1138e61074a39aa02bc00b00c20094184808300b601740008cbd00ae05b40478fc31c01015e0058061004a0c24041805b00ba000465e80e5072601cc157940b00ae018c04a8119044e006a02bc00b00c20094184808300b601740008cbd01ca014c1c980031c5e0afc019934f028a006c1138e6b02b60e6c2628e5e800338bc1098003057e0944000880505f20c043a18057060611fc1c24083801601840418073059e0abca0580b1243e018a058c00b00c2020c03982af281638e40228705059e52641848e2f0426000c15f80330072271408c8251197a039404a822705fa306c09e801b1cc2308c1dd8d271cc60334811409580c2002c0018073059e38bc157940b1c72499c1848213057e39ac5b3809505f2487c7a34095900620143ea87cd03f22a62041c3090006002c0308e2f057e00e44df830900160184717821300060afc019802504a232f4480808f1a4e0d04181832513fa206c05f879b027608647a3406180720c24001813f00c200cc15f82130312025404193c906160c0c4df82cd01621e6c40d8324816301840c4809501060c2c181830900060afc0b08213027e00941948287048e0c9452089fd14f2296440d88190eea1cb42ad88070f9e1f1c4698f81060206a443981d509e21c2c307874a810700941248082812b01cc156830a810700941a08b8d0186002c041817b243e3802041c0830612000c03082bf018600941a0923d0ede084c09f8039001634ec1df834b0162345c700921f028605f46b18e170a8a100c04a8e1501de242c97c40b18186002c700802506820c240018061057e020c01c8d3b069648f41df80c30ede002c90f814302fa151404a82b5063e02c408e8a5a81630a2c45193c6812b0094005812720de274c027865f0ad9020e1848061004a0d0418181890016020c07a80b101ca0252058c00b061201840c4802506820c0c04180f5047e0c7c37c86f10042030c700876f0612000c03082bf0072002c0a1812720de421c70d813701ee)))) (q (q (ReplayFast.packedGroup 6 0x1a032c45b000d018e356863680c3118c003405d8da2001a02dc9df135e27c44e8855b0d323e92028ca2d00a2288a02cc38909b1015e2aa8a1c80a7014c02b855b14421554242897d144d015e07f8a3a80a703fc02b8a1b0aa628a40298ff91445014e2ad805280af0ef47fc82ea80a7156450d404f89d206f2004c1350011012e2ac8114808b08dc1fd404385a22f0c4288653101e0b52018c73b0e2e01543ad8d81000200c201cc077048219c2019c167005f008c1a64025a3a22592003c0251616001c556815500662c6c0178ff7233e00945858871208a001c5568155152e22745194007800e14fc54b8b3700662c6c0128b0b000e00e40218153083a081c59a4043966e00cc58d802516161b942f34039966e00cc58d802516161b943bb8a708067001c2b28007006613e40ef4033952e001c59a872700662cdc2b2833b03be001c2b2802f004a2c2c06d8a2f219a02345664033800e159c277402f804a2c2c003855b216a2cda012c007004a377458d4025805e001c2aa8025166d00c627e85e0805f28cc0038f7502a600bc0b08aac805f00bc59b84e5152d00be0038025a6a647440124007800e2a5a013d41b0002519a003c007166e03fc0178aad004e195c59a400795e21ccc2ae8a33236a234c00380311559001e0218af114661a7c01c803308f6343426f80070ac22e042de81670a3d010e578855d0e6628cc8da88d310a60b4458d403190a600c201cc03315e229c423d803880672bc459a8a330aba1ccc8da88d3024200ca003caf116160c4455684830aba1dc40908733008629c45c68a3324d646d400388d511a6137c4478853096e0de42db85b91655010e5788b0b090600e651982a50aba1d940908733236a234c3fe885316da2f0425b8b25229a2caa019c853232100c63fe8a9715e20b4458d847b060604cc32384ef164a07c454b8af102421ccc8618b370aba0c4425a84b71616137c1bc85611e6a09e45958d710c6218bc0d8402f8df6430c277402795e21cdc5568a97065a0a8c58d9501161605540d08fe51465009659a833f0921008e000805480432e041a04007966e001c578400d813627ba003c69f09063432000c0070002009400693c91716008c01080990682487c096876f17020c7c9ef8261086619d4684400d8002001c90183090006009400582cd004e00bc006834100860bcc994825923b5003600580030612001c0009203059a009c0178025001a487c1a08b81006248f4694817a8063000c184800b000e487c6b682c100620b340008101006648bc027804b111a056a019c007209601d401283410a12000490190010066097c0f08dff227d00ce00183090016001c90f8d6d05822e0401882cd0002088c446803302b6424c5318102801b002c0018309000e000490182cd004e00bc09f80c9030e063c0068031021a0b0402280392506083485885951d72013e00381010002480c012800b0682412c2848b311fde48bc5c0831700fa133c2df8b770ba6424c53184130d52422a022c10d0002001c11180251c363d340808341209648bc5c08075009601140c1404b804a0d040ae81e10f123a62022c025068211c497b806d0f120a82006c007008a003490f8d94808b0c2400380012406083490f8d76801b009c0c7818701920c2409f800b0006001c0009203059a00bc0068d631b360404185904b0a1248bc2538d910732011498a81a8808b0c5c2c182fb1b32105c336842113a634cc2fa402f8ede1db45f38c13027e03240c3818f041a2f2c64a810102ca4cf40488c8516b600e40178b97269e05bc2668c8f18d6160c9044043829241bc914804280730b0401c84ed09ce120201cc031081a41ca019c03102b617547ea402786120004003800b1a4e00cc5bc822300060094022921f06820adc67a8b8105824f7c01c802720de354a022c88d00a61ada021c02727bd00e601882cd250635742ea88fa80670c240058d27027e0b3400380010446000c121829704be2234653926b1a6208340198d4b1c0a354c90f8cf5058246bc90784ed044100ce184800124d634c4106825f194e002c44682990486349c09f8003001a33d4160920f100a0b348d7830107360e543a18d5d0fa63522006d21f000f000411183090006002c01c8243052e097c130804507be00340c580330e06001c446808900b249ac10d802f00863d1c6fc809301d20c140258d4b009e354c1d38fb6809f053438d404b805e4bfc3ec87a5223d00ce5bc93c91fa1001e022800d0316002c01c829707be0004130825f04860c247a380030e062234044926b1bf2024c10680e9060a013c02b8d531a9608340178043073212bc0cb879b000d00360058039052e0f7c022800104c2097c12183091e8e088c0018be7006632f4381802f111a349c04280a50f4a208c3d987bf210235b40258e6b009e398c02d8123001a015c72f839916ca0dfc10685e31f3a38e202dcbe721e6015e2168282809f0eec117404b8086086c6cf93391cc20ac47314045801636dc000803904be32d4067802f176e09641308299052e090c1848f47000600941ef8703059a342c04280a50f4a1ea4830881f0f8e06a42ba8045037e371c106879b072601941a0830323fe35840a6812f0842015a022c0030612002c000803904c22edc14b83df0e06380412f8cb5048636dc0678d0b010a) (ReplayFast.packedGroup 6 0x1d0c00081bf02d605a4028805702c201540008ce120e2405c13b924c80af01040478057199e34e474e8ed51dbd023e65880ed1bad015e10b813500ae35d41e48ea280af0aa40fb405182d205ac0b0805501fe0084963806f02a61d0c00080b101de023c08e875f01be3b8466381eb094e1cec0189271023641c407080c126da08c402880c7285901461388051036e156c02b40c7818e01444fb85e713f1031e69f80e302760f246588df5049e26e2060ccfb1e2e030469f827101c6031c03881e9196203b66838ed51b85031e6648d351b92031c0f440c181da332469a8dc91af204c406040ed995601c414890df0fda208c9668de281c33b5c7598d571e0a3b54674405980d20162058c0ff0161036e84c8170816302c454e83371475034e0ec8cd0817f343c02e40b58026050a058c33d0676281a021c04315c228642048a84808705540588a070086289a058c48302aa15248778b6f102a1ccc7fd93a30a6e1462054cadb150e16cc3898bc2814b15640aa84830e4a0aac4e68121065a19243fd885105d1028e0aa81a105a9020606980a323ea0202051cb1d161a03fc5578a370466069454c408195a22c340518b2f01022a62051cad1161a03fc55786ab013a2c74890862d0ad22bcc8ec94131531027634a85b502aa19ec1e0844521fe21b441b88831ed254744ae913d0d6208cc11a86070fd5020639e80ff155e0aac1968a370466057c8608b1c80f70274a354061810206cc04085630046449407680b1010a16f4084807b00c204ba04ccab5048a29f2048d231146d02062b78405010202644b28091014605ac070843081471dac7e580230dee14ac3398123028a037a048c509010a53fa040c08529fe035c26d4037a12215249d483628067108404840198032501ca59815d003b00cc2fd401981fe00dc00c823902320072036ca7d04022b2200ec06d20e2151c00e89650aaa00643b78239016a01f407e8117004606b40448115026e02fc1e7816902da488c086808102fa4ca424c4081804604b200ec0191672036c036823902322a7451d833714f20bbc152870f15a6425c587801d08fa438c0ed93dd15ea2ccc3a080a4806f04fc00cc03700323fe40368081161a2b4454c855b0e5a3fe458686971fe5020601b80191ff2062c38780a9014602a4040803700323fe40c5806d0222041c0c241118c1217f47fc81ad150e2c04152833b0d1a175c0c488d3238609ac3fe8adb11ba1d040f885f9049a0e32083c721257902a601b872103161a5c00c8ff900da041c17794a114f902060c5870f006e1a5c00c8ff900da090c040810705ee0bd4177855b14fa244c48b8a931ade19ec2da860311aa223c4418f690bd23f84359827308861122040cff90146180c0408ac88147061c4d2833b150d02067fc8a93160a0cec22f403781fe062c59c870f006e2ccc54e82ef258628ea01bc0ff03162ce400c80ff00da2b4c7fc8b0f153a020429d8036810303fc03681ad04721dbc2fe860916521a340c49135000218fc13440378e4e03fc7fc8b0f0782425c0d682390ede54c445e8869014611040888af5090600dc5f48153165248f43468080814703fca9888c3110620dc33d83c107ce1ac432180a30c960a1c05488bb0aca120c57a4019831603fc0368019031a063c0a38b0f15a62c7c1e081290cf6111457a819703522ccc54e9531118620dc44183e72216028c1438267041e40020d4c0ff2152229443995311539065e07f8ad3163e2c3c0948af50bfa180c8e08b32831f01b40c58019031a06144b2806d031600640c6909906c1063607f8b39161a2b4458e8697078214e42658883017a44f200cc0ff02c240e41d08493065214d42a48965031a2ce45688a990cf6111439680bd003106360c68ad3153a111407b8589160d06362eb88d310e60d8416d8a7c831703fc0368a7514a229e40c68a5b03160584249854906c1062e53a806d031629420c6c06d14a229d47fc818b81fe29e43908697294229620c2c06d030a1c3c5284185830a01b452882ef14f906160368ab9030a1a5c03681870bfa180c21e8ac90d1a062489a83290e9e138c32841898de21be488341878d2e156c3a6418581fe01b456941838496093c59f8c19033e32ba0bec62312de346a0bdcd9300b905e68dc8267239a4b9a0b8cb1f02df153c587416593e2278c4ef904f13a1058e36983f6800f001c8cc410b8d5a042a003c28f000d056e16c800682a31ab42e640b5816a001a0a6c2c9000d05264668006828b070c00341438d5a098a01ec03d000d04fe9e78006827b1b9c00340fd81fa001a06bc0d7000d01e63568078826f06ec00340118022001a099c1c5000d04be9198006825b215c00341278c0a001a091d25b000d0476360800682374c8c00341198fc2001a08bd16b000d04563eb8006821b428c0034109a286001a081c6ad2775040635689d281f71ab468a40f58d5a39fa078c1b5000d03be2d4800681db28ac00340e98d5a4012072c6ad285d037ea3f800681b7500400340cf9346001a066c521000d03263978006818b0a1400340c38d5a37a205fc4fb000d02c67c48006814b2b54003409b8c72001a04cd2cf000d0256367800681231ab41ff408fa0b6001a046d083000d02263528006810b1a8c00340838d42001a03ec689000d01de342800680eb119c003407388c2)) (q (ReplayFast.packedGroup 6 0xa4015806f258e05a405b82bd049e27140298093033e46b2015c01900821dbc0c0930b04fe376404d4029800600a40c082dd26160ad413f9149014202dc8d68195057500a60378169016e0af412789b905ce035200dc0110032015400080b101fe1dbc014831700de4b1c0b48161036605ac0b38021003604b404a8077005649ac93c8e930082000c15e824f04fa0b9c6ac402b803200ca00dc05501fe00a40b38021036605842b981ab035e05ac008801902d24b1c0378317000202c43b78003008202f40158a91003601fc01684410842105c08185cb0d1601e44f380630c122c4c8dd89c0805b15cc00d8041152237648bd805b017e548c1e3840f19ee054200dc0411522006c1c1802d126e486c02d402d84820edc1d8808f00bd00ae020857324d639a4259829b005600b400d8241076e376402f402d8842105c2e5841b039601fc112810307b21a2c0928d8f005a33ac656849b19bd00b6068824f015a279c3d2860914c235a45b28f388057010401582251d5633bc57e817b1daa3e1c69e402b8082006c1c189372436376455e805a80530154014926b247a004400c800101fe39a401580490a8605d4010925d006900ae02a8001005249ac7348041035606bc0d9923d0022006407f8031005600d401b802d03ce01fc08180bf01420a24173403782b6052403b81ec806b000c0d9800102ea05dc01081e703da01fc01a8077029100d60208103193e33bc1768c791a9900ae02a8011003200a40d781ab036600c40008041247a023405e802d03ce01fc28789651bb200ac02f402d80aa000402081af0366004400c82ad012e2e041618175005900c691e925d0fde0ab401c89948053004402a8b8d035606cc91e802921f2000405880ff27c62594018803502ea05dc020820b000632ec01b84e914e900de06981a71c1e0afc7044035803201240468033808241c40018e8d04960592018c01100aa06cc4b281ab00524f8c91e90f90bfa152400c8001016203fc0018041017a00ac02484b31bb2115475a8e8d049626c2015c17502ee13a465d40298056476406c8055171a004400c800101fe00cc01a8041000602f40e0824b138a00c417782c524ea36149cc814b005100d602e80eb035601cc00d40338056015491e80010452081401980cf00ba0c7c37c841b018900ce8ec80d900aa2e340088019000203fc0208003017a070412589c500620b7c4eb4031936e470c4e0402b80aa48f4000802b04da08a2015c033035606bc018801b00560c7c38282b52292021a015c01100aa06ac0d7801b0726000491e81fd1d2600cc0d98965006200643b786610cd208fc18980cf00ce00ac44980690e3a0ea41d88d2f00820db426c8c9f1e9e02f405d921f011613cc6108cef15220a72019c01100aa2e340d98965035e00c491e801900021ba437c84cf0e820c7c16182050cc2033c11480e50006010493a80bd0382092c15f89c513ce26ac2c589bc8063015491e80110002166c0a790c91146130401882292a660812018c14f00aa2e3491e8011003200043b785e103fa04241d983b700062bf40208eab00560c7c37885df0c8a364c7c392752616094a015c6610626019c2ee871c80230154015923d002247b418f82391dc203fc3af800523ba1dbc39d905f03da000427e85e10452470456f4011805606bc0d58011055a4d2c5c6841d03de4fe406c804c802300c40158011035e06ac02a814d0002029c24981b301fe00d490f803701b200cc1d782c2806f1dbc39d86110eaa191201ac18100824c2c6ec827e806714bc8ec82d2806300ac00881af0356015400080a7092606cc91e80ff02ea05dc010804124ba18842fe854700661c5c318868b091d004601580111eea00ac0a68055005648f401880d9075e0c7c11c925d002240449cc866903664764024852321f200040208037051a00d201bc28925d646b201ac5fd016203fc51d81af02ee150c54880e91f5626b2018c011005601240ba93a0802306cc01580ff0ae6107402a80ff036615cc015923d21f212cc2fe80010022151c0bb8031202e0c3402080339522497c0f1401180aa03fc0d985730e7600ac91e876f006a053c08284fd0eaa4db4035866f0c8a0ad400881af0c3e0604112930b006601540d98001008200ac49b93ff005b37644c34011805a022400880cd01ba099201ac0ff036600ac1d7831f029a1dbc3308669112615cc39d875b075e4ea482f923d21f212cc07a8035243e05cc333921b20e2261a01ac18105ba00d41fc8138806b19cc33095730ce100ae0d9805501fe059c010802b0226057400f816903564b1c0378317062a00043b7811f040a00d43af8ee103d613f40ab85e120be2e0c1c4861d04520844092928903d900d6015805501fe044c0ae801f023e08140168167004205a40b0806f062e0c54000876f02f200d42b9873b00d2198c02c40358056015407f8167004249740b481af02d60584037831500021dbc01d8037006a0724331403b967e2714926819a8057059c02882b300aa03fc01081b900564b1c0378001016205840b581af035605a4133805703d613f40ab803f0c3e00c40fd803b039249c201dc08f028200ec03880c101be046c1ed81648183064c5488e8d1de249f47a981d31379023e6709071249a196413b80c880af0a345f7405180aa06e401592c700de) (q (ReplayFast.packedGroup 6 0x9c042876b09b6362420c808d000a151c83888a910d6214c5d789c514f641ec0aa8489151e386400b8077013e0072001c001004e000a005c00101ad000e06b89648003000c07f800b000242d400984a9001a00bc7e586f7090e16ec04080f71e99003685a8001036602d2000c0550c761dfc3be80010ade002c07f876b0ae2004c254835d0102259402080f71be600347a78f3f088a00141e3800f1e960044975824b049e3a2c00a8ce4802308ec8d280c300c5003e29a94971bb100362b8801300160d7425480ff0ade020407b8df3000201042118d53001a06446ec907116f6386c60a80b2801b54147a5854707fa05d40b58cba8017002c00680110ed60f2c2a186ab0ade0112006c00b216a003c3b880ff0036007c57d8aa7001a2b8200fc0b901fe06cc05a82e308e2011c03d9014801f03fc85a800b003e292407f8aa3154a1c5427080210102282c53d800f08dd008607f8aa30ee2006c05c80130e6e29ec09082a500962e9c3ad91d90a120daa00fc013003e2964010873701522c0438b875a804303fc183401f8aea00840aa801f14a6286415383aa803f15d4006c00d01020294503817f14810036834877101fe006c05c80130e6e003402187090eb500368bb90d5000246e2005d0b5005e03fc0d98377001606bc0d58209002647640558121215a0034146805701ce05642708dcf1b8236ec0fa82bf13f9004607f801080370094002801b088a15d4008801f161e00a459c80db10cd00a600280111562006c00f8b0f0aea036c04e8b33238217f430d822a803f007c00d8011090a00142ba95631eea520c2b58b3304f62ce40859454803f001400d84450aea004455884df005e068c00f8b0f028e1644ab38876804b004454e8005003611142ba8af504de0b2c27086d705a1006e0088027163d004631d8011004a006a008c63b0036004485a8013000a00a401581ff02561aac2b7841905ca154c6f88121153214f413d94e51526117443c402b805218ec00d8011216a004c2b7841905ca095a014d1d1003718ec85a801b15f62a1c56d94f7005207fc09584e1002637ca014cafb000a11140098f3f09c22b6a00dc63b216a006c010c5590a9e2b8200dc63b216a001400d8ae1150a2a8c1558021065608cc0af4021a16a286400dc63b000a19ec00d8a7b151622a44368871208a250c503401b800a18ec1e0801b0cd62a9a00dc733024202944e680810daa043a007c33701f100160028ad301fe2a7c53e800f156a006c55c845123a22b4200dc00515a603fc54f832d004e2aec05182331425003e00290b515a5001e03e812c800b00140138aba800b29f4501872d0ee2001456892730032284c34f877511aa234c3f3888f110621cc0038023001e294401e804f207e2ae42fe8161024e2652007ca7d0eea234c43987fd0e5a1c3c036953122260bbc04185fd156a2c544f64007a04227445688575142655f414488a715921ad402081f108820004005810101f64004286844c800b15d453e8a03000a001c0078ab90eee2942002c77100422aec002801b14a10086078802e803715d40038ab914fa280c3bb400780360082002c023069a015400380ef000a1d7a010c02101de00ba010c75f003f00bcab180d88037006c00f85148037003c5288ab50042006c56440218e7200a438b861b00421d5a014cabb21d6234c0078a5114fa1d944948ac28043137c55d800f14a21d9400f8ac900422ad42a8872b21d611ec46988531f920de453e911516da2b0a010ca510e2a2aec34b948320e22ae423e854d229e29f200fc00f14a2006c55a873b1576294438a872914fa0a940798ab9090a15ac2f58a1280371ca42da8abb0eca43ac23d88d121d229f2007ca7d003617f4013800f14261dd419c88d50fce007c19a85d1158617fc56487390eba54d40b19340803f274445394b103e2451c564401b96f6008419a801b28be2b0c53e872d14261dd48e2833911aa2b245b18897050e172408f81cb003e02bc133402194fa40844e88a130e5a1a0a00dc1e514fa284c8e28ac8802b101c12e4011802a15bc00892ba802b0044495801500361be4a80401b80c203fc9f3876d0ec216fc00987370a12259400b84450e2a026454f401580c215bc2208011090e005439b873f12ca004c218401580c215bc220800f00220f441eb91bd26ba1db400a85bf1706276c0098025088a2ad42a984e1050100462b7847880130154000801b00420104001802900de4b1c0b48167030600446ad8ef319da37ec6cd8e8f01960022008c1b30052058402a80010042004400c802902d2006c9638003008201bc0c18b8d02ce03fc4dc816b249a064a014c0550006000402080210036004400c80ff092606cc0158029261600b41258e8f1c120664696402d8022006400d80ff00aa008424981b3005600a40bb930b249a09fa014c00100822a44659802913c900ae010921f00aa006c0ba823d0366004400c8493000201040b98a91249900860d9801b033a008490f801b0022006402a8001035e059c0ba802b055a056c16181cd1bb20102015c0550042059c0ba921f0036004400c8001005601046ec823c805701540108167247a004400c925d000200da010c01b033a015407f801b000200840b5817701b632ca014c55502dd008602a80030002010407f802124d6006c0088019035e) (ReplayFast.packedGroup 2 0x300020952001c009005d0006001800d00020184002800b00320c1c2a584a71b12009c26d807d0ed6008c09e806500ea02442a3907101fa3b446a88f4904ea001c0998eac801b003400590b515e500360028743003242d420c4005a16a000403080d701fe0c1c001854f0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33780 : (runProg 6 (evenMask 217) (s33780,get4 s33780 0) p33780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h87 h91 h92 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R (R Z5208 u87 87) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1967,(R (R Z6400 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2668,Z7301,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5476 u91 91),Z1153,Z1153⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u53 Z2760 53),(R Z7528 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4307 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R (R Z5826 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2285,Z6909,Z2285,Z2285⟩,⟨(R u121 Z2942 121),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4696,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1790 u39 39),Z6118,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2465,(R Z7124 u92 92),Z2465,Z2465⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2011 103),Z6486,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2697,(R (R Z7396 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z225,Z3826,Z225,Z225⟩,⟨(R Z1231 u87 87),Z5551,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u42 Z2160 42),Z6725,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 Z2833 117),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4400,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1505,(R (R Z5855 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2322,Z6940,Z2322,Z2322⟩,⟨(R u57 Z3000 57),Z7810,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4724 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1834 4),(R Z6190 u92 92),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2493,Z7180,Z2493,Z2493⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u87 87),(R (R (R Z5325 u62 62) u91 91) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2030,(R Z6546 u94 94),Z2030,Z2030⟩,⟨Z2718,(R Z7437 u92 92),Z2718,Z2718⟩⟩,⟨⟨(R Z304 u39 39),Z3861,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1300,Z5695,Z1300,Z1300⟩,⟨Z2221,Z6803,Z2221,Z2221⟩,⟨Z2897,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z564 4),Z4599,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5970,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u78 Z2378 78),(R Z6998 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3039 121),Z7837,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),Z5087,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),Z6270,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,Z7222,Z2560,Z2560⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z5405,Z1115,Z1115⟩,⟨(R u103 Z2062 103),Z6634,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2741 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4188,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R (R Z5800 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u42 Z2243 42),Z6871,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2926 57),(R (R Z7695 u92 92) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4652,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨(R u103 Z2429 103),(R (R Z7052 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z903,Z5171,Z903,Z903⟩,⟨Z1939,Z6338,Z1939,Z1939⟩,⟨Z2611,(R (R Z7264 u64 64) u128 128),Z2611,Z2611⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z5221 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,Z6426,Z1971,Z1971⟩,⟨Z2677,(R (R Z7319 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z181 1),Z3784,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,(R Z5487 u91 91),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2783 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4344 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1453,Z5832,Z1453,Z1453⟩,⟨(R Z2291 u106 106),Z6914,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2946,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4703 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z1802 103),Z6142,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2475 u64 64),(R Z7134 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),(R Z5297 u87 87),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2016 103),(R (R Z6494 u92 92) u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2703,(R Z7401 u94 94),Z2703,Z2703⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨(R u57 Z1244 57),(R (R Z5575 u62 62) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2193,Z6734,Z2193,Z2193⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7604 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4480,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1553,(R (R Z5862 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2336,Z6947,Z2336,Z2336⟩,⟨(R u57 Z3010 57),(R (R Z7816 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4732 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1848 68),Z6214,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2502,(R (R Z7187 u64 64) u128 128),Z2502,Z2502⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,(R (R Z5338 u62 62) u126 126),Z1084,Z1084⟩,⟨Z2046,(R Z6562 u94 94),Z2046,Z2046⟩,⟨(R u53 Z2725 53),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z5700 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2228,Z6825,Z2228,Z2228⟩,⟨(R Z2906 u128 128),Z7663,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4608,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5986 u92 92),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2401,(R (R Z7015 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3072,Z7843,Z3072,Z3072⟩⟩,⟨⟨Z859,Z5111,Z859,Z859⟩,⟨(R u117 Z1903 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z7234,Z2582,Z2582⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z5409,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2067,(R (R Z6650 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u117 Z2745 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4220 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1364,Z5807,Z1364,Z1364⟩,⟨(R u42 Z2254 42),Z6879,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2930 121),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4668 u62 62) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R u103 Z2435 103),(R Z7072 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z913,(R (R Z5185 u62 62) u126 126),Z913,Z913⟩,⟨Z1949,Z6350,Z1949,Z1949⟩,⟨Z2635,Z7275,Z2635,Z2635⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5254 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1975,(R (R Z6446 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2681,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3792,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R Z5500 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2138 42),Z6702,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2805 u126 126),(R (R Z7566 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4360 u91 91),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1473,Z5838,Z1473,Z1473⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7793 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4713 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,Z6154,Z1815,Z1815⟩,⟨(R Z2480 u64 64),(R (R Z7157 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5305 u62 62) u87 87) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2022 103),(R Z6514 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2707,(R Z7412 u92 92),Z2707,Z2707⟩⟩,⟨⟨(R u78 Z263 78),Z3837,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1271 121),(R (R Z5586 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6760,Z2207,Z2207⟩,⟨(R Z2880 u64 64),Z7627,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4492,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1567 15),Z5867,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2346,(R (R Z6970 u64 64) u128 128),Z2346,Z2346⟩,⟨(R u57 Z3014 57),Z7825,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z799 78),(R Z5072 u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1857 68),Z6226,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2506 u128 128),Z7196,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R (R Z5361 u62 62) u126 126),Z1093,Z1093⟩,⟨(R Z2053 u39 39),(R (R Z6597 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2731 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5705 u62 62) u126 126),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2235,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2235,Z2235⟩,⟨(R Z2910 u128 128),Z7678,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4616 u62 62) u126 126),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z7027,Z2407,Z2407⟩,⟨(R Z3078 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z885,(R (R Z5136 u62 62) u126 126),Z885,Z885⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6302,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2600,(R Z7244 u92 92),Z2600,Z2600⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R (R Z5413 u62 62) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z6662,Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4244 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,(R (R Z5812 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,⟨(R u121 Z2934 121),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4676,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1761,Z6082,Z1761,Z1761⟩,⟨(R u103 Z2444 103),Z7091,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3211⟩,⟨⟨Z917,(R (R Z5192 u62 62) u126 126),Z917,Z917⟩,⟨Z1957,(R Z6362 u94 94),Z1957,Z1957⟩,⟨Z2659,Z7284,Z2659,Z2659⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2007 103),Z6470,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2693,Z7388,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z5506 u62 62) u91 91) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2151 42),Z6716,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2810 53),Z7576,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1495 u94 94),(R (R Z5845 u62 62) u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2318,Z6933,Z2318,Z2318⟩,⟨(R u121 Z2976 121),Z7803,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4720,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1827 4),Z6170,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2485,(R (R Z7169 u64 64) u128 128),Z2485,Z2485⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5311 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2026 103),(R (R (R Z6529 u64 64) u92 92) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2714,(R (R Z7422 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u78 Z274 78),Z3856,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1288,(R (R Z5685 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2216,Z6787,Z2216,Z2216⟩,⟨(R Z2885 u64 64),(R (R Z7632 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4508 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,(R (R Z5872 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2350,(R Z6988 u92 92),Z2350,Z2350⟩,⟨(R u121 Z3027 121),(R (R Z7832 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨(R u68 Z1863 68),Z6234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7202,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3724,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,(R (R Z5395 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u103 Z2058 103),Z6614,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2737 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5793,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,Z6857,Z2239,Z2239⟩,⟨(R u57 Z2918 57),(R (R Z7684 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4642 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1694 65),(R (R Z6026 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2414 15),(R (R Z7033 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z895,Z5164,Z895,Z895⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨Z2607,(R Z7254 u94 94),Z2607,Z2607⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z5417 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2083,Z6673,Z2083,Z2083⟩,⟨(R u53 Z2754 53),(R (R Z7512 u92 92) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4252 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),Z5819,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,Z6902,Z2274,Z2274⟩,⟨(R u121 Z2938 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4685 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,(R (R Z6100 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2458,Z7114,Z2458,Z2458⟩,(R Z3235 u64 64)⟩,⟨⟨Z941,(R Z5201 u87 87),Z941,Z941⟩,⟨Z1963,Z6386,Z1963,Z1963⟩,⟨Z2663,Z7290,Z2663,Z2663⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5210 u87 87) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1968,Z6402,Z1968,Z1968⟩,⟨Z2671,Z7303,Z2671,Z2671⟩⟩,⟨⟨Z175,Z3778,Z175,Z175⟩,⟨Z1154,(R Z5478 u91 91),Z1154,Z1154⟩,⟨(R u57 Z2095 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4308 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5828,Z1447,Z1447⟩,⟨Z2287,Z6910,Z2287,Z2287⟩,⟨(R u121 Z2943 121),(R Z7763 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4700,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u103 Z1796 103),Z6122,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2467,(R Z7125 u92 92),Z2467,Z2467⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5291 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2012 103),(R (R Z6489 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2699,(R (R Z7397 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨Z228,Z3827,Z228,Z228⟩,⟨Z1235,(R (R Z5557 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u42 Z2161 42),Z6727,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u117 Z2834 117),(R Z7593 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨(R (R Z1521 u14 14) u32 32),Z5856,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2323,Z6942,Z2323,Z2323⟩,⟨(R u57 Z3001 57),(R (R Z7811 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,(R (R Z4729 u62 62) u126 126),Z758,Z758⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2495,Z7182,Z2495,Z2495⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5326 u91 91),Z1076,Z1076⟩,⟨Z2042,(R Z6550 u94 94),Z2042,Z2042⟩,⟨(R u53 Z2721 53),(R Z7439 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3862,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R (R Z5696 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2222,(R (R Z6805 u64 64) u128 128),Z2222,Z2222⟩,⟨Z2898,(R Z7648 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1640 96),Z5974,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2383 78),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3052,(R (R Z7839 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),(R Z5095 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),Z6274,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2573,Z7223,Z2573,Z2573⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3730,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1118,(R (R Z5406 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u103 Z2064 103),Z6638,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2742 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4196 u87 87) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,Z5801,Z1358,Z1358⟩,⟨(R u42 Z2245 42),(R (R Z6873 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2927 57),(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,Z4656,Z645,Z645⟩,⟨(R u42 Z1720 42),Z6042,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2430,(R (R Z7067 u64 64) u128 128),Z2430,Z2430⟩,Z3105⟩,⟨⟨Z905,(R (R Z5176 u62 62) u126 126),Z905,Z905⟩,⟨Z1942,Z6342,Z1942,Z1942⟩,⟨Z2613,Z7268,Z2613,Z2613⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨Z2678,(R (R Z7331 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1189,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1189,Z1189⟩,⟨(R u121 Z2126 121),(R (R Z6697 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z436,(R Z4350 u91 91),Z436,Z436⟩,⟨Z1469,(R (R Z5833 u62 62) u126 126),Z1469,Z1469⟩,⟨(R Z2292 u106 106),(R (R Z6916 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2948 57),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4704 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1803 103),Z6146,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2477 u64 64),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5301 u62 62) u87 87) u126 126),Z1023,Z1023⟩,⟨(R u103 Z2018 103),(R Z6498 u92 92),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2704,Z7403,Z2704,Z2704⟩⟩,⟨⟨(R Z253 u14 14),Z3832,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z5579 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6740,Z2194,Z2194⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7622 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4486,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1564,(R (R Z5864 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2342,(R Z6949 u94 94),Z2342,Z2342⟩,⟨(R u57 Z3011 57),Z7818,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5057 u87 87),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1851 68),Z6217,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2503 u128 128),(R Z7191 u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5339,Z1087,Z1087⟩,⟨Z2047,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2047,Z2047⟩,⟨(R u53 Z2726 53),(R Z7450 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,Z5702,Z1322,Z1322⟩,⟨Z2230,Z6826,Z2230,Z2230⟩,⟨(R Z2907 u128 128),(R (R Z7666 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4612,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5990 u94 94),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2402,(R (R Z7021 u64 64) u128 128),Z2402,Z2402⟩,⟨(R Z3073 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,(R (R Z5113 u62 62) u126 126),Z864,Z864⟩,⟨(R u117 Z1905 117),(R (R Z6292 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,Z7235,Z2585,Z2585⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R (R Z5410 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2068,(R (R Z6652 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u117 Z2747 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4224 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1367,Z5808,Z1367,Z1367⟩,⟨(R u42 Z2255 42),(R (R Z6880 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2931 121),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4671,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1744,(R Z6058 u92 92),Z1744,Z1744⟩,⟨(R u103 Z2438 103),Z7077,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z914,Z5186,Z914,Z914⟩,⟨Z1951,Z6351,Z1951,Z1951⟩,⟨Z2639,(R (R Z7277 u64 64) u128 128),Z2639,Z2639⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5256 u62 62) u87 87) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,(R (R Z6448 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2690,(R (R Z7369 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5501 u62 62) u91 91) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2145 42),(R (R Z6706 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2806,(R Z7567 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4361 u62 62) u91 91) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1484,Z5839,Z1484,Z1484⟩,⟨Z2299,Z6928,Z2299,Z2299⟩,⟨(R u57 Z2955 57),(R (R Z7795 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4714 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨Z2481,(R (R Z7162 u64 64) u128 128),Z2481,Z2481⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2023 103),(R Z6518 u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2709,Z7414,Z2709,Z2709⟩⟩,⟨⟨Z264,Z3839,Z264,Z264⟩,⟨(R u121 Z1279 121),Z5675,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6761,Z2210,Z2210⟩,⟨(R Z2881 u64 64),Z7628,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4496,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,(R (R Z5868 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2347,(R Z6972 u94 94),Z2347,Z2347⟩,⟨(R u57 Z3015 57),(R (R Z7826 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5073 u91 91),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1859 68),(R (R Z6229 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7198,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R (R Z5388 u62 62) u126 126),Z1098,Z1098⟩,⟨(R Z2055 u39 39),(R (R Z6598 u64 64) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2732 53),Z7461,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5707 u62 62) u126 126),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2236,(R Z6845 u94 94),Z2236,Z2236⟩,⟨(R Z2911 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z599,Z4622,Z599,Z599⟩,⟨Z1680,Z6014,Z1680,Z1680⟩,⟨(R u15 Z2408 15),(R (R Z7030 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3086,(R (R Z7851 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z887,Z5158,Z887,Z887⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6306 u92 92),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2601,(R Z7245 u92 92),Z2601,Z2601⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,Z5414,Z1130,Z1130⟩,⟨Z2073,Z6666,Z2073,Z2073⟩,⟨(R u117 Z2751 117),Z7508,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4246 u62 62) u87 87) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1404,(R (R Z5814 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2261,Z6898,Z2261,Z2261⟩,⟨(R u121 Z2935 121),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4680,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),Z6086,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2450 u79 79),(R (R Z7094 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3232 u64 64)⟩,⟨⟨Z919,(R (R Z5193 u87 87) u91 91),Z919,Z919⟩,⟨Z1959,Z6370,Z1959,Z1959⟩,⟨Z2660,(R (R Z7286 u64 64) u128 128),Z2660,Z2660⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z5284 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2008 103),Z6474,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2694,(R (R Z7391 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1224,(R Z5507 u91 91),Z1224,Z1224⟩,⟨(R u42 Z2154 42),Z6717,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2817 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4367 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u94 94),(R (R Z5848 u62 62) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2319,(R Z6935 u92 92),Z2319,Z2319⟩,⟨(R u121 Z2981 121),Z7805,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4721 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1828 4),Z6174,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2487,(R (R Z7171 u64 64) u128 128),Z2487,Z2487⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3689,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2027 103),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2715,(R (R Z7433 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨Z1289,(R (R Z5691 u62 62) u126 126),Z1289,Z1289⟩,⟨Z2217,Z6790,Z2217,Z2217⟩,⟨Z2891,(R Z7639 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z560 4),Z4512,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1572 15),Z5954,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u42 Z2353 42),(R Z6989 u92 92),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 Z3028 121),Z7834,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),Z5081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z6242,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7210,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z5401 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u103 Z2059 103),(R (R Z6626 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2738 117),Z7471,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3914 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R (R Z5794 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2240,Z6860,Z2240,Z2240⟩,⟨(R u57 Z2920 57),(R (R Z7686 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4644 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1700 65),(R (R Z6028 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2417 15),(R (R Z7035 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z897,Z5165,Z897,Z897⟩,⟨Z1931,Z6326,Z1931,Z1931⟩,⟨Z2608,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2608,Z2608⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1148,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1148,Z1148⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6674,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2756 53),(R Z7518 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1417 u32 32),(R (R Z5821 u62 62) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2275,Z6904,Z2275,Z2275⟩,⟨(R u121 Z2939 121),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4686 u62 62) u126 126),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1787 u39 39),Z6102,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2459,Z7115,Z2459,Z2459⟩,Z3237⟩,⟨⟨Z947,(R Z5204 u87 87),Z947,Z947⟩,⟨Z1964,Z6390,Z1964,Z1964⟩,⟨Z2665,(R (R Z7291 u64 64) u128 128),Z2665,Z2665⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5219 u87 87) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1969,(R Z6406 u92 92),Z1969,Z1969⟩,⟨Z2672,Z7304,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1155,Z1155⟩,⟨(R u121 Z2121 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2780 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R (R Z5830 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2289 u106 106),Z6911,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2944 121),(R Z7764 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4701 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1797 103),(R Z6126 u92 92),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2469,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2469,Z2469⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3629,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5293 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2013 103),(R (R Z6490 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2700,Z7398,Z2700,Z2700⟩⟩,⟨⟨(R Z249 u14 14),Z3828,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5564 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2162 42),Z6728,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z523,(R (R Z4414 u62 62) u126 126),Z523,Z523⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5858 u62 62) u126 126),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2325,Z6943,Z2325,Z2325⟩,⟨(R u57 Z3002 57),Z7812,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4730 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2498,Z7184,Z2498,Z2498⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,Z5331,Z1079,Z1079⟩,⟨Z2044,(R Z6554 u94 94),Z2044,Z2044⟩,⟨(R u53 Z2722 53),(R Z7441 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1305,Z5698,Z1305,Z1305⟩,⟨Z2224,(R (R Z6817 u64 64) u128 128),Z2224,Z2224⟩,⟨Z2901,(R Z7649 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z574 68),Z4602,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5978,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u78 Z2389 78),Z7006,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3061,(R (R Z7841 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),Z6278,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2576,Z7224,Z2576,Z2576⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,Z5407,Z1121,Z1121⟩,⟨(R u103 Z2065 103),Z6642,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2743 117),Z7483,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4200 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1362,Z5802,Z1362,Z1362⟩,⟨Z2248,(R (R Z6877 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z2928 57),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4658,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u42 Z1726 42),Z6046,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u103 Z2432 103),Z7068,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z908,Z5177,Z908,Z908⟩,⟨Z1945,(R (R Z6346 u64 64) u128 128),Z1945,Z1945⟩,⟨Z2623,(R (R Z7271 u64 64) u128 128),Z2623,Z2623⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5234 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨Z2679,(R (R Z7342 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z193 1),Z3787,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1192,(R Z5494 u91 91),Z1192,Z1192⟩,⟨(R u121 Z2128 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2786 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,(R Z4352 u91 91),Z440,Z440⟩,⟨Z1471,(R (R Z5835 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2293,Z6917,Z2293,Z2293⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7786 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4706,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1805,Z6150,Z1805,Z1805⟩,⟨(R Z2478 u64 64),(R (R Z7144 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5302 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2020 103),(R Z6506 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2705,Z7409,Z2705,Z2705⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5582 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R (R Z6747 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2859,Z7623,Z2859,Z2859⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4488,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),Z5865,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2344,(R (R Z6958 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u57 Z3012 57),Z7821,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z5068 u87 87),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1853 68),Z6218,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2504 u128 128),(R Z7192 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨Z2050,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2050,Z2050⟩,⟨(R u53 Z2728 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1334,(R (R Z5703 u62 62) u126 126),Z1334,Z1334⟩,⟨Z2233,(R (R Z6828 u64 64) u128 128),Z2233,Z2233⟩,⟨Z2908,(R (R Z7672 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4614 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z6002,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2404,Z7023,Z2404,Z2404⟩,⟨(R Z3074 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z879,Z5131,Z879,Z879⟩,⟨(R u117 Z1907 117),Z6294,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,(R (R Z7237 u64 64) u128 128),Z2598,Z2598⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z5411,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,Z6654,Z2070,Z2070⟩,⟨(R u117 Z2748 117),(R Z7491 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4228 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1396,(R (R Z5809 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u42 Z2256 42),(R (R Z6882 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2932 121),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4672,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1750,Z6074,Z1750,Z1750⟩,⟨Z2439,(R (R Z7081 u64 64) u128 128),Z2439,Z2439⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z915,(R (R Z5188 u62 62) u126 126),Z915,Z915⟩,⟨Z1952,Z6354,Z1952,Z1952⟩,⟨Z2646,Z7279,Z2646,Z2646⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z5278 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2004 103),(R Z6454 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2691,(R (R Z7376 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R Z5502 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2147 42),(R (R Z6708 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2807 53),Z7569,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1485,(R (R Z5841 u62 62) u126 126),Z1485,Z1485⟩,⟨Z2302,Z6929,Z2302,Z2302⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7796 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4715 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1822 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2482,(R (R Z7166 u64 64) u128 128),Z2482,Z2482⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5309 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2024 103),(R Z6522 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2710,Z7420,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z268 78),Z3840,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1280 121),(R (R Z5678 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R (R Z6763 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2883 u64 64),(R (R Z7629 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4504,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1569 15),(R (R Z5869 u62 62) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,⟨Z3024,Z7827,Z3024,Z3024⟩⟩,⟨⟨(R u96 Z803 96),Z5074,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1860 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7199,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1099,Z5390,Z1099,Z1099⟩,⟨Z2056,(R (R Z6600 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u53 Z2735 53),Z7465,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1338 u92 92),Z5789,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2237,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2237,Z2237⟩,⟨(R u57 Z2914 57),Z7682,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4632,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),Z6018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2411 15),Z7031,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,(R (R Z7852 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z888,Z5161,Z888,Z888⟩,⟨(R u117 Z1914 117),(R Z6310 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2602,Z2602⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5415 u62 62) u126 126),Z1135,Z1135⟩,⟨Z2076,(R (R Z6670 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u117 Z2752 117),Z7509,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4247 u62 62) u87 87) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,(R (R Z5816 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2267,(R (R Z6900 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2936 121),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4683,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1763 u106 106),Z6094,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2454,Z7103,Z2454,Z2454⟩,(R Z3233 u64 64)⟩,⟨⟨Z935,(R Z5194 u87 87),Z935,Z935⟩,⟨Z1961,Z6378,Z1961,Z1961⟩,⟨Z2661,Z7287,Z2661,Z2661⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z5285 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2009 103),Z6478,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2695,Z7392,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z218 65),Z3808,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u42 Z2157 42),Z6719,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u53 Z2819 53),(R Z7584 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R Z4368 u91 91),Z493,Z493⟩,⟨(R Z1497 u94 94),(R (R Z5850 u62 62) u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2320,(R Z6936 u94 94),Z2320,Z2320⟩,⟨(R (R Z2998 u106 106) u126 126),Z7806,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4722 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1831 4),Z6182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2489,(R (R Z7172 u64 64) u128 128),Z2489,Z2489⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5322 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2028 103),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2716,(R (R Z7434 u92 92) u94 94),Z2716,Z2716⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨Z1294,Z5693,Z1294,Z1294⟩,⟨Z2219,(R (R Z6792 u64 64) u128 128),Z2219,Z2219⟩,⟨Z2892,(R Z7640 u92 92),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z561 4),Z4592,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1573 15),Z5962,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u42 Z2359 42),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z3036 121),Z7835,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z819 1),Z5083,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1865,Z6246,Z1865,Z1865⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7214 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨(R u103 Z2060 103),(R (R Z6628 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2739 117),Z7472,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4182 u62 62) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z5795,Z1347,Z1347⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,⟨(R u57 Z2921 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4650,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u15 Z2420 15),(R (R Z7036 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R Z3102 u92 92)⟩,⟨⟨Z899,Z5168,Z899,Z899⟩,⟨Z1935,Z6330,Z1935,Z1935⟩,⟨Z2609,Z7260,Z2609,Z2609⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1151,Z1151⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6678,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2757 53),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4303,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1418,Z5822,Z1418,Z1418⟩,⟨Z2276,(R Z6906 u92 92),Z2276,Z2276⟩,⟨(R u121 Z2940 121),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4687 u62 62) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1788 u39 39),Z6110,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2461,(R (R Z7117 u64 64) u128 128),Z2461,Z2461⟩,Z3256⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5206 u62 62) u87 87) u126 126),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1965,Z6394,Z1965,Z1965⟩,⟨Z2666,(R (R Z7292 u64 64) u128 128),Z2666,Z2666⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R (R (R Z5220 u62 62) u87 87) u91 91) u126 126),Z970,Z970⟩,⟨Z1970,Z6422,Z1970,Z1970⟩,⟨Z2673,(R (R Z7306 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z180 1),Z3782,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6690,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2782 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4324 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1452,Z5831,Z1452,Z1452⟩,⟨(R Z2290 u106 106),Z6913,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4702 u62 62) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1799,(R Z6130 u94 94),Z1799,Z1799⟩,⟨Z2472,(R Z7133 u94 94),Z2472,Z2472⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2014 103),(R (R Z6492 u64 64) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2701,(R Z7400 u92 92),Z2701,Z2701⟩⟩,⟨⟨(R Z250 u14 14),Z3829,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5570 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z6730 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u117 Z2843 117),Z7600,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4416 u62 62) u126 126),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R Z5860 u62 62) u126 126),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2334,(R (R Z6945 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u57 Z3003 57),(R (R Z7814 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4731 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1838 4),Z6213,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2501 u128 128),Z7185,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3708,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,Z5333,Z1081,Z1081⟩,⟨Z2045,(R Z6558 u94 94),Z2045,Z2045⟩,⟨(R u53 Z2724 53),(R Z7442 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,Z5699,Z1310,Z1310⟩,⟨Z2225,Z6821,Z2225,Z2225⟩,⟨Z2904,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5982,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7008 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3068,(R (R Z7842 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z851 65),(R Z5101 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6286,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2581,(R (R Z7226 u64 64) u128 128),Z2581,Z2581⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5408,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2066 103),Z6646,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2744 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4208 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R (R Z5805 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u42 Z2253 42),Z6878,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z2929 57),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4666 u62 62) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u42 Z1729 42),Z6050,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2433,(R Z7071 u92 92),Z2433,Z2433⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z911,(R (R Z5181 u62 62) u126 126),Z911,Z911⟩,⟨Z1948,(R (R Z6348 u64 64) u128 128),Z1948,Z1948⟩,⟨Z2634,Z7274,Z2634,Z2634⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5251 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1974,Z6442,Z1974,Z1974⟩,⟨Z2680,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5497 u62 62) u91 91) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),(R (R Z6700 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2789 117),(R (R Z7565 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4356 u91 91),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1472,(R (R Z5837 u62 62) u126 126),Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z6924,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2950 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4708,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z1808 103),Z6153,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2479 u64 64),(R (R Z7151 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5303 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u103 Z2021 103),(R Z6510 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2706,(R (R Z7410 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u78 Z262 78),Z3835,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1270 121),(R (R Z5584 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6750,Z2198,Z2198⟩,⟨Z2878,(R (R Z7626 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z546,Z4491,Z546,Z546⟩,⟨Z1566,(R (R Z5866 u62 62) u126 126),Z1566,Z1566⟩,⟨Z2345,Z6964,Z2345,Z2345⟩,⟨(R u57 Z3013 57),(R (R Z7822 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1854 68),Z6222,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2505 u128 128),Z7194,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5359,Z1090,Z1090⟩,⟨(R Z2052 u39 39),Z6581,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2729 53),Z7458,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5704,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2234,(R Z6835 u92 92),Z2234,Z2234⟩,⟨(R Z2909 u128 128),(R (R Z7677 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4615 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u15 Z2405 15),(R (R Z7026 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3075 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z882,Z5134,Z882,Z882⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6298,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2599,(R Z7243 u92 92),Z2599,Z2599⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),Z5412,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,Z6658,Z2071,Z2071⟩,⟨(R u117 Z2749 117),Z7493,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,(R Z4240 u87 87),Z387,Z387⟩,⟨Z1398,Z5810,Z1398,Z1398⟩,⟨(R u42 Z2258 42),(R (R Z6883 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2933 121),(R Z7727 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4674,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1760 u106 106),Z6078,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2441 103),Z7082,(R u103 Z2441 103),(R u103 Z2441 103)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z916,(R (R Z5190 u62 62) u126 126),Z916,Z916⟩,⟨Z1954,(R Z6358 u92 92),Z1954,Z1954⟩,⟨Z2649,(R (R Z7282 u64 64) u128 128),Z2649,Z2649⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z5281 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2005 103),Z6462,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2692,(R (R Z7387 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2149 42),(R (R Z6710 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 Z2808 53),Z7575,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1487,Z5843,Z1487,Z1487⟩,⟨Z2316,(R (R Z6931 u64 64) u128 128),Z2316,Z2316⟩,⟨(R u121 Z2974 121),Z7799,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4716 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1825 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2484,Z7167,Z2484,Z2484⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5310 u62 62) u87 87) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2025 103),(R Z6526 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2713,Z7421,Z2713,Z2713⟩⟩,⟨⟨(R u78 Z269 78),Z3854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1282 u91 91),Z5680,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2215,(R (R Z6778 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z2884 u64 64),(R (R Z7631 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4506 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1570 15),(R (R Z5871 u62 62) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u42 Z2349 42),(R (R Z6981 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 Z3026 121),(R (R Z7829 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),Z5079,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1862 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7201 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,Z5392,Z1101,Z1101⟩,⟨(R u103 Z2057 103),Z6613,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2736 53),Z7466,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),Z5791,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,(R (R Z6855 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2917 57),Z7683,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z619,Z4636,Z619,Z619⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z7032,Z2413,Z2413⟩,(R Z3099 u128 128)⟩,⟨⟨Z890,(R (R Z5163 u62 62) u126 126),Z890,Z890⟩,⟨(R u117 Z1917 117),Z6318,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2606,(R Z7253 u94 94),Z2606,Z2606⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1141,Z5416,Z1141,Z1141⟩,⟨Z2082,(R (R Z6672 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2753,(R (R Z7511 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4248 u62 62) u87 87) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1410,Z5817,Z1410,Z1410⟩,⟨Z2273,Z6901,Z2273,Z2273⟩,⟨(R u121 Z2937 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4684,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1764 u106 106),(R (R Z6098 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2455,(R (R Z7106 u64 64) u128 128),Z2455,Z2455⟩,(R Z3234 u64 64)⟩,⟨⟨Z938,(R Z5200 u87 87),Z938,Z938⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,⟨Z2662,(R (R Z7289 u64 64) u128 128),Z2662,Z2662⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5288 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2010 103),Z6482,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2696,(R (R Z7394 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R (R Z5530 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u42 Z2159 42),(R Z6721 u94 94),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u53 Z2821 53),(R Z7586 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z500 15),Z4398,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1498 u94 94),(R (R Z5852 u62 62) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2321,Z6938,Z2321,Z2321⟩,⟨Z2999,(R (R Z7807 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4723 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1833 4),Z6186,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,Z7173,Z2491,Z2491⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨(R u117 Z1069 117),(R Z5323 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2029 103),(R Z6538 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2717,(R Z7436 u92 92),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z289 15),Z3860,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1299,Z5694,Z1299,Z1299⟩,⟨Z2220,(R Z6796 u94 94),Z2220,Z2220⟩,⟨Z2895,(R Z7641 u92 92),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z563 4),Z4596,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1583 96),Z5966,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2376,(R Z6997 u94 94),Z2376,Z2376⟩,⟨(R u121 Z3037 121),(R (R Z7836 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5086 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6254 u94 94),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7220,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,Z5404,Z1114,Z1114⟩,⟨(R u103 Z2061 103),Z6630,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2740 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4184 u62 62) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1348,Z5797,Z1348,Z1348⟩,⟨Z2242,(R (R Z6862 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z2922 57),(R (R Z7693 u92 92) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4651,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨Z2428,Z7050,Z2428,Z2428⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z901,(R (R Z5170 u62 62) u126 126),Z901,Z901⟩,⟨Z1937,Z6334,Z1937,Z1937⟩,⟨Z2610,Z7262,Z2610,Z2610⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1152,(R Z5473 u91 91),Z1152,Z1152⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6682,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u53 Z2759 53),(R Z7527 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4306 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u32 32),Z5823,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2278,(R Z6907 u94 94),Z2278,Z2278⟩,⟨(R u121 Z2941 121),(R Z7760 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4688 u62 62) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨Z2463,(R Z7123 u92 92),Z2463,Z2463⟩,Z3257⟩,⟨⟨(R Z966 u87 87),(R Z5207 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1966,(R (R Z6398 u64 64) u128 128),Z1966,Z1966⟩,⟨Z2667,Z7299,Z2667,Z2667⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33780 ok33780)
