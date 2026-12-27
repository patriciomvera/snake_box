import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s21929 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 810742494550982700) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 126451891093594) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798001593970114710) (lf 1153029266813255702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 13624254603) (lf 1144013269854765108) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 1022413882368851988) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076843046387410583718) (lf 999900284157624368) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424597)) (node (node (lf 2214797335) (lf 117656066375734) (lf 2214797335) (lf 2214797335)) (node (lf 8523341879) (lf 855785090914435128) (lf 8523341879) (lf 8523341879)) (lf 15906676909) (lf 3539325)) (node (node (lf 12013854883) (lf 6040436812) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1153002877996924942) (lf 15638077641) (lf 15638077641)) (lf 958517) (lf 125353251864652))) (node (node (node (lf 1335443) (lf 94566053494828) (lf 1335443) (lf 1335443)) (node (lf 16040583345) (lf 1080990362728530022) (lf 16040583345) (lf 16040583345)) (node (lf 2105567) (lf 1153025968546758682) (lf 2105567) (lf 2105567)) (lf 3260709)) (node (node (lf 3288473615) (lf 98964368621620) (lf 3288473615) (lf 3288473615)) (node (lf 8120639513) (lf 140752723296278) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642281) (lf 1153024871048380472) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 14564139161) (lf 131949717749814) (lf 14564139161) (lf 14564139161)) (node (lf 1441184869865881632) (lf 1044959920737026108) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 13577312605488510992464) (lf 1026915281966759980)) (node (node (lf 8412526037914533249156) (lf 8322236492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12322920481182758551622) (lf 1153011674090078222) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 66528440295513) (lf 9060679758))) (node (node (node (lf 319495) (lf 1080958476085723180) (lf 319495) (lf 319495)) (node (lf 16174686353) (lf 1022408384273760268) (lf 16174686353) (lf 16174686353)) (node (lf 17248755873) (lf 7305793446681575456800) (lf 17248755873) (lf 17248755873)) (lf 3522871)) (node (node (lf 14027202705) (lf 1080962874669400116) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 124809469231136) (lf 105016045559963) (lf 105016045559963)) (node (lf 909411) (lf 1153030369009254462) (lf 909411) (lf 909411)) (lf 3309929)) (node (node (lf 1548443) (lf 1026922976333381690) (lf 1548443) (lf 1548443)) (node (lf 125357748953220) (lf 1044959921408114758) (lf 125357748953220) (lf 125357748953220)) (lf 958563) (lf 102263507337270)) (node (node (lf 7046766629) (lf 139646433460300) (lf 7046766629) (lf 7046766629)) (node (lf 745555) (lf 140752387686414) (lf 745555) (lf 745555)) (lf 1711436586065756220) (lf 9060712538))) (node (node (node (lf 1253509) (lf 1026915281094344748) (lf 1253509) (lf 1253509)) (node (lf 33538930286629) (lf 1022407284896333838) (lf 33538930286629) (lf 33538930286629)) (node (lf 107598678076771388835266596) (lf 1153024869706203172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260741)) (node (node (lf 1220629) (lf 125351037075510) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 1044959919260631078) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859755) (lf 1153049062452035672) (lf 1859755) (lf 1859755)) (lf 3252619)) (node (node (lf 4228128791) (lf 102262903619642) (lf 4228128791) (lf 4228128791)) (node (lf 5973286983) (lf 1152999579327774732) (lf 5973286983) (lf 5973286983)) (lf 2023603) (lf 8926494774)) (node (node (lf 3020251147) (lf 139646433427534) (lf 3020251147) (lf 3020251147)) (node (lf 12618104419557713788950) (lf 7010456384819777716246) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445881521099733975230) (lf 1144040757645852677)))) (node (node (node (node (lf 286739) (lf 8412526040109193527340) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 131949717749850) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120901657) (lf 1153035863883120662) (lf 8120901657) (lf 8120901657)) (lf 3178773)) (node (node (lf 1155085) (lf 837768492777685044) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1022435872601735188) (lf 34638307581975) (lf 34638307581975)) (node (lf 66527500755045) (lf 999903582692556848) (lf 66527500755045) (lf 66527500755045)) (lf 3408215)) (node (node (lf 3825410069) (lf 8053801014) (lf 3825410069) (lf 3825410069)) (node (lf 4228358193) (lf 972878681226281016) (lf 4228358193) (lf 4228358193)) (lf 8523735143) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 139646433083468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 7305586271203111387150) (lf 6107537483) (lf 6107537483)) (lf 8121147495) (lf 8926462028))) (node (node (node (lf 1089541) (lf 837764093925867564) (lf 1089541) (lf 1089541)) (node (lf 1071961176731369638) (lf 1144040757646032998) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14967054497) (lf 140752387784730) (lf 14967054497) (lf 14967054497)) (lf 3309863)) (node (node (lf 5435957261) (lf 98964368638004) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 1022424877887946778) (lf 101716906541208) (lf 101716906541208)) (node (lf 132506789388489) (lf 1153029269094957112) (lf 132506789388489) (lf 132506789388489)) (lf 3375461)) (node (node (lf 12550627475) (lf 139646433460278) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 124809469476926) (lf 13624713411) (lf 13624713411)) (lf 132507057856689) (lf 94567060668460)) (node (node (lf 10846928731713944436742) (lf 125352379449420) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62127843434573) (lf 999900281875922958) (lf 62127843434573) (lf 62127843434573)) (lf 13872496543863466164280) (lf 1026938371845161046))) (node (node (node (lf 1368199) (lf 963864884029276204) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 1022421578413490188) (lf 3691421747) (lf 3691421747)) (node (lf 827491) (lf 999907979665391648) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 3422724115) (lf 1144013269855338548) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 1022413883442593828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811051) (lf 1153049060707205182) (lf 811051) (lf 811051)) (lf 3285391)) (node (node (lf 12684894349) (lf 102262903521338) (lf 12684894349) (lf 12684894349)) (node (lf 56630687948871) (lf 1044959922079203408) (lf 56630687948871) (lf 56630687948871)) (lf 974931) (lf 9060335670)) (node (node (lf 11342766245) (lf 126450683035726) (lf 11342766245) (lf 11342766245)) (node (lf 117661905731730) (lf 7969669061156398088212) (lf 117661905731730) (lf 117661905731730)) (lf 2089087) (lf 1035953267547095140))) (node (node (node (lf 1384593) (lf 9371981911925203976236) (lf 1384593) (lf 1384593)) (node (lf 93091568025198314593337380) (lf 1022420479036063758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003074085041039229092) (lf 1153030367264423972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375437)) (node (node (lf 12147957909) (lf 8322121782) (lf 12147957909) (lf 12147957909)) (node (lf 12685058221) (lf 1022418282294476848) (lf 12685058221) (lf 12685058221)) (lf 7584194661) (lf 3449251)) (node (node (lf 4228079631) (lf 1026922977675739194) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 999887087601975308) (lf 7047028805) (lf 7047028805)) (lf 1859763) (lf 139646432886791)) (node (node (lf 11611234467) (lf 117655797973078) (lf 11611234467) (lf 11611234467)) (node (lf 135804653084887) (lf 7010483406417541988374) (lf 135804653084887) (lf 135804653084887)) (lf 17249059056) (lf 131950456045680)))) (node (node (node (node (lf 1204357) (lf 837764092583657516) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 139646433460314) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1558312547387064346) (lf 1153049058022850582) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3326229)) (node (node (lf 11610988683) (lf 837768494790950964) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 1022405086409916438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66527500755017) (lf 1153035865627951152) (lf 66527500755017) (lf 66527500755017)) (lf 3539287)) (node (node (lf 5973155865) (lf 1080989262411497526) (lf 5973155865) (lf 5973155865)) (node (lf 4094107697) (lf 140749837197368) (lf 4094107697) (lf 4094107697)) (lf 17114734831) (lf 9060139013)) (node (node (lf 88255274414894044227608580) (lf 1080981565829988428) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535388921869) (lf 7010456380421731205134) (lf 44535388921869) (lf 44535388921869)) (lf 8523800663) (lf 139647037456460))) (node (node (node (lf 565253) (lf 8855274919476792344620) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 139646433460344) (lf 1450033) (lf 1450033)) (node (lf 1777873) (lf 999895885037305888) (lf 1777873) (lf 1777873)) (lf 3244337)) (node (node (lf 9731956877) (lf 98964368736308) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 1022413883174158368) (lf 33539064487979) (lf 33539064487979)) (node (lf 1049465172316979368) (lf 999917876880801848) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506533)) (node (node (lf 10805797005) (lf 1026922976333365306) (lf 10805797005) (lf 10805797005)) (node (lf 6778560579) (lf 1022431477776384068) (lf 6778560579) (lf 6778560579)) (lf 141303419117745) (lf 98964972421172)) (node (node (lf 1035920284480454790) (lf 126451891093580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396576851988690042896) (lf 1153025967741452302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1024123) (lf 117656804851798))) (node (node (node (lf 598033) (lf 94566322126892) (lf 598033) (lf 598033)) (node (lf 3691405331) (lf 1022435872064864268) (lf 3691405331) (lf 3691405331)) (node (lf 1892579) (lf 1153040262600785952) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 10403094675) (lf 102260621656118) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 1044959919126413348) (lf 4094124077) (lf 4094124077)) (node (lf 1958125) (lf 999917877820325958) (lf 1958125) (lf 1958125)) (lf 3457393)) (node (node (lf 1220749) (lf 8486466146488078221370) (lf 1220749) (lf 1220749)) (node (lf 963880284776317062) (lf 1044959922616074328) (lf 963880284776317062) (lf 963880284776317062)) (lf 111830139851395718072385586) (lf 8926216246)) (node (node (lf 11879653541) (lf 139646433181774) (lf 11879653541) (lf 11879653541)) (node (lf 5973254165) (lf 7674584206371291693076) (lf 5973254165) (lf 5973254165)) (lf 1720444884832075838) (lf 125352379449351))) (node (node (node (lf 1646761) (lf 1144008871808827436) (lf 1646761) (lf 1646761)) (node (lf 103916265447573) (lf 1022431474152505358) (lf 103916265447573) (lf 103916265447573)) (node (lf 57731273252903) (lf 999917875538624548) (lf 57731273252903) (lf 57731273252903)) (lf 3359055)) (node (node (lf 3691175955) (lf 125351037091894) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 1022435874480783408) (lf 516155) (lf 516155)) (lf 8389501029) (lf 3187075)) (node (node (lf 270361) (lf 1035930177198932026) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 1153011673955860492) (lf 13490512069) (lf 13490512069)) (lf 8121131109) (lf 963872583764852794)) (node (node (lf 33538124898341) (lf 1035945570361720918) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609976533143) (lf 1153012774138593302) (lf 122609976533143) (lf 122609976533143)) (lf 3547567) (lf 8322482183)))) (node (node (node (node (lf 1597575) (lf 94564040228908) (lf 1597575) (lf 1597575)) (node (lf 11879669903) (lf 9372026978707803340900) (lf 11879669903) (lf 11879669903)) (node (lf 17114587351) (lf 999895884634652698) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 79174434898054) (lf 963869282075770932) (lf 79174434898054) (lf 79174434898054)) (node (lf 3825655833) (lf 1022421579084578838) (lf 3825655833) (lf 3825655833)) (node (lf 62129454227497) (lf 7010609525898806263864) (lf 62129454227497) (lf 62129454227497)) (lf 3359067)) (node (node (lf 14563877015) (lf 1080990361923141686) (lf 14563877015) (lf 14563877015)) (node (lf 1441185969646010416) (lf 1022424880169648188) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 2089199) (lf 94566926090284)) (node (node (lf 99517413531813) (lf 125351037190220) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124496039062568972) (lf 7674566188674247294990) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986667575) (lf 126452897726542))) (node (node (node (lf 1613957) (lf 94563235102764) (lf 1613957) (lf 1613957)) (node (lf 7583703057) (lf 1022399588180606988) (lf 7583703057) (lf 7583703057)) (node (lf 1712289) (lf 1153022670414479392) (lf 1712289) (lf 1712289)) (lf 3522869)) (node (node (lf 11879456909) (lf 1026919679140855860) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 1022421579755667488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 893027) (lf 1153025970828460092) (lf 893027) (lf 893027)) (lf 3424615)) (node (node (lf 12684845205) (lf 102262903504954) (lf 12684845205) (lf 12684845205)) (node (lf 125907571876035) (lf 140752723673156) (lf 125907571876035) (lf 125907571876035)) (lf 9445818464107209818288) (lf 98964099989511)) (node (node (lf 3825541159) (lf 131949717749836) (lf 3825541159) (lf 3825541159)) (node (lf 16174948553) (lf 1153035863346249742) (lf 16174948553) (lf 16174948553)) (lf 2089211) (lf 131950455947354))) (node (node (node (lf 1253511) (lf 94566053789740) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 1022398488803180558) (lf 12148170899) (lf 12148170899)) (node (lf 64328477483045) (lf 1153012775078117412) (lf 64328477483045) (lf 64328477483045)) (lf 3440961)) (node (node (lf 14161207443) (lf 1144016568389681206) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 1022421580158320678) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958115) (lf 999917878491414608) (lf 1958115) (lf 1958115)) (lf 3424627)) (node (node (lf 2214813719) (lf 1026922976333479994) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 140753059471464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007251) (lf 126452897726518)) (node (node (lf 15637815465) (lf 1144040757645852750) (lf 15637815465) (lf 15637815465)) (node (lf 1531287650886516756) (lf 7674674278363839266836) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 141304358756543) (lf 1080990363466727526))) (node (node (node (lf 2885787659) (lf 963869282075590708) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759956) (lf 140752723230734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135805189808295) (lf 1153030367398641702) (lf 135805189808295) (lf 135805189808295)) (lf 3211601)) (node (node (lf 963853893275631750) (lf 117653784674358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1040447) (lf 140749300523056) (lf 1040447) (lf 1040447)) (lf 8389500973) (lf 3416479)) (node (node (lf 2617548835) (lf 102262903865402) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 7231970430594467725324) (lf 14027399365) (lf 14027399365)) (lf 1024117) (lf 1144016568860000314)) (node (node (lf 26941055082509) (lf 1144031961553010774) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 1153022669743390742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913) (lf 139646433460229))))) (node (node (node (node (node (lf 155655) (lf 6862999537914772619308) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 126452159529050) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 999907978994302998) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 10403045515) (lf 837768491838160948) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 1022418280415428628) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076870067985174806694) (lf 1153022671488221232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473749)) (node (node (lf 3825410071) (lf 125351037190198) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 1022421581366280248) (lf 17114325179) (lf 17114325179)) (lf 7584211047) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 131948912164940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 5682272792713718054926) (lf 15638143177) (lf 15638143177)) (lf 16443547829) (lf 126450682920965))) (node (node (node (lf 1597587) (lf 94566321930284) (lf 1597587) (lf 1597587)) (node (lf 16040468623) (lf 9372026979807314968678) (lf 16040468623) (lf 16040468623)) (node (lf 1826977) (lf 1153030366593335322) (lf 1826977) (lf 1826977)) (lf 3309861)) (node (node (lf 5435957263) (lf 1144013269854945332) (lf 5435957263) (lf 5435957263)) (node (lf 94300641405253634983526424) (lf 1022405086678351898) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108807456308923179341512744) (lf 999903583229427768) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539291)) (node (node (lf 1269787) (lf 1144046255204073526) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 140752723607612) (lf 1597507) (lf 1597507)) (lf 13577312605488510992432) (lf 1035922481221517356)) (node (node (lf 8412526040113556504708) (lf 139646433181772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12322920481182758551566) (lf 1153012773601722382) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 66528305946681) (lf 9060712526))) (node (node (node (lf 581639) (lf 94566053675052) (lf 581639) (lf 581639)) (node (lf 132503030833297) (lf 1022413881831981068) (lf 132503030833297) (lf 132503030833297)) (node (lf 17248690337) (lf 7674728328156437577760) (lf 17248690337) (lf 17248690337)) (lf 3178809)) (node (node (lf 1204243) (lf 1080962874937835572) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1044959918857977888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909387) (lf 7969930293024530235454) (lf 909387) (lf 909387)) (lf 3342697)) (node (node (lf 10805747853) (lf 1035930175722340410) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 140754334302278) (lf 1630279) (lf 1630279)) (lf 958547) (lf 8926101558)) (node (node (lf 3825606697) (lf 117653784674382) (lf 3825606697) (lf 3825606697)) (node (lf 6107619411) (lf 1153049057485979662) (lf 6107619411) (lf 6107619411)) (lf 1711436586065690684) (lf 139646433181701))) (node (node (node (lf 1384581) (lf 1026915281362780204) (lf 1384581) (lf 1384581)) (node (lf 33538930286613) (lf 1022408384407977998) (lf 33538930286613) (lf 33538930286613)) (node (lf 128108474179749) (lf 1153025969217847332) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 3556974613) (lf 126450682921014) (lf 3556974613) (lf 3556974613)) (node (lf 103916399665325) (lf 140752723427366) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663147) (lf 140753059430504) (lf 1663147) (lf 1663147)) (lf 3375481)) (node (node (lf 4228128783) (lf 1144016568389943354) (lf 4228128783) (lf 4228128783)) (node (lf 7047028807) (lf 6051198665889813790732) (lf 7047028807) (lf 7047028807)) (lf 2056419) (lf 9060712502)) (node (node (lf 3959775267) (lf 139646433460302) (lf 3959775267) (lf 3959775267)) (node (lf 12618104419007622332438) (lf 999883789738131478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445881521099197104318) (lf 1144040757645852679)))) (node (node (node (node (lf 548899) (lf 8855247897879028072492) (lf 548899) (lf 548899)) (node (lf 6936768500368374268044) (lf 1144046255204073562) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12691900403601495359512) (lf 1153040261929697302) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195157)) (node (node (lf 9887652990688889487364) (lf 8412553066105004310580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93694038668630720082395158) (lf 124809469132820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 57731273498697) (lf 1153025970023153712) (lf 57731273498697) (lf 57731273498697)) (lf 3424599)) (node (node (lf 5972893717) (lf 8322236470) (lf 5972893717) (lf 5972893717)) (node (lf 4228358177) (lf 1022435875017654328) (lf 4228358177) (lf 4228358177)) (lf 7449927759) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 117653784674380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 999881590177972238) (lf 6107553867) (lf 6107553867)) (lf 8121147479) (lf 9060679756))) (node (node (node (lf 106501) (lf 7896044227642150830124) (lf 106501) (lf 106501)) (node (lf 1071953479747289230) (lf 131949717815408) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 17248805073) (lf 1153049058291286042) (lf 17248805073) (lf 17248805073)) (lf 3244331)) (node (node (lf 3288604689) (lf 1035926877187555380) (lf 3288604689) (lf 3288604689)) (node (lf 12416516248) (lf 1022435873004388378) (lf 12416516248) (lf 12416516248)) (node (lf 1080992019110461640) (lf 999907981276004408) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391845)) (node (node (lf 12550627467) (lf 102259816497210) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 1044959920871243838) (lf 13624729795) (lf 13624729795)) (lf 141303419347121) (lf 94566926483500)) (node (node (lf 10847144904496058220550) (lf 125352647884876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523155985) (lf 1153022669206519822) (lf 44535523155985) (lf 44535523155985)) (lf 13872496543863466033208) (lf 1035945571099918422))) (node (node (node (lf 1630343) (lf 94564040425516) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1022424876948422668) (lf 3959857203) (lf 3959857203)) (node (lf 843875) (lf 1153030366995988512) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 1812127763) (lf 102259682132022) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1022418281489170468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007659) (lf 1153035866970128452) (lf 1007659) (lf 1007659)) (lf 3375473)) (node (node (lf 1319053) (lf 1144016568389845050) (lf 1319053) (lf 1319053)) (node (lf 98531217785703672605851654) (lf 140751447810128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 117656670355510)) (node (node (lf 11879653543) (lf 131948912263246) (lf 11879653543) (lf 11879653543)) (node (lf 5973368901) (lf 6789122476433113088020) (lf 5973368901) (lf 5973368901)) (lf 1720444884832141422) (lf 1035953267681312868))) (node (node (node (lf 1646737) (lf 1080958476891324460) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337364) (lf 1022421578547707918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707908163813707907236) (lf 7969930278730879074340) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440973)) (node (node (lf 810731505810817156) (lf 139646433067062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916332548268) (lf 846773493613166640) (lf 103916332548268) (lf 103916332548268)) (lf 8389533805) (lf 3473785)) (node (node (lf 4228046863) (lf 1026922977944174650) (lf 4228046863) (lf 4228046863)) (node (lf 5973352521) (lf 7231862344203410636812) (lf 5973352521) (lf 5973352521)) (lf 9224480056518695862450) (lf 139647037456438)) (node (node (lf 12550774955) (lf 117656066408534) (lf 12550774955) (lf 12550774955)) (node (lf 122610110881943) (lf 7969714098252183502870) (lf 122610110881943) (lf 122610110881943)) (lf 3162371) (lf 1144046255808168048)))) (node (node (node (node (lf 1138823) (lf 94563100704812) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 1035953266674679908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1558312547386998810) (lf 7010483408616565243930) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162391)) (node (node (lf 11611021453) (lf 837768495059386420) (lf 11611021453) (lf 11611021453)) (node (lf 1515577) (lf 1022408384944848918) (lf 1515577) (lf 1515577)) (node (lf 66527500754985) (lf 1153040263674527792) (lf 66527500754985) (lf 66527500754985)) (lf 3211609)) (node (node (lf 10268893333) (lf 125352379449398) (lf 10268893333) (lf 10268893333)) (node (lf 4094107681) (lf 140752723574840) (lf 4094107681) (lf 4094107681)) (lf 1974511) (lf 810742499852582956)) (node (node (lf 99517413499043) (lf 117655797940300) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 999883789201260558) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 117656804573262))) (node (node (node (lf 1155205) (lf 837764096744439852) (lf 1155205) (lf 1155205)) (node (lf 3288702993) (lf 124807724097604) (lf 3288702993) (lf 3288702993)) (node (lf 2105561) (lf 1153018272367902752) (lf 2105561) (lf 2105561)) (lf 3309873)) (node (node (lf 10805715087) (lf 1144013269855060020) (lf 10805715087) (lf 10805715087)) (node (lf 33539064422427) (lf 828750299010629664) (lf 33539064422427) (lf 33539064422427)) (node (lf 1080992019110232232) (lf 1153040264211398712) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539301)) (node (node (lf 12684894363) (lf 1035930175722324026) (lf 12684894363) (lf 12684894363)) (node (lf 6778593349) (lf 1022435875822960708) (lf 6778593349) (lf 6778593349)) (lf 9445818464107210014928) (lf 98964972716084)) (node (node (lf 1384489) (lf 126452159529036) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 1153029266276384782) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1040507) (lf 117656804884566))) (node (node (node (lf 598057) (lf 8412679162496524402732) (lf 598057) (lf 598057)) (node (lf 3959840803) (lf 124809469067276) (lf 3959840803) (lf 3959840803)) (node (lf 1859779) (lf 1044957170078908448) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 14161191059) (lf 1080966172666970166) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 140752723410980) (lf 8389107771) (lf 8389107771)) (node (lf 1941731) (lf 1153040265150922822) (lf 1941731) (lf 1941731)) (lf 3482023)) (node (node (lf 1548437) (lf 8855401027962940342330) (lf 1548437) (lf 1548437)) (node (lf 1035937878814244998) (lf 140751984681048) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023669) (lf 6040240135)) (node (node (lf 12416524453) (lf 1035953265466703950) (lf 12416524453) (lf 12416524453)) (node (lf 1531287650886631492) (lf 999889287162134548) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 14093884496544902529086) (lf 125353386246244))) (node (node (node (lf 7379454317793767374980) (lf 837768490630168628) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 1022435872199081998) (lf 101716973625493) (lf 101716973625493)) (node (lf 108203214782563847118798918) (lf 1153049058962374692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440975)) (node (node (lf 5838921751) (lf 8053702710) (lf 5838921751) (lf 5838921751)) (node (lf 8523341883) (lf 1044959919931719728) (lf 8523341883) (lf 8523341883)) (lf 7315693645) (lf 3219847)) (node (node (lf 270353) (lf 1080966173204283450) (lf 270353) (lf 270353)) (node (lf 14027399367) (lf 1153018271025725452) (lf 14027399367) (lf 14027399367)) (lf 991349) (lf 102263507599418)) (node (node (lf 24741897609229) (lf 1080981566635507798) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804653068439) (lf 999895884366217238) (lf 135804653068439) (lf 135804653068439)) (lf 3383707) (lf 9060712568)))) (node (node (node (node (lf 1204363) (lf 1026915279751790636) (lf 1204363) (lf 1204363)) (node (lf 12819243175) (lf 125352648048740) (lf 12819243175) (lf 12819243175)) (node (lf 17047478486) (lf 1153018271965249562) (lf 17047478486) (lf 17047478486)) (lf 3178789)) (node (node (lf 1187857) (lf 98962086920244) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1022424877619511318) (lf 8120639543) (lf 8120639543)) (node (lf 66527500738633) (lf 7231970454783723536440) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)) (node (node (lf 12416393365) (lf 126451891093558) (lf 12416393365) (lf 12416393365)) (node (lf 1441185969646010400) (lf 1022431477239513148) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1974385) (lf 94566926106668)) (node (node (lf 125906229502117) (lf 126450683035724) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531337228) (lf 999887087736193038) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17114783975) (lf 131950321729614))) (node (node (node (lf 1105927) (lf 963864884029259820) (lf 1105927) (lf 1105927)) (node (lf 11216124826914660876304) (lf 1022401787203895308) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2105505) (lf 999902482107170848) (lf 2105505) (lf 2105505)) (lf 3359031)) (node (node (lf 14026940557) (lf 1026919679409291316) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 1022424878290599968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007725) (lf 999913479102660668) (lf 1007725) (lf 1007725)) (lf 3457383)) (node (node (lf 1269909) (lf 1144016568389828666) (lf 1269909) (lf 1269909)) (node (lf 109964384813188) (lf 1022431477910601798) (lf 109964384813188) (lf 109964384813188)) (lf 9445818464106941382832) (lf 98964972994612)) (node (node (lf 7046766631) (lf 1144046255204073548) (lf 7046766631) (lf 7046766631)) (node (lf 16174948497) (lf 999917874062229518) (lf 16174948497) (lf 16174948497)) (lf 2056379) (lf 9060679770))) (node (node (node (lf 1384583) (lf 94566322225196) (lf 1384583) (lf 1384583)) (node (lf 12550824083) (lf 1022399588314824718) (lf 12550824083) (lf 12550824083)) (node (lf 57731139018789) (lf 6936768495413189017636) (lf 57731139018789) (lf 57731139018789)) (lf 3522881)) (node (node (lf 12013756563) (lf 5235114038) (lf 12013756563) (lf 12013756563)) (node (lf 4094074925) (lf 1022424878693253158) (lf 4094074925) (lf 4094074925)) (node (lf 1958091) (lf 140752388227152) (lf 1958091) (lf 1958091)) (lf 3473779)) (node (node (lf 2214813711) (lf 1035930175722438714) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 140754334580840) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 131950321729590)) (node (node (lf 15637881001) (lf 131949449314382) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 1153022669609173012) (lf 1761367) (lf 1761367)) (lf 140204310257855) (lf 126452897874022))) (node (node (node (lf 5033271307) (lf 98962086740020) (lf 5033271307) (lf 5033271307)) (node (lf 9002839869819446395028) (lf 140754333843470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076870068535266394310) (lf 1153035864956862502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369)) (node (node (lf 117657945956486) (lf 1026938369496236086) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228341815) (lf 846777891659677752) (lf 4228341815) (lf 4228341815)) (lf 7315497005) (lf 3441021)) (node (node (lf 2885984291) (lf 1144016568390189114) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 1153024868095590412) (lf 14564270277) (lf 14564270277)) (lf 8389566517) (lf 9060335692)) (node (node (lf 33538393350157) (lf 125352379449434) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571222) (lf 999902481436082198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681) (lf 139646903238780))))) (node (node (node (node (node (lf 155659) (lf 810742496027377708) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1144040757645852762) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901719) (lf 1153030366324899862) (lf 8120901719) (lf 8120901719)) (lf 3260685)) (node (node (lf 13624270987) (lf 837768491972378676) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1022420479438716948) (lf 31339772698647) (lf 31339772698647)) (node (lf 1908841) (lf 1153024870511509552) (lf 1908841) (lf 1908841)) (lf 3490133)) (node (node (lf 5972893719) (lf 126450683035702) (lf 5972893719) (lf 5972893719)) (node (lf 17047216314) (lf 882806688678707256) (lf 17047216314) (lf 17047216314)) (lf 8523751535) (lf 3383707)) (node (node (lf 1351717) (lf 8053702732) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 5903633721598635327502) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 126452897726540))) (node (node (node (lf 1597603) (lf 1144008871808253996) (lf 1597603) (lf 1597603)) (node (lf 12819193999) (lf 126452159676518) (lf 12819193999) (lf 12819193999)) (node (lf 14967054545) (lf 1153035864151556122) (lf 14967054545) (lf 14967054545)) (lf 3162407)) (node (node (lf 2214731789) (lf 98962086936628) (lf 2214731789) (lf 2214731789)) (node (lf 12416614568) (lf 828747000475746330) (lf 12416614568) (lf 12416614568)) (node (lf 108807751488355205487591464) (lf 1153025970560024632) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3318163)) (node (node (lf 3959644171) (lf 8322482230) (lf 3959644171) (lf 3959644171)) (node (lf 4765294659) (lf 1022424880303865918) (lf 4765294659) (lf 4765294659)) (lf 13577312605488510795824) (lf 1080958477495304236)) (node (node (lf 1368103) (lf 1035953265466703948) (lf 1368103) (lf 1368103)) (node (lf 12322920480632667160590) (lf 999895883829346318) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 66527500640313) (lf 139647037456462))) (node (node (node (lf 1171591) (lf 94566322110508) (lf 1171591) (lf 1171591)) (node (lf 1080961228892078224) (lf 828739303894351884) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1153043564894748832) (lf 1153029267484344352) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3277113)) (node (node (lf 1543675923) (lf 98964368982068) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 140752723378208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909355) (lf 1153035866567475262) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 12684894357) (lf 1080966172667134010) (lf 12684894357) (lf 12684894357)) (node (lf 56630151028807) (lf 1022435876628267088) (lf 56630151028807) (lf 56630151028807)) (lf 958515) (lf 9060319286)) (node (node (lf 7046832169) (lf 1026938369496236110) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 5903633724897170210836) (lf 14430134467) (lf 14430134467)) (lf 14020088513050675347516) (lf 139646433181703))) (node (node (node (lf 1646725) (lf 9371972904725949218860) (lf 1646725) (lf 1646725)) (node (lf 31339638464533) (lf 1022413881966198798) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705543946405) (lf 999906880422182948) (lf 134705543946405) (lf 134705543946405)) (lf 3211591)) (node (node (lf 10182836929063844724740) (lf 131948912148534) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 140754334040102) (lf 12685107381) (lf 12685107381)) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 1812127759) (lf 8486529196882861523002) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 6789068428839538032652) (lf 5436416069) (lf 5436416069)) (lf 2056403) (lf 139646432886789)) (node (node (lf 10994520700901422022666) (lf 1026938369496268886) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122610110882003) (lf 1153006177068728342) (lf 122610110882003) (lf 122610110882003)) (lf 9408965512754617893054) (lf 1144040758250029158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742499248603180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 8322482266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311374549144) (lf 1044957169407819798) (lf 119311374549144) (lf 119311374549144)) (lf 3227925)) (node (node (lf 9887797105876965343236) (lf 8486340042399976734772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 1044959918052671508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66528037642343) (lf 1153029268558086192) (lf 66528037642343) (lf 66528037642343)) (lf 3473751)) (node (node (lf 3825475609) (lf 139646433181750) (lf 3825475609) (lf 3825475609)) (node (lf 4228325425) (lf 122058139525176) (lf 4228325425) (lf 4228325425)) (lf 8523735119) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 1026938369496236108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521035) (lf 1153003977508569102) (lf 6107521035) (lf 6107521035)) (lf 8121147447) (lf 8926494796))) (node (node (node (lf 172037) (lf 837764094731173932) (lf 172037) (lf 172037)) (node (lf 1071961176731369614) (lf 1144046255204139120) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14966988961) (lf 6789149504627947126816) (lf 14966988961) (lf 14966988961)) (lf 3375405)) (node (node (lf 5436088337) (lf 1080962874132348980) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 1022407286104293408) (lf 101716906541208) (lf 101716906541208)) (node (lf 1080992019110461608) (lf 1153030368606601272) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424613)) (node (node (lf 102264984453258) (lf 963872580610654266) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 140752723623998) (lf 14161600707) (lf 14161600707)) (lf 141303419314353) (lf 94567060701228)) (node (node (lf 10847144912192706764806) (lf 1144039658134208588) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62127843418185) (lf 999902480899211278) (lf 62127843418185) (lf 62127843418185)) (lf 13872496543862660726840) (lf 1080981567373705302))) (node (node (node (lf 204817) (lf 1026915279751987244) (lf 204817) (lf 204817)) (node (lf 3959873587) (lf 1022425976460066828) (lf 3959873587) (lf 3959873587)) (node (lf 811043) (lf 999913477223612448) (lf 811043) (lf 811043)) (lf 3473723)) (node (node (lf 3422773267) (lf 102259816349750) (lf 3422773267) (lf 3422773267)) (node (lf 1548349) (lf 1022420480512458788) (lf 1548349) (lf 1548349)) (node (lf 614443) (lf 140752388128836) (lf 614443) (lf 614443)) (lf 3408241)) (node (node (lf 1548449) (lf 963872580879171642) (lf 1548449) (lf 1548449)) (node (lf 98531217821732469624815622) (lf 140752723771472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811059) (lf 117656804573238)) (node (node (lf 12416524455) (lf 8053801038) (lf 12416524455) (lf 12416524455)) (node (lf 5973368853) (lf 7969714097152671875092) (lf 5973368853) (lf 5973368853)) (lf 14093884496544902529086) (lf 1080989263820882020))) (node (node (node (lf 1384601) (lf 94566322470956) (lf 1384601) (lf 1384601)) (node (lf 101716973740197) (lf 1022424877082640398) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003074083391570215076) (lf 999913477492047908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 1237015) (lf 117653516173366) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1022420481317765168) (lf 1564735) (lf 1564735)) (lf 7584194637) (lf 3506553)) (node (node (lf 1288063580436119574) (lf 9371972912422530613306) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7047094345) (lf 7969732107153134878732) (lf 7047094345) (lf 7047094345)) (lf 2007157) (lf 102263507484730)) (node (node (lf 1532075) (lf 1144031961552732246) (lf 1532075) (lf 1532075)) (node (lf 119311441649815) (lf 999887088273063958) (lf 119311441649815) (lf 119311441649815)) (lf 3416479) (lf 8322482181)))) (node (node (node (node (lf 1204359) (lf 94563234922540) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 9371981942711529554020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696388194831515674) (lf 999887088541499418) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 774698310208405636) (lf 9371783757939645825076) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825655861) (lf 828744801452490774) (lf 3825655861) (lf 3825655861)) (node (lf 66528037642341) (lf 140752387964976) (lf 66528037642341) (lf 66528037642341)) (lf 3277145)) (node (node (lf 10805780631) (lf 125352647884854) (lf 10805780631) (lf 10805780631)) (node (lf 4094042145) (lf 140749837393976) (lf 4094042145) (lf 4094042145)) (lf 17114718439) (lf 94566925910060)) (node (node (lf 125905692565667) (lf 117656066375756) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386436) (lf 1153006176531857422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7986798679) (lf 9060433998))) (node (node (node (lf 1220741) (lf 837764097012875308) (lf 1220741) (lf 1220741)) (node (lf 7583703085) (lf 1022395190134030348) (lf 7583703085) (lf 7583703085)) (node (lf 1777825) (lf 999900283083882528) (lf 1777825) (lf 1777825)) (lf 3391797)) (node (node (lf 11879456911) (lf 8486529193584326639668) (lf 11879456911) (lf 11879456911)) (node (lf 32439015923739) (lf 1022418281220735008) (lf 32439015923739) (lf 32439015923739)) (node (lf 1080992018976014504) (lf 140752388030520) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359079)) (node (node (lf 1319067) (lf 1080966172667117626) (lf 1319067) (lf 1319067)) (node (lf 6778626117) (lf 124809469526084) (lf 6778626117) (lf 6778626117)) (lf 9445818464107210014896) (lf 98965106933812)) (node (node (lf 2751782949) (lf 1144040757645852748) (lf 2751782949) (lf 2751782949)) (node (lf 12396716465226540187664) (lf 999907978457432078) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1007707) (lf 1144031962157006934))) (node (node (node (lf 79791760605869320014184452) (lf 963864886579478572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 1044959917515800588) (lf 12550840499) (lf 12550840499)) (node (lf 1859747) (lf 140752387833888) (lf 1859747) (lf 1859747)) (lf 3375425)) (node (node (lf 10403111059) (lf 102262634922038) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504365) (lf 1022418281623388198) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941707) (lf 140752388145222) (lf 1941707) (lf 1941707)) (lf 3359091)) (node (node (lf 1548429) (lf 963872582892437562) (lf 1548429) (lf 1548429)) (node (lf 8486466154191170060422) (lf 140752723837016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 9060433974)) (node (node (lf 15637749925) (lf 125352379449422) (lf 15637749925) (lf 15637749925)) (node (lf 1531287650886631444) (lf 1153018271562596372) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 141304358953151) (lf 1144039658604183652))) (node (node (node (lf 1006739467) (lf 98961147215924) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 124809469083662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 108203214782563847118798886) (lf 1153018272770555942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457359)) (node (node (lf 84023517546404981246148614) (lf 8322138166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516151) (lf 140749300326448) (lf 516151) (lf 516151)) (lf 7315693613) (lf 3375485)) (node (node (lf 1319065) (lf 1080966173472718906) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 7231952416195958210572) (lf 14564270279) (lf 14564270279)) (lf 8121131061) (lf 102263507845178)) (node (node (lf 33538124898317) (lf 117656066654294) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116066455) (lf 1153018271696814102) (lf 135804116066455) (lf 135804116066455)) (lf 3178761) (lf 139646903238776)))) (node (node (node (node (lf 1335435) (lf 1035922479140749356) (lf 1335435) (lf 1335435)) (node (lf 11879637135) (lf 1144039658134372452) (lf 11879637135) (lf 11879637135)) (node (lf 1827033) (lf 999900282681229338) (lf 1827033) (lf 1827033)) (lf 3195173)) (node (node (lf 1140973581) (lf 1080962874132234292) (lf 1140973581) (lf 1140973581)) (node (lf 8120639541) (lf 124809469149206) (lf 8120639541) (lf 8120639541)) (node (lf 66527500738601) (lf 7969840217733447778360) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)) (node (node (lf 14563877013) (lf 126452159529014) (lf 14563877013) (lf 14563877013)) (node (lf 1441185969645944864) (lf 1022435875286089788) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 62129856913457) (lf 94567060324396)) (node (node (lf 6641602578041397330052) (lf 131948912263244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139599) (lf 1153009475066789902) (lf 44535523139599) (lf 44535523139599)) (lf 17114783959) (lf 131950455947342))) (node (node (node (lf 122887) (lf 94564040409132) (lf 122887) (lf 122887)) (node (lf 16174686381) (lf 1022405085738827788) (lf 16174686381) (lf 16174686381)) (node (lf 17248755921) (lf 1153024869437767712) (lf 17248755921) (lf 17248755921)) (lf 3408183)) (node (node (lf 11879587985) (lf 8855473082258443518004) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 1022431475360464928) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 893003) (lf 140752388063292) (lf 893003) (lf 893003)) (lf 3506535)) (node (node (lf 12684845197) (lf 963872580610670650) (lf 12684845197) (lf 12684845197)) (node (lf 1026930679425286276) (lf 1022435875957178438) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445818463007429755056) (lf 1144013270325116980)) (node (node (lf 3288670245) (lf 8322482252) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 1153040261392826382) (lf 131955422724240) (lf 131955422724240)) (lf 1711436586065756268) (lf 8322236421))) (node (node (node (lf 1646727) (lf 1144008871808548908) (lf 1646727) (lf 1646727)) (node (lf 1482805) (lf 1022401787338113038) (lf 1482805) (lf 1482805)) (node (lf 107598678076773038304280644) (lf 1153018272636338212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 14161240211) (lf 117653516156982) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 1022431475763118118) (lf 8389107765) (lf 8389107765)) (node (lf 1958059) (lf 1153049061915164752) (lf 1958059) (lf 1958059)) (lf 3506547)) (node (node (lf 4228128795) (lf 1080966172667232314) (lf 4228128795) (lf 4228128795)) (node (lf 4899528773) (lf 5903597691702104670220) (lf 4899528773) (lf 4899528773)) (lf 2023651) (lf 8926462006)) (node (node (lf 1400875) (lf 131949717749838) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 1153025968144105492) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334) (lf 126452159528965))) (node (node (node (lf 9597722763) (lf 98964100005940) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1022405086275698708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076870068535266394278) (lf 1153040263003439142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260753)) (node (node (lf 117657878806662) (lf 1035945568885194806) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705591) (lf 1022420481854636088) (lf 69823216705591) (lf 69823216705591)) (lf 16175177957) (lf 3473789)) (node (node (lf 11208532131) (lf 1144016568390221882) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1153025967607234572) (lf 15638012101) (lf 15638012101)) (lf 958565) (lf 117656804573260)) (node (node (lf 33538124849165) (lf 125352647884890) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076770979996205891734) (lf 1153024868766679062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449) (lf 139646433460231))))) (node (node (node (node (node (lf 286731) (lf 810742496966901804) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 131949449314394) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120901705) (lf 999913476552523798) (lf 8120901705) (lf 8120901705)) (lf 3326221)) (node (node (lf 7453250302387237781643) (lf 7896044232040197341236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 1022424877485293588) (lf 65424767508519) (lf 65424767508519)) (node (lf 62129454243941) (lf 7969849220534656024624) (lf 62129454243941) (lf 62129454243941)) (lf 3359063)) (node (node (lf 2214797333) (lf 131948912263222) (lf 2214797333) (lf 2214797333)) (node (lf 4228358201) (lf 1022424879901212728) (lf 4228358201) (lf 4228358201)) (lf 7584211023) (lf 3408255)) (node (node (lf 55528894341157) (lf 8322138188) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 7010438366023221690382) (lf 5302231115) (lf 5302231115)) (lf 8523817079) (lf 131950321729612))) (node (node (node (lf 7158066364012550996100) (lf 837764093791649836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819161231) (lf 1144040757646000230) (lf 12819161231) (lf 12819161231)) (node (lf 17248805081) (lf 1153040262198132762) (lf 17248805081) (lf 17248805081)) (lf 3211559)) (node (node (lf 3288473613) (lf 98964100202548) (lf 3288473613) (lf 3288473613)) (node (lf 12416614552) (lf 1022420479841370138) (lf 12416614552) (lf 12416614552)) (node (lf 132506789404901) (lf 7969876246530466807864) (lf 132506789404901) (lf 132506789404901)) (lf 3514795)) (node (node (lf 6107389979) (lf 139646433427510) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 1022431477373730878) (lf 13356277955) (lf 13356277955)) (lf 132507192074417) (lf 94566926450732)) (node (node (lf 56628540153895) (lf 1080989262411497548) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1153018271159943182) (lf 1712209) (lf 1712209)) (lf 13872496543863466164312) (lf 117656804606038))) (node (node (node (lf 1237127) (lf 1144008871808434220) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1022420478901846028) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 7674737335355692335136) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 1812111379) (lf 1144013269855305780) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1022408385884373028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811083) (lf 140752388079678) (lf 811083) (lf 811083)) (lf 3457387)) (node (node (lf 1319061) (lf 102262635085882) (lf 1319061) (lf 1319061)) (node (lf 56630151012419) (lf 124809469624400) (lf 56630151012419) (lf 56630151012419)) (lf 974947) (lf 8926117942)) (node (node (lf 7046897705) (lf 117655797940302) (lf 7046897705) (lf 7046897705)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 1711436585663037500) (lf 139647037456474))) (node (node (node (lf 1253521) (lf 1035922480617537580) (lf 1253521) (lf 1253521)) (node (lf 33538661720085) (lf 1022418280012775438) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003074085041039229124) (lf 1153029267752779812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 12147925139) (lf 8053686326) (lf 12147925139) (lf 12147925139)) (node (lf 12685107373) (lf 828759095103651888) (lf 12685107373) (lf 12685107373)) (lf 1941613) (lf 3424633)) (node (node (lf 4228079639) (lf 8855464078357723643962) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 7674566187574735667212) (lf 5973286981) (lf 5973286981)) (lf 1859795) (lf 139646903238710)) (node (node (lf 1417387) (lf 1080981565830021206) (lf 1417387) (lf 1417387)) (node (lf 122610110881991) (lf 6789122477532624715798) (lf 122610110881991) (lf 122610110881991)) (lf 17249067249) (lf 131949717749767)))) (node (node (node (node (lf 1138821) (lf 9371756731943835041836) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 139646433427546) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1558312547387064394) (lf 140752387751958) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277077)) (node (node (lf 9887797121270329483268) (lf 8855274923874838855732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855638) (lf 140752723279892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62129454243913) (lf 1153030368069730352) (lf 62129454243913) (lf 62129454243913)) (lf 3490135)) (node (node (lf 5972959257) (lf 1035953265466703926) (lf 5972959257) (lf 5972959257)) (node (lf 4228325409) (lf 1044959920468590648) (lf 4228325409) (lf 4228325409)) (lf 16175194343) (lf 3539327)) (node (node (lf 88255274414894044026257412) (lf 1035945568885194828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624688778) (lf 5903651735997144842254) (lf 13624688778) (lf 13624688778)) (lf 8523800679) (lf 9060712524))) (node (node (node (lf 303109) (lf 8412553061706957799468) (lf 303109) (lf 303109)) (node (lf 1071961176328683662) (lf 1144046255204171888) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 17248805025) (lf 8560036935707285307424) (lf 17248805025) (lf 17248805025)) (lf 3457325)) (node (node (lf 5436219409) (lf 98964100300852) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 1022408385615937568) (lf 1531963) (lf 1531963)) (node (lf 8855486620552901755048) (lf 1153035866164822072) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457381)) (node (node (lf 10805797013) (lf 102260621803578) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1022425980218163268) (lf 1613893) (lf 1613893)) (lf 132506789224625) (lf 1144008872412823596)) (node (node (lf 15503532199) (lf 1080990361923141708) (lf 15503532199) (lf 15503532199)) (node (lf 62127843418129) (lf 1153024868229808142) (lf 62127843418129) (lf 62127843418129)) (lf 13872496542763149099064) (lf 117656670634070))) (node (node (node (lf 335889) (lf 94566053691436) (lf 335889) (lf 335889)) (node (lf 3691405347) (lf 1022431474018287628) (lf 3691405347) (lf 3691405347)) (node (lf 1876195) (lf 1153035864554209312) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 10134659219) (lf 963872580610506806) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 1022424878559035428) (lf 4094124085) (lf 4094124085)) (node (lf 109412288176133264657432618) (lf 1153035867104346182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3441009)) (node (node (lf 12684796045) (lf 8412679170193105797178) (lf 12684796045) (lf 12684796045)) (node (lf 127008023044291) (lf 124809469689944) (lf 127008023044291) (lf 127008023044291)) (lf 679987) (lf 6040240133)) (node (node (lf 15637749927) (lf 8322236494) (lf 15637749927) (lf 15637749927)) (node (lf 5570600981) (lf 999887088138846228) (lf 5570600981) (lf 5570600981)) (lf 1720444884832141374) (lf 1080989263955099748))) (node (node (node (lf 1646745) (lf 1144008871808794668) (lf 1646745) (lf 1646745)) (node (lf 103916265447589) (lf 1022425976594284558) (lf 103916265447589) (lf 103916265447589)) (node (lf 1892455) (lf 1153035864822644772) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 5838675991) (lf 6040436790) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 1022424879364341808) (lf 4228341815) (lf 4228341815)) (lf 7584194605) (lf 3539321)) (node (node (lf 1318945) (lf 8855473085556978401338) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 999889286625263628) (lf 7047159881) (lf 7047159881)) (lf 8389599349) (lf 102263641718842)) (node (node (lf 1417261) (lf 1026938371106963542) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 1153009475603660822) (lf 118211661586583) (lf 118211661586583)) (lf 3514795) (lf 8926494840)))) (node (node (node (node (lf 1335431) (lf 963864884029079596) (lf 1335431) (lf 1335431)) (node (lf 12819243179) (lf 1080989263216902244) (lf 12819243179) (lf 12819243179)) (node (lf 12765696388194831515674) (lf 1153009475872096282) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277079)) (node (node (lf 5301739535) (lf 98961281613876) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 1022420479572934678) (lf 66524279136309) (lf 66524279136309)) (node (lf 62129454227529) (lf 1153049059767681072) (lf 62129454227529) (lf 62129454227529)) (lf 3342681)) (node (node (lf 12416393367) (lf 1144039658134208566) (lf 12416393367) (lf 12416393367)) (node (lf 3825606689) (lf 1022421581634715708) (lf 3825606689) (lf 3825606689)) (lf 1958119) (lf 837764097616855084)) (node (node (lf 125906229436579) (lf 1144031961552699468) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 7010483402019495477262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986798647) (lf 126450682937349))) (node (node (node (lf 1351813) (lf 9371783753541599313964) (lf 1351813) (lf 1351813)) (node (lf 7583703081) (lf 1022398488668962828) (lf 7583703081) (lf 7583703081)) (node (lf 2105553) (lf 8560118000500578123808) (lf 2105553) (lf 2105553)) (lf 3424565)) (node (node (lf 14026940559) (lf 8855464075059188760628) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665770) (lf 1022420480244023328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 909421) (lf 7969849227131725791292) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 10403094669) (lf 102262635069498) (lf 10403094669) (lf 10403094669)) (node (lf 97926681079912863791333380) (lf 1044959921273897028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8892402629997261095088) (lf 1080962875541815348)) (node (node (lf 3288670247) (lf 131949449314380) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 1153030365788028942) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007675) (lf 126452897726554))) (node (node (node (lf 1187975) (lf 1026915279752085548) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 140752723214348) (lf 12148170915) (lf 12148170915)) (node (lf 1876069) (lf 1153049058693939232) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 12013723795) (lf 102262903357494) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 1022420480646676518) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941675) (lf 1153049061244076102) (lf 1941675) (lf 1941675)) (lf 3391859)) (node (node (lf 846764701211852940) (lf 963872583160873018) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1035945575462789254) (lf 17181728990) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2007267) (lf 125353251864630)) (node (node (lf 12416589993) (lf 1144039658134208590) (lf 12416589993) (lf 12416589993)) (node (lf 1531287650483863572) (lf 7231952420594004721684) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 141304358887615) (lf 1144039658738401380))) (node (node (node (lf 1812045835) (lf 98961281433652) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 1044959917650018318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108608413863) (lf 1153025969352065062) (lf 128108608413863) (lf 128108608413863)) (lf 3490127)) (node (node (lf 83573018345606) (lf 139646433083446) (lf 83573018345606) (lf 83573018345606)) (node (lf 8523341879) (lf 140752723509296) (lf 8523341879) (lf 8523341879)) (lf 8389501005) (lf 3391869)) (node (node (lf 1319057) (lf 9372026955618059157562) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 999900281741705228) (lf 15638012103) (lf 15638012103)) (lf 8389566565) (lf 102263507877946)) (node (node (lf 33538393350181) (lf 1144031961552978006) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061571270) (lf 999900282412793878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529) (lf 139647037456504)))) (node (node (node (node (lf 1597579) (lf 1080958476085542956) (lf 1597579) (lf 1597579)) (node (lf 12819243151) (lf 1144039658134405220) (lf 12819243151) (lf 12819243151)) (node (lf 1827025) (lf 1153022670011826202) (lf 1827025) (lf 1827025)) (lf 3227941)) (node (node (lf 2214731791) (lf 98964100186164) (lf 2214731791) (lf 2214731791)) (node (lf 8120639529) (lf 1044959918186889238) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642313) (lf 999902483717783608) (lf 66528037642313) (lf 66528037642313)) (lf 3473755)) (node (node (lf 12416458905) (lf 1144040757645852726) (lf 12416458905) (lf 12416458905)) (node (lf 1441185969377509408) (lf 124809469460540) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 62129454063665) (lf 963864887183458348)) (node (node (lf 8412490009117514285188) (lf 8053801036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 999889286759481358) (lf 44535523106831) (lf 44535523106831)) (lf 16577781975) (lf 8926462030))) (node (node (node (lf 188423) (lf 1026915279751970860) (lf 188423) (lf 188423)) (node (lf 16174686377) (lf 1022407284762116108) (lf 16174686377) (lf 16174686377)) (node (lf 14564335777) (lf 1153025968949411872) (lf 14564335777) (lf 14564335777)) (lf 3424567)) (node (node (lf 14027071633) (lf 1035926878395613236) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 1022435873407041568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 892971) (lf 1153029269497610302) (lf 892971) (lf 892971)) (lf 3260777)) (node (node (lf 1269901) (lf 102260621819962) (lf 1269901) (lf 1269901)) (node (lf 125357547602052) (lf 124809469542470) (lf 125357547602052) (lf 125357547602052)) (lf 974965) (lf 1144013270459334708)) (node (node (lf 3825541157) (lf 139646433427532) (lf 3825541157) (lf 3825541157)) (node (lf 712787) (lf 1044957168870948878) (lf 712787) (lf 712787)) (lf 14020088513050675347516) (lf 8322236423))) (node (node (node (lf 1187973) (lf 8486529189186280128556) (lf 1187973) (lf 1187973)) (node (lf 29140480991253) (lf 1022405085873045518) (lf 29140480991253) (lf 29140480991253)) (node (lf 107598678076773038304280612) (lf 1153022670682914852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 6040420406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1022435873809694758) (lf 8389107757) (lf 8389107757)) (node (lf 1859787) (lf 140752388292696) (lf 1859787) (lf 1859787)) (lf 3539315)) (node (node (lf 2214780943) (lf 102262635184186) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 7674485122781442850828) (lf 5436416071) (lf 5436416071)) (lf 2023635) (lf 8053506055)) (node (node (lf 3959791659) (lf 8322482254) (lf 3959791659) (lf 3959791659)) (node (lf 12618104419557713788998) (lf 5903651740395191353366) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445881521099734106302) (lf 126452897906790))) (node (node (node (lf 10403029131) (lf 98964368441396) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424645268) (lf 1022407285298987028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8781695141208057757862) (lf 140752387883046) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375445)) (node (node (lf 1677910037) (lf 117655797940278) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 846777893270290488) (lf 8523341883) (lf 8523341883)) (lf 16175177901) (lf 3506557)) (node (node (lf 12013838499) (lf 117653516173388) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 1153035863212032012) (lf 14564335817) (lf 14564335817)) (lf 7852564533) (lf 9060433996)) (node (node (lf 90673421238059478307651620) (lf 1144039658134208602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061472918) (lf 1153025968278323222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217) (lf 139647037456508))))))
set_option maxRecDepth 524288 in
private def p21929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11da69fc50d1a7d0fa62dd83e8804b073c01241b1809206c21aac04b06a90d66025835886a7012c1a9435180960d421abc04b06ad17862dc85e08bbf16e42ef45e38b72178a2eec5b90bb917962dc85e4833f00dc0cf42cb8b760b2a0c1c4550305120e228848281f3011c07c40fd808e03f207dc04701f502660228098812b00cc04a40eb806a03aa07bc04701ed11a6227846889031144240447f88a211fa23ec45108f911ee228847a833b00dc0ce41a1806e06820d1c03703450cee01c833a867f00e419f433d80720cf21a0c03906810b0e2dd82c2858b16ec16242c98b760b2267bc5b119ed11ae227846a88db113c2364dc3808a370a6e0c5b11b8136fe2d88dbe9b7700dc6dd4db589fe36d2675c2d916e3049c2e28cea8bd707ec0fb8b70801b17ac0064dcf80aa039430585f69b9b0d54229832d0ad5372e2b580df010d37261e283c7004d021e27084df010e35026e3cc3d19420c5c6424dc58a1211d26e1c0b7010b021404c4dc18b6a16dc4b04dbf8b6a16cc5084dbd80960fe26ddc05b002e06822f9c5b10be517ee2d885fa8e0715dc27885bf8b6216fa317c6d30c5d19d601a8037150a2b341328afc8b8316c42e045fb8b7e17ec38146478da619d22f9c5f30c8d35562d88d550b7d36e612582689b6f077c1688d2e9b6b00cc01b823d03ce083a6d9c249052a0a326d8c4dd0a71341668285509b5f061c5664da19b4201526d6c0551b42023a6d5c5110bbd36a6287847c9b4f340c32a46af8da61aba6d2c50908e517e637085f900a90ed61da8d999b3201526cdc0551b3606226d1c57709e2112413d8279030a0b3422f85bf0de71ab437486fa8c271bc430946d78df21b5c2a8460b8de6182a6d0c6010bed0eee1dd807296b7092c126887e8c7f1ba431f46d98dd21b642a846358df218d25a1c2f305ee235a346c59507be1a3423946018de61802572cb5b15ca11c45a14d9f817e01ca049c0930421222e16e82d31115367602a818b1b3718742fb4d998bf21b8433d461f8dc2187a6cbc155041d33a667483188b7b33b42bc84bd0b79105e15d8651082d0a9e17382a69a9f16e428c8d4e9b2b16d4126812719f21044328c6510cba1a8a6c9c5b90b3614542ef4d918b6e0bf46ac4d8f83be078c0c44d779aee177a345c6e90d1519de35386769b1b03040394d8b8cba194235dc6d30d751c0e38186470b9b16cc2e6854b056d362668186f49b0f1bd434cc7050c8e1a641698d0e9a5f16dc1778d2e9a1f16dc17881271b0e0ae42668d0e9b0f0bc467546718e0a19c26b1c5b31ac536162c785090b95360e1a484729b0302d404c4d7f895a35f60eb82ac84ff09fc02a45d18b6617426bdc3c307c135e62dd83030bc535de2b082c28d8f14142e544cf8d8e133a6bac5110bb935ce2ce85dc8def16c42c885ce8bdb17b437b4d718752149269bc5b5071213dc69b45f38be61bd42df4d6f83da13926b6c5bb03da0c0c28c85e50ac20b2a6b5c38919d935a62dd81ed0606146416185610bc9359e38286988ba30be42e84d658b6617426b1c2f91ab221f26b0c50d0ba1357e28885e29abb0c746adc6f70df2195a6acc5930b9d0ffe2dd83030bc90fe61ff855f07f1355e2d985bd1aab34c46a9c5b30b1e14242e64d5189ee171e2bc85c69a9f0c0c2ef4ce5839e072423446c58be61b1426746a18d4233942e9465b847a08322f7c5ef0d41150e27b85b30a8616f437a85f30d321c0c32d4543871614342d9853f0a86172c680840e9a9b1be434d4d4b8b963406680869a9a931c1c2f6869b1a8f0e2c6764d45846a148a6a1c48708e91ae635c87089a83114c22a80269a7f16442e5466d8da619b269ecd25073134ee2918d398dee1be43664d378e0e17b434d87030be61bd42de8543081d34d62d985cc9a6708d4292422d83da08b2698c5fb0e051ae637486b88d1b1aec369868c9a5f093415b4d2d877e0f7a695c4eb1a5316c42de45cb8b66172a693c5ed0d3633b2692c6990e0a19a2623c6990bf71c1437a4477819e03aa13fc6c90bf505f601b81c902fa068213ac2750ab609fa1f4c25505850f961f283e90ad5009623b83770049310e0e581c904193106620835f06ba310a620cc4706ca3102691c5bb03d6139268ec1e71a39009602480249a4301240e680729a3f14641824025836200941aa4d1d8a2e08aa68dc04b06ee01ca62bcc570a3e313a103c2070489346661885d91865345e22885b90b3615aa68ac12f026609f2689c52d055601bc259461d8de61872688c1c9009205f40d845c58b62191c32785f30bde1bd435084110826150c25e85c49a1f153c20a4d0d83d6084c09f82c88ba716cc2c983010ba5342e1c080729a13341c2e286f50be6191c36a82b709921542683c4b9097e154415b8d058db21ba43254d038e0a191a680c5ed0e0d33fe14a831a99fb095413e4cfb8d320f0419a85f30cfe0f4a233c44f08cd196e2d9850d0716172c2a4840e8be317c432d4cf9824e0afa67bc57b09f20b842df4cf3857215146794cf58e0e192637c864899e70aec25f85be99e30df425942c78b661a6434d85f30bda1bd438385bd096e172a153c1eb058d0a96153806d054933be2ba829d0b5533b62da83c1081d33ae2da8127057533a632a8ce78e0a1c0a2e1c4f905be170a672c5ef0e1912b6033806d048912ae25580710959) (ReplayFast.packedGroup 6 0x164c1634ebb83da0b2a75cc2951d6f09241474e8783da3a1a746c2f5024e3a32161c1eb05ce0b0a75ac70d0dfe35942e784b70a7e34a2370c12705e21b82733c2d305e2399a370c2d30dc13a361698e8c9d67161c7474eab8d4617bc6c5870d1d5515fe0c3857f08bd3ac618086b49d5f092436c4ead9a8e2772755c2ff1aca173c262854b057d3aa62bc85c09d4f162436c4ea5897e16fa751c1e704210af609382bc9d4318640938e9f9a8e25121ffc51907fd05b60b684128df31be474ec9bb1d3715e47284e99866a11824c1c19b04f9210617282551c891be647284190782260c20785ef0dfe210437c8e958af234a2420c6ff0b62092416e857b0b7e12e427b8e950da91be627b889d05ca095427384f709e213e442089a703361be274bc2e507d10b1617282c49d2b16644c84cff85ba33fa749c1ed1a9e1b742b0814105953a4614d85aa8c330f04208416d8c3205b22a8c6410aa13a3e6948d310b9d3a361268e669d17160c2334e89898e103a743c2cb02820b0a742c07d004d3a0e2c9858d14593a0628685d29cff03cc73ec40507c139ee20283d29cf313dc6f84e7781e60d241f14e75822603da350c1270dce104426286a09ce7066c2344e718896165c36c4e6f82760b22162c2550589260e1c58389130539b635685aa9cd717fc37a4e1f9c3e0f826bdc0f31af539a612682b89ccf171415c4e65823203ea30cc6190d45398e31c85508dbb14640f686dc9cc3133420a4e5f823e0aaa72ec25504f1396e2ce85e49cb30be46b046b785ce1ada729c29f1ca5395e08a80f69cab14642f24e17877e385a729c60b0bed241e0cd850108d9239649089070af22394728c4f71c9f37646b54e4d85a2077c15d4e4b877e0f4a724c2c10609391e12a856a9c8b07b41644d999b320eca721c089073139063838e3f8bda34a271ec4f10aee34a271dc1eb07d138e67188d6a9c6f161c163c3c1058d38d62cd85150bb938ce27c82df0b7d38c62f7870d1c5d1a0e2c086d8858f15e42de82c7081e1c1c3414e2f85f2173a341c4c30b9519fe19a84f30afa0efc1e986830cfe1abc343845d07be38b6242834308f538ae2f784109c5334c42df4e278a2e11ea342c6850dfd38960d283430905388612582d71c41388e19383509c4316fc6c482b89c3f1a3c36a4e138ade162c701840519da0d0c34e8e1308f538762b883c3080a365270dc15917fd312e6278c4b073e2e7270cc5791bc5385e20283de9c2b1b7c2d386a78d4e1b8a709c6ad090a169a708c29304ed383e2f786d49b2b0cd46ca4e0d8bda1b92705c0d51c13045c07b4e0783b612ba702c26f05491af62b884890b511ade0f582c88cef0b9416443a587160f0c35b86bd1a9a19dc3478415074a05941f146298bfa18a40d44e03878610146768e0187be37fe345869c9bfb06ec2fc4dfb83da0b0a6fccdf1082537de2448d0d89e634326cacd951ad537d63838df39a9a35aa6a4cd491b0937c662385be9bdf13e42df4ded838e06e436845bd9a9a17b42de4deb81ea184c2fa4de9810602626f3c5191ae5379628c85e29bc713dc6944de1988e17026efc56f1bb537762028cde9bb713dc6ea8dd9988e34a2666c3351999375e0ec80729bab0f0c6e2c389081d36b65ce8161171936960ec84ae9b470e2c2074d9587a61a0434e4d8f804603da6c1c0d501ed35de1c484129ab313dc6ab4d1387f20fdc1e380f69a1b0cd422e4d0783b212ca339c6730d160f7a63ecc7d08e2334a006c00d0be933e620285a699e700ac6d64ceb8b62368a20bc5b7082d1c160e982a88df316ec68646f18b623422374c1df19d51a36225868c8dcf0bec6ca45bd8b6216f225dc4bb1a0d1b862d88cf28dbf16546c146dd8b7235da36dc1d71a251b4e2db8cf88da3112c6e246c98896369235fc02f1b1d170e2d885c28d6b16cc6ac42078172081a15dc5b705751176224845c81cb00b40724473889611ca0c7c02f031d062e017818a831b00bc0c64189805e062219bc031066d022e015808a811b00ac046408f8056023a07ac03f01e906ae02081aa835301040d44191805e06420d6c04103590d2e021834a869b010c1a645cf8b66173a23ac44b08e91aae37c86aa8bff1c142ff46a78e0a1ad2343c7050d0d18ee382863a8cc31b2433046218d921882302c6c90c0919f636486be8cbb1b2433e460d8dc21832320c65d0c8118e632e86388c33197430c468f8d4e1a3a342c6a70d0919be353866e899f1b4c26746c38da61b42356c6e90dcd18de37486368d031ba434046638dd21ab2329c6530cc51b0632986c28d2f194c34b46678ca6199a352c6a50d8118ce35286328c531a9431446238d4a188a006c6f10019189637886248aa31b7c2a846d58dba1542315c6db0aa117fe36a855083cb18ac0f240558bfe01522fec5fd00a917de2fb80548beb17d402a4dd3866a13cc2be83990112084c0c284609a87140c2258d429ba30bfc09382b90a9e16cc15d84cd0a96131469a869b8e0e1be434d84149ac316cc6b042b78b6e0ada15fc5b7057d0ae62db82b8857b16dc15e44138b6a104a207c5b5081d10462da8410882b16d420a445f8892117a230c44908c1021602280849b5716e46d54d81808a36026d4c4511b510a9e2dd82a69abf16e46af4d758b7235d26bcc5191af135ce2dc8d7299cb113c6724477806a)) (q (ReplayFast.packedGroup 6 0x3927c1c1b502f20632711c3711c45342e0608d0a9f033dfc1878b16953f0f7454f4ae995d22bb418b8afc95d30c4c18a8ae89eff0c4c1858b029efb020c6a04f7989c23de27bdc045045d29fe53f8acb15fa099c5414a71813e29c27bcc213118208427bbca7d02162afa7bac3930152023a7b9c1d31dad26c610f8a6c916f114445b8335136e26be24389b0916f12542448335135d22d62278451116a22e424688b69ee3037c6a04f6f9ec22cdc1b28b489edb099c7664f6b8a5a12aa768ced109612a26087810715113da61e88b0a9ecf00dc01982129ecb0294776c0770115230622784551dd922fe46088be94ff3d94542826114fd3d96131826515993b661528ed905553d8e018802f159d3d861b683691661366e0bc8d9a949f02940568a4e9ebf17e42fb8603000b182c0024f5d805a00c45434f5b84e62cfa7acc51f092d3d5e2978e069183121c4604f5586be17da7a9c44f08a2076c258806f05592cfe2278455167d3d4622d8aba9e9f15742b3845108a60d4c1fe4b5596b22d542d28b129e9b113c22a81d503413c2e59c83d116a939ce121853895a3113c229833c8d4b1a942fe4739806a1ce2546cad1151a09945874b4f8c4a17d259fc1d303412a765628b13062e2bda53dcb3f169e0f7454e47d1847a14d239cc0d100fe350223cc5050b0e34d2232c5831ce5009601f802517190fd6280846687df169422d87d082330c9c19e402580862edc01283f1178100960218bb702322ef4012806f06e203e45d980cf07a22e02012c119177a010c5db8041174600945e180fd07de008c0678b8107ea160c19e83d117650fd61f7804117463c2c5d585a50e720f441328bb31742119419e411980862edc08c837508190fbe7a68b9d022a01045d18043176e29ec53c83ef08f2036407b43ef80822e8c0218bb714f629e472b80230042035c0d883ef00e20d521f7c3ef07ea15aa7a6c04117463d347a78ed717553d3e18b830f174e086c5d84f4d839607345d3831717553d2e30580e49e3b07340d84477822611da2b8c5711e393d261e184149cdb0bdc35a829b1cda1c227a3c5931a693c4e78986e29c2313c42448e109e8b1b8c2d54e799cf2375229ece290b9514ee29e84d10a751b7e22586de9e8734a46238da2891f07042474e158a0e112c2468e149e83045c07d4f3f8dfa1b0c2904f3d99ce361279dcf1b08bd1a9e2d386a708e53ce631a86e49cc70f047314f378c6e1ab436c826b079a16aa367c5a90d5a1b3a6dcc29d1b713cd62cf847a9a8b13bc6a242b589920ad436b4f33894e143c2994d738a2235ca798c4cf0c553cbe7678d349cc73ba41248e629e5b1abc34f46b1873219be33786b09e5709242ff4f298a0a0bcc3264f278c8e0e82792c29b05de36dc6d3cda706313c8e11a83189e43077c15b4e118e161c2435786ad08be16a40c28e109e3f158413b4f159e2a1c2a366c19b0a020832355c6ab0d991bb637687089e3b125422e4f1b8d561b9278ccce71a693c5e12c80e704f13c5636185229e27339c2e54f118af60b5c2df4e738a0239ca06cc0d901ae15aa787c47103553c3628084689e17045c0e682a89e1300ac05485f49e0f13f42584f05886610c429c46538b0611b2319c5150bc9125e2fe86330475123e020802f02f2123c0d586250c3617d424b818a8c0f194c3034ce180e23b4263ecc7d19c13c0e00481a89e03146410f85e29b3b180c046448f805e123c2438d9c9a7713ac69d4eff86c617e277eccff1ab63bee275857b05ba16fa77cc4d509c60832770c10b018a0f7407a40b181623b8206dc0db0ad505fe0bf81a0800b0394002808a9def118c19e4ef58c4a186a779c07d016202622e6cce71a061732326c5b70a8e133c326870b0b99151e2a3854d1de334d4777ccf5056d3bb60e881a09a7734ec6944eeb83a6067a774c249052a09a21dac36b015a0ed2773c46306813b9644982d110193b8e16d82cf10693b8603e809493e3254416989f08ddb1ab42d4468f8d1e1bb2415c2df10553b7e25b8d349dbb17fc3714edb849a1bc276cc11b04f92cf659e8adf08e22d4276bc11705553b5676a886d05a620ca76ac2df05a225e2769c58f1aa61ae43644ed180de0aaa767c6ad0e113b360bc81889d9708140cf4e7f92ae0b4442a480385be0b4c16e880282db05b4504816d1cfe282c763c2f9133a15e427b8d290dea339c7634ec981ca182c30a4ec79ac2272a5cbc165172d3b1631b826a9cff05b420c89e711ca16644ce8a0909ee0efc2bc8d290df61a2c73f8a068dc30bd43704ec3849239c2749c3031d253b060f68e969d7f0c0c0f68d4f0ac20b2a756c56f0b813a861df8e7e9c6315e46f74a2189e63a624bbc24b059e0ae24b9c389073125be2c385ce8df3048c16446e181e6166475c46dd86061b720b6c6e10df23a844ba869d0d46049c31f8d8b02da3aac517416d883227cc4ee838b11ca0bc4093824d01e6166415c816d06260a3a37cc6e10df228bc47286e11d5a164c71846f98dc2108420c89f313ba0f0c1c5840f0d3a1a2c47280f30b320f8c1a48a210b36353a370c6f91d421a8c2f78d8b0dfe25bc4b986e112ed399e0938e6692e70be475a496f8df23a8434e868b0c7e106447282f51d1a254c4a283c301e616641f18343069225bc2cd851509060694148829b12e51be647286f91d7b) (q (ReplayFast.packedGroup 6 0x9546b685e709ce08f4295851303da28c43ff87fb0b760b94094812b1a82284449484e50536060c0918871138213ec09d9026830728c42b989290b1a0e141e084150d3a1ab42d5840513f2100c0f68e970436095470488710ffe1fec4e084fb08420fe41958027030606140cb901689cf35b42f38a111ada179c69e88c91fea0a946b685e71462144c14e857315fe21c427389290d662ddc2108c8096ef0a74210843702aa14dc5bb848503f239b479c8ee88d670f042da857315f618e6757869d1ad62702273c4e709fa270450f8187066a118435986391dd224a257fc29d0ae60b9c7e98aff15f606144948a110b1a398a7faca311192144c0f682cd05b63fd44388929142213fc2c6821113823bcc6b5822b0d3a069431f8db29a7b35b42f381ed1462095417282c91fea048c4948a11053640644388d3d205e0f0427384fd205a270450f8389066a105434f86a30cda17c41cc81f9063134f66b685e705ca07b412a82c90246284480c8871205e0f0427384fd205a270450f81fd07120cd469e8414a05f35b428981ed0bce0b9412a82c9142224a40918a310ae610dc29b84851f961b946a6901f13c540b627e90171381406617282550592048c7e986cd20313abe2c68eaea057167c6d45029870e0e6205cc0b90129084e09b8212a04f09d413c81850b06405a80cca1f138213cc80c502589f6133a6b6cd6d0bd10ca6194838ea0470c5464f4bfb86262eb65fd815f175930d661a8ba917ed38ee1718e3a9adb35b421081411ad14086506829b1215407e1e0838b082935c62838d709adb10846b6501d80d2019c1554cf199e2231414a892499e30a6c678501b99022e94704815f17e53aee1818ebaa03306140cd9017943e403e2be8335201e35da80ac69f20271abc3368dd2a023163476e8fdca01f3cb4230500d865213927ffc2951dd23ffc18c500b83ae0aaa803c57d09d212541e083350712401c22e500985363f7418c85f10ddd401e7968414a00b065c013500386520cea800c58b080a16aa7ffc6350cad3fde7fb88c7052a249a1a7c04b069e009a62dc2db18b53ff62438a289ff707641224ff9891a28527fbc29d053622027bdc0491ef53fd617a8928840313bc1004ff39fde1b927f8c01f07913fbe2da83c10dad341e7e585a919e30a7443f4ce583d61404319851907fe154c68382291a2233942348cf108d9341e280820308d211b41be8d069fdb0aac13d4e158ae6385237bc2f90ded3ede17b8fb68d8b351436286ca9fd713fc29c4f1f8aa63c7a22fc6af0d86117c0fb852287d307b41f44fe9849a049c1e18d051cd13f9e20c8de69fcb144c11e84ff0a6a083424281851fbd3f8e2c98ce71a0634d42628d2e9fc3131469a4fdf89e215dc22f4fdd892a3f2a7edc31b02b20a2a7e5c58d1f953f6601b8063006a018415582749faf3b6413b4fd58326060a7e8c2550d6d3ef67de85be9e2b3c542c383111fa13f4e27f81eb04193f4624a8fcf8dda11e278ac50509d211e424a8f148447141416d823504453ef66c48d2e9a87079c28184871a86117c29181a5030a08c47de82289f9b0b4c2df86f51a060bcc2c98d2f098a38a27e1c1e709fe13927ddc1271aca173c26284c30a92105a790cd311d611b3e36785229c5338a469a43bb87720eea16ac24b05aa3c82736c2970b1a16a2720c4eb1c81392e2c38e6c876b043c1da4e038b16380a6e6c04b1b9934e62bc8e4a8b9b13ac69c453d85a21732265c5870a790ad626582b48a8f13042a34ea18b323a826cac57d1b293ede2828f469f0b0de47dd4d9f808e367a7c0c1091f093db60da8f6c9ef30a4c7c04f0f83763c3a35ec5890d793a2e0ea8e8a822707547e140f9822603e2766c1b51d9915c627485709e67134c7bc46df8a161b7a765c4fd1e6537b60e88eca8da3163c6f646c98b1e1b421b8c58f0d91081e0eb8206804b00f4012411986e20462319c59b0c65241e2c189069753057c5d44e419c823d1a12cc2591f6d3f2e14d85a89b7315d46dc4ea3847a3a8a7e4c32708f500361a2800c9de3340469a44b7896e12fc7784fc78a2e11fa25ac3810a5e076425a4f9f8dae18f41464e8b86fa3e7a303c19d1d16067a029c053009e023c30383369f8b02dc6f44ee786fa3b9a7e1c46303413f0627f85369f7f006419d4fbd89a213741064fbb807202ec039801906793ee605d80949a1707646854fb784ae009a7dac4f707120e526cfc1151b3d3ece2ce8daa9c8f16ec7234f2585a23c927d8c6b71a463ebe09581291a813eb61c383949a7308d47198d390a493eae1b983529f53112c28186c4977719247344bb597760f745da4fa7832a060a70ac595080a385266cc4eb1e2114f62b7853c99a32eec66c839f19a1316e0c38c5a8d1b0d24244868c8d2b09fc34a840a81b7037406d4fa580ea02740464fa382f206a27d0c37500e5085600d80988417082c26b82149f3f118c2584f9d82420aaa7cdc1211f193e661be833c9f2f06741fa81a09f2b04841c1840c9e973d2c3324327864e0dc419d4f9380ee02327c8c1db00e503e606780f89f1f075468d4f8d83b60ab277fc0431dfd3e2e008801500e53e26007801300e5001630080049f0f076c2584ef786fa3bda739c4ff1ce533a62b785be8b9b0bcc0ef85cc8447164c17b829519d234d210cc219044613927c2c0c704ca) (ReplayFast.packedGroup 6 0x24a42c6824d05de12ec28981e71f8208343668485030a287c79d8fca9a330b4443882cd046215cc494858d049a144c0f38fc10d9a121450f8fcb08923fca687c2cf053a0bbc1588318882f0bc420b4cf98896142c2674bbb945218d437246d59252163415282cf04960a742db887105d636dc57d86d48c771b94371863b051e05645dd4c899ace340c6874c8182b20c6a573c57315cd0aee20a84cd05752fde2b9900096b70efc73d46358ae618d250bc507142d2bfe19a857095cf162c67c4a1787521482355c507092a13a419a83a90ae21aac29049838a56192c20a84c70db122a635686ee90d712b480547e78a5635da377c4851f951bae2ca86d88dab06f43254635889616247f745d5890a119222fc257142d0ad628a859b08f909ae20283d481c7077426740db81da036c07185e704d625e451588c510da0bc4167823505aa340c32a8cf1063109ae07182eb056a117c2db82f104960b3c2ea82d512ee09ac41145d5853a179c3258d030caa0c6414e82a515f606f42c68823046a248215ac0e30bce230c4068893046a3c9443f40e381c625e415a812714190ad646282f112ee193c2f786d51419038e22f82b501c608c417885d505e215cc5ad887f0b1a22c41e0852b203e22a2295c5b70d3a1a8c36c8d8b09920afa071c0e3056b049c458890b04d70b3c125829d05e215cc2c682b106360564147863d0c82192431a86ef1a5e09ac2d583cd05690ac62c682cf04960a742db86590cae06f432484c91a5d06f62b98f3681c70bc42b985e705620a7412582cf12ee192c3278d030c6e18fc35685ef0caa36e41358319063602ac0de80e3005e0a742b981ef0a561f9c47284970b1a3f2c1b785aa8a57038c2b981ef0d0e14ac48546878b1a3f2c2478db28563230c1528cf116b621fc458858d0b6e15cc1e088a1056235dc5738e0e8bab0a741678da712ed117e28c8893054a235c17a85731b8225841e0845f0d3a14766b5893888bf1634124829d0c7e1ab47578e711b663f2c5808971034a12142ea847c81b703b406d851d08be2bfc4bc445f8462179c22f897510d63c94472445f8bce260c256900b046220d446b82f50536117c2c186eb0dca1b8c3778d4d0d0e17c418c831f059a3c5c07b89611292407c750815912ae10645fb46eb8b1a0a6c2b985191f9616ac242848d080a25c44ab859b08fa106410d85e488bf235c17a84ef0ae625ac24a845e8a3b179c07686eb0a3a320451543a586920e9436f4c818b7214640f386b3143616dc492824d141a049c3f687f1137a0cd4274857d08920f041c484150d3e1a74357866d0d021b6422e839507a60f5c2cc849906da0ebc08586948a3b03b437581e70a32179c2dc851c96ef3b6478f4a1783d23f52375c5e70b7214640f386ea8a97079c35940db81b603b42a5451d8b6e1acc28e46eb8dd61ace2278501120e4034643454b8a961acc50b8aff90da24946db864f0bde283409386d4942f179c4c1c2f11306208c47482d103be105c48549839306285c792885b024e2dda50bc235108a216c158c12705611ace2a5851912f2235c14d82f50bce25d441a82350dd6113c2c18a1708421acc2dc85e50876320457f80d91c112bfe5f981591a31285e41a8235084230622a5c5e703ce0ba43668dc10dd61474506812715fd147628e89211216049c2a5451d8ae609342c6851d141226e450b83c1024e35dc2248e0e8a3b152c09389a10a3a27f206dc0ed01b51bae4bc897511ae24e428e896a8dab407c4ef452ba03e23d206dc0db05e21b54295886d137a3224506452b8bce1b5406d89830dd614aa4c1c2f110d626e46448a088a57036c17886d502462ddc810852b13052dde1788b77104623a4644c2d103be105a5bbc3c10ae60bc42db824d1e4a16344228d770d3a1a8c36c8d8b1c851bae0918235108a216c41182b19aee1a8c6c584ed05e216341588e688d671754644445f9fba4024375845f0a0e252206dc6d51272179c4ba897902462584803896b0b06036c46b44e79fe204b206dc123127235dc35185f10d3a1ab44bc85e712ea401c4b5844f106a08d42b985190b720bd414d8fcb09ce0c7c242848d0d6625c42ec85d508fa036c113901a8dab048c2f382e903ce1b345bb85b715fe15cc2a589b9142e28244728d7708920f04126858d1c1d152e2a589a113fa1474485454b8ae60bc42db83c10a96401c6bb89150d4617bc126858d1b161b54721c4c90da52bfe51589bd1436283457f83891aee0cd4721900e8a3b15cc19a8fdd1e3615c2158cd770d3a0f042b982f10b6e0c4428e84c905621b622a5c9ab11d211242db824d202114762b985b7071235dc34f869d0d461ab46c586d30a9a152c267851d0b512dde4bc8975127225ac8038960882f0f040938389082d0e461c8852488d3194c5bb84689c87061434f820b0cda390a6b6c6ad1f9534f62c58e7c990f241c2328b7786fa0cea57fc4ed09d226aa4c1c31909ce195c4b0885b0c923932273c31909ce195a011c02302591ace64484270832321c2028e7e8a572584168885a89cf35343248d771272393442241838b06260a076cd6d0bce28c42b984e7046208f4295852d10e2060c464829d05b624a417a858d04923ffc18c8185030e196450f863f0d5a11a414785ab0aa6156407680f3080627e421083fa830707b412a86770246)))) (q (q (ReplayFast.packedGroup 6 0x240c0ef823504720b5415b81ff052621ec12381850b0609dc0a9827a824b15e416984eb0b7e223438085f10dea340c37e862f0d5e1d3c3a9881903be08d4726823904020b5415b831d03fe049414f82a1014a094c04686030c3e17e40c683330ae117662eb85d901b603b4405857905a613ac2df82ed111a1bf435785b903ce223c4818aff11bd223e38085f10df618dc28086b3054a21ec14e8db906360c640c282311b2e408a446c7010be21bd468186fb0c7e0a6c2c6824d103b0ac4575831a9017036c343c5790c470b4c27585fd8b7e10ae64486f4854f163476d40ed81b603b415382c38af2281c16186f51ace351c4ed42c39a5213dc4db42a781da036c153842b106225742bc82c31c6510ae215895c8a4b03c437d85c0885710ac469449f9bc2351a215c42b12ce15e424f888f0a4a119445486fa8a4b34a427b8934893f15e416e82c30b8110ae71e82c38dea359c74f42a781da036c15382c287ff0a6c5fb42c386060b0c7608ea90dea359c37d86ad07fe10ac24f829b11c912860918410893f0ffc3568bf71ad62642215c8ad13ce0a745fb43ff8b3a10641ff42c3859a0fa416e82df10150a9e07680db060623941538e3b05360a9416140f18b1a03c2161ce3b05ce227417a82dd19310a9e2bc84f71a521bec37a8d671c7616c416182a7048e048c47282a51aee0a6c2c688ad05ea0b7458081bc81e309240de40ed81b603b407884eb071b15e44af83c11a521bd46b38da3128d0b0611a84cd09860e341008d450a4a02341b68da081e303c427583031d2a1bd46b3842b05822422215c4eb1d2a1bd46b3829508560f046a384111b4e229a215cec1115d03c62bc80f10856216411c82f5121110ae48483031c7622bc15282dd05ce0bd464c42c19a8e23ca078c57909d634a437a8d671ad6351c4c240ed81b603b407882c105362342160c4eb05823a5437e86c3053613ac204c8df103223bc11a8d70858313ac74a86fd0d861aec14e82c10606108471d863311550b060f584eb0a0612342c484750a4606941188519060608a2138cea10d1e2fda11cce331ab63462078c0ed01b603c446884eb047210641388bf711f108e6275857904723a5437d87010d5a17c45fb818b05820bb43198e4f11f90b0668c881c847313ac2bc8e950df61ab40c58239112e238a11cc4eb1d2a1bf43578aff0af21bec356818b112e243c6728d6881e303b407882390bb2109c2158419127e253449783a9080a0bd4661423981b613ac2bc82391d2a1bec38086ad0be22fdc0c582c105da18cc4a8839b8a32396a160cd19105908e62c680db09d615e41608bf703163f747e584851a521bec31f8239125a24cc498859d0a2a18cc23e846505da06946d988828473036c2bc818b17ee14646e080db0af213ac69486fb0c7e16347e584851fba062c2d585190e0217c431b86fd0cda1024250849f03de259418c831b0472147c1cd8e63007e17f43118cbb0d0e22340c88b9f0b3618cc113847c973f057c5d48e05173d1a1e124868704d1259606d857909d634a437d863f090a146438085f105ba22342cd863308fa089c0d2821b0522259418f815f1749259628f831512c90b0627582718af238fc37240f1884203b42c680db09d615e46878d290df61c0435685f103163f747e585ab093e128420480f105ea346441e40f189d634a438085f10df618fc37e866d05ea13ac68c8d69059a0c6c18c82390a3e0e6c731803f02b209fc2fe860f0c4603c416082a504de0974138819101ca2f4a160cca305823072731c28f0522093c0208b4f0355393e2ce83fe99cb0c0c6724d07875e029429284c3072d32ee21b8cba92cb10ec21b8c4c873700c4015839a903b207444bc59b07fd22364b2846511191136016803107ad062e24685890b5103b606d80ed01b6062c2bc84eb1a521bd46b383c11b46236a0c5ce4f01b503b622680ed1a0e15e42758d290df61ab47e584a105360a947ee87010be20f04727889703162012727c57909d6393a721c6f51c1f359c6b540ed8af213ac69486f51ace341c6d380ec9b830bb431985e50b3a25426d3c12304aa3aea68cc2df1e45341e2bc84eb1a522ace37a8d670c31225e16f823505ea0c62226c57909d634a437a8d671a0e225c68c80ec83170a6c31b85790b620b747578afb1dd211340aa818b0876291430f8ab30c063d9268cc12306060a9a44bc57909d634a437a8d670df60f046bb8415098e0e2c44b4d0f85ce35a244bc5b111b63abc44b4d078af213ac69486f51ace18640918fd101db35ac6a3892a81b7036c0768a309903049c80f46eb88961baa15ecd030579194617881271aee19444bb46d587523eb231dc5990db112ee1eb897301c202240ab44738b1211ca158c2ef1cd103b607680db12fa12ec46482b11a1e24a2158c0db09762324076897d0bd210dc11882cf04960a742b989290daa163417782b109fe0c6c2898537090a18ec6834aeb82b20a3a25dc0db138217a421b80ed12fa284425d8c81078217a42db857312520a6c2c6824d05de3c9418c88710cb20ba436c823d15d532062f48573059a0b4443884ff0a26079c11e8fc104221b342428089143e0cd4279845d0cdf19bc4b944bb9382346425d887112520a6c2c6824d05de36dc325864f1a0618fc2f78655051e32046bb44bb878215cc17484ff0462) (q (ReplayFast.packedGroup 6 0x1bd436c8d671d11362606c80fc9b0f19242f68ea5056d35be3af8f449ad314147204d5b9cc20afa6a5c1df05b2328c6c482b69a870e1c8124d3d8ae637da682c2fb049a16dc1e081270a56105426684c71a0a1b4a672c5b10dae1b6438386fb19c914ae17d824d024e14aa699c5870d8d346622884ab16b1343e36c869d081d0b5624a84490b0e16cc2b9870b0e121abc35682d50db1342627e846699cb3b7c6944cc3996e1a7265dc6fb196f162c20283bf0d161ab41ef8e2d15cd328e16c8e3099130d247014c518e121ad260ec1e71fc909d62798274975316742b5462d8a7a18b25d2c40518a12e7e0ef8fbc88db1904348446988da11a21ecc2f10de109d614983350ae6198c3408e991a1a06142d2827501c20f625bccdf50b9d2c2680a8d7696031bfc6f14aa58a1e2a9237cc3c10b6a1bec37a86d91ace091c37c8d7681c719b4357844909e6038c6e94aeb9a9635aa552c4a71f92119a4dbc3c11313049c7558410930717bc6b549679a9a3a224b2c4b71f99225e1df8896903b15cc40e495189de34ca44bc8970a9b16dc324854c923714142758e2891fb3c6437a44c985e6161c2d984c88a8f354c31a870689930a7412582cf11fa06f4264854691fb0bcc384896e91a7049c456ceab190122ae2898d6e9153144c7e143c587f60fe41e28352913b16e428c8d6e912f1b945fb488f837a1bea43ecdd91a8d15362a686d68f8b2c243e2481d87820a9a405c3bf0b991f9e202863a8f87095417287c2856316dc2c682ef049a260c15847c58c761d7c37147c3860637ea3afc58d1e551d4e2db824d0b1a3b7431d474f8a2a11ea375c37b0681105e0ef82d1082d1afe1e087e68d53049c6bb446d807200dc2364469a00a11a2343caff0cef383c354463b8b1a3a42150c3c11b2909ae15085c083ff0efc13540f1877e34f2076c44b0a160e2c26740db81b603c416980ed0bce15e42e081ff141e243417782a083ff036c2bc81ff01e1175e2258ea68b431a042bc85b10892343419a86d90b420f4a153c2d305de0a9a25dc1171af908ee80f898881e303b42f380f104760bd4475423b81b603b42f3823b0c5e03c431d84ba847703c417680ed0bce08ec25d863b1d8224ea11dc0db01da179c2bc82cd05be175c41b8963127613fc1c484f71a5208f40f386fd0d9a1abc3368dd312d903c607685e704763fdc06d85790b6218bc2e086fb0dea1c0431f8d670be20c6c33b89bf134623ac451858d01e20924263828f02b2104a33bc0db01da179c7fb85790b821bd46b382a50cee35ac486467781b615e42e087010be20c6c37d863f01da179c2d8863b141e22cc2c680f104920a3c57d815902822a9231dc0db0c6315e472185c08c5f15e416e88b31ca2228a11dc0db01da179c2bc823b12c6394449d423b81b603b42f385790bae170437a8d670476188e4d184079a8e262211dc0db09ee15e407685e70bae170438085f10dea359c37d86ad0dfa1abc17282550a3639140918d77141e1f0c3e2890d053616347e5831b06322fdc2d58485021e05cc11881c513da101c2fc8631047621742898437027e14dc27e89ff1d320cd435e81f916f228141938f34847707bc11d45d785ca09547ec85bb01b603b42f382df0bae268c3c888470a2607b427f8fd11f621acc0918385135a104c2eccc471c79175e06d82e504aa03b42f3857909ee34a437e86f50d5e19b46b38e4505be0b947ec85bb024604a40958d770f8e21746a0851303da13fc7e186b3070a374c4ff45cd85a616c4177824d0b323422204c24d0af210220ffc2d303fd15c62bc85b1077e1baa2a6c4c90a9a0ada204c3bf081112ee17a890c8933095433b446186da17e2226c3351f590ebe14a8238824b0cd425d40ed8bd2036c076812505e20ebc16985790b821bd434c8a06884f0e1c26743af85a615e42e082a111c90e6e16982c18af207fe6c385c0824b036c076812505e215e416984eb0b7e1bd46818d670df607fc20c82c10d322422160c2d30af216c41268d2f0992133467689e9077e18ea0ffc3af03fe24241698579084e0efc1cd89e883ff18cc2bc82d309d616fc37e86c30dea1c042f886fb0d021aec31786af0b7216c41e0844d084e1d7c48d85190a0617942c286f1049621f4230882103be08d411c820103fe17347d4831d037e043405483890581118648d854b05d2350c4894427849a1bc42c28e54875f1a1c48486870bae15e416984eb0b7e1bd468185b91b6e21644cf857905a613ac2df86f51a0634bc0ee82b11b6e093437e87010be21bec31f86370cda1abc1d7825d1dfa0a5477482a502e605c418c90231fb60614118848f02aa083c686850113f50ebe26681dd115e1acc4fd8d0d066a12641cc839508c21afc1d7861f0c063bb2204c5990de10b562d383cb0ae10a86169888c853f01240258482824b03b406d812505a615e427585bf0df618fc37a8d030e0217c412986fd0d861a1c20442538536163412682ef1039049607682f1024a036c2bc80ed05a613ac2df86fb0d5a0a7c4468253084e106447c840517ee32dc14e82e910f5094e28c86330af20b4c27585bf111a1bec35685e50b3a241412988f8853f036c2bc862301d9094e2468ae6824b036c07685d905da1a1c092857905a613ac2df86fd0d5e2bfc1768687111a0b4c27585bf0dea340c37e862f1032) (ReplayFast.packedGroup 6 0x256422584f1139a267c28383a9070e0cd47d6866b0cd2198c3388753090a121c5008dd90d7d26b650389598bc2112c2ec855b1ad6186409181271d7624da2f0c44b146225644bd8a0f145a13a42f08971824621024b4c127129d256e3a986f30b7d2566518844b05a61c0c37a8699141d25061e084f11e8504961e081248897112c2c1891312821f0c2c1844b12e228744ac86f51c3226a24acc59305ee160c2258ce71a6a14344ea49418b06112c4b8896905a6364437a869913f5112e225858712e2160c4a08e19058e26624a0c44b0dea339c25ec5871c5d112e2258941097a036c71a44bd928210642a9844b0a2a25c42c184bd13ca32dc37d8d94897b250420c844b0a2a25c42c1856d078212f44e28f4309ee263225ec56d0aa6384c65b84bd0df634a24a0c58312e226b44a08e18929f35dc6238e188a5314a427249418dea359c4ff8d4713ad1be618885228bc32acc74a45df9c1a3862225c44b13a6160c2ef8ec112b5177e4e985530a32036c2ef444b93a625c42c1856d0896256c06d85e10df209ac4998941129e32244ac46f9921e240c4788c8911f5112e1818917142a112c2c681ed05ca27fc37c89ac9b2b38644cc4d9192e215b42e049d385f2160c6c889d312e21c1c2f68e190b0626624e9c5871aa634d428689d29b23161c16389709b0f0bcc1698d351a6334c47544d738246407a4b8c583122a160c50d8971143e036c2a9826b1a9e25aa4d5c91504d625aa4b8c5831436161c4d58e3913f91bb62c386ed1a65256e48b826b12d917362e688e48d4b172406d41f383e60e62252c6a5094924ce4998970928735ac796881c926724cc70c86f51ace256c6a389429ae334dc75a85cf0bde15246e2409389fe024a697c0bd0489347e041812c9a330e7c6044d0f87023e42686cbc102be303a683c29d0aea16a2680c235067133d62c385ca998709242c086d6990f35945ddc5bd0e0d2d4e68086b4962b06d46cd463999262f541e88c8c8a4b036c31c82cd0ae60a9414d826b162a16c45888b530a4a22525a9c29b162216c416685730a4a0b9c2b9880f1c661bd46b388b31ad6228a58ac0db0c720a944648249059a0a6c2c68b15162206f434e89c11ad6284231cc0db0ae60a9414d8b1519422c445a982dd14220f0431c4b53919209ac44a8573054a0a6c2c680db19422c4445982df101e07ac45186f98df238625a5c12309312c062f78b0094433f7c3798e3c91570b4c45546cd83ce08f417486cc91fb0f0c2e648ab8c9217b47528d2e85ff0bfc67a4897889e3462446c5bb115520762be8a208ea715f4686457f89ea15fa3a7c5771c2111ee242848908f628a225cc3c11b2a16fc25c84bd1a1d1afe2cd874e8bc310642ce852a8a9b13e447e452b8bba347c2f042b180de0ac2264c0ab1a0d0ace2cd8cc28563019c1de42718bce0aca135c4c9056209342c6829b05de225c138826b05aa036c159888d1d5a27aa264c4c905a20b4c167827104d60b5406d82b3053615cc458885b13d60efc202875308922c445a989fd1f2a1192159c4191ae509ae15982b105de15cc16a826b14210ace16a82cf05a60b444648871142209c4177829b0ae60b542c6824d0b6e0f041598a1f08923fbc7cf87530dca06942028fcb0d7a27e4242902b14510ace2b98465090a129c5dd8fca84e314ac158829b05de0b5406d82b30ae609ac1388a088a570b4c16a80db05660a6c29584c904e3273c2a6841904e227aa2a6ce35140638546f389ea8a570b4c2b9858d141214ac4ee433989da35c2159c2ef0ae60b5412682b314220b4c2e08d870dea18f432b8d0304a50ace2f482ef053615cc16a858d049a16dc40e83c1056228bc4f182cf05a2141c1c588c910e2270435f86ab09da0ea41598a1f1e62321c4838b1116960ce480e83bc8a570f0429542b187820bbc14d85730b1a09342a6863d0cae0a3c18d81590561225e2b9889685ab0b546c84965847a3f02134c2cf04d10b5616a82d312c9356e3248d4d1ab50b5616a84c98b1a15cc68242d589921c1c32487090c7e0bf42c6824d053636dc147828d1ba2069417e85c90b1a093415783051c1e37ec16a8de09ba3172415782fd1ba217a431f824d0b1a0a6c14681a5051e0c146fd8e0e9ba30c146e844c98e0e192438486ad0c7e0bf42c6824d053636dc146885b034a15cc2648fcb1162121423289fd1fba1af47148a088fa313fc28987d09c5340ac5014d438a1a350a213c4f7084d389e2ba8e6c9c1f03cc42a4e0581e627aa6e8c2a50536329267acdd119ea3eea701c29b051d37ee0f38513047a08a2327cd8b0e1e193c2f783c31a6a130c20a4df78a2608aa4b2c58d0ade25926f9c0af0bed259612682fd12c927be0f3822a88fb167c28b847c85ab15cc16a84791f9e1c2424286ad17ee215423289ee9bc331444f9447f8a1e11fa628c30118a137661a183a09ba70a5c75b4dc19af637cc344446989fa160c23444c1878213026dcc40501e6302a6d3c50f0b3e129c23d4d7b8b1a10146bd4ce5802a369a640cdd51bfe35ea5cfc0d701f917ce2f982b691fb0b645cf452b8a563202260cce50972130447e8d2898a33a843458c5083ff15cc0ff4da780b203aa6d1c4491cd638f26d0cec50df5119e202867e864f119c1938e2685ab0b5423c4521870e148471683a099130e2c6444d958df6))) (q (ReplayFast.packedGroup 6 0x129430f8d4f089615b4135893d128217622d0c4a50b42038c319826b11c918ce06680e3089615b42a98d4f0c4625144a0895c894b129406d45dd8bba2402311c92104d625d22d0c5a101c60334252855301b63f9c30fc9011a9e177613589568b43038c06685a1094a036c2a98fe70bb323e46a7826b1299168625280db089638f437d86ad01c612542b68fcb019a3f9c33888ec8b07010458a44cf8bce36aa199c3330936117224ec58b0692142c353447b89fe3a8a066c47b019a12942258e3d0dfa1bd43578d670ea6188a23dc4a51422129422580cd138219dc3a943d78cde1d4a08ccd6d0df50336252856d0896038c08c847b019a3a6c0bd40cd893a122424d825d136a1f8c3f08335078213c470c894f0dfa1bec357866d0d0216847da897307ae0f4c06680a90216373a23dc44b01c61224252847b13b2046422580e30912129423d84cf136911ee08c817b094a133c4e8444d8b16385a0d7c97d04d624a208cc5530896038c2528489145211ec24a8a2f0a1e160c08c80db090a27046d481af0a7608746668335089a27e41f88bb31802108c0af8c44889b10142c5867e835f112c25280e3092a28bc2c1855308f6046424284891452112c25289c109e6278c1d3844d0cd61ab434083350aa636a43fd87ff01c615b42ac81af077624a414d85d907a62fdc654840313f2045c20f83fa8bb312941e08a1088f7122424a8a2f1452143c23d44cf889613c40718e3d0dfa19b422683a70d56133c22584a509e215b443e890c899f112c0718e3d0dfa1abc3a984851a7a1be422580e30ada09ac25280db09e221f44b18a0b140a27b429d84cf205505ee25281c101c605ec49d839984d623aa0e0c44b038213c42a9817b094a038c1cc8515125e0794169898b197633a21ccc1c102f6112c71e82c58dea08ee6b38d470d3224aa0e0c17b01c624e413588e882f712940bd87c3138105ee420817b094a268c091817b08961764252823a82f7112c0bd83031c7a1bd46b381c10c31079620c80db0bb905ee181851501c6112c2a986331c7a1bec65b817a8383048c162417b8832262a03cc66d0d5e13c42248335070e109c3a9881d073205ec0e0849d00f2062430f81e486e312241b846f9880a1a12374c96105aa242a342c3351c321a1469c46a789121a9a373c4f1092a38f436ac5050b0e1bf437d86f50d861ab467385230b520c3423c46b195fe19be3798e188bfb1b0c37c4555837e3f7a28ec92105aa25d2252c5550bfa1c1c6a6861912e2155433784a50bfa1c1c6a6851c8aab19bc071844b0ada15542fe87090d5a28247ee890a8aab19bc35885fd0e161abc2d9844b0892273c4d084f3066a20740f9885b05c61552358c66f094a2582267c21b1d81129607185870896133c25284cf01c60b5417f890a899f0b4c07184cf05aa0b4441144cf81c60b54225856d099e0bcc78a88e4899f038c179896f05a6161c225865b16f2133c4e7465b9342234c4c344cf8e161abc40e818509e613fc16685b3089214341c384cf03ba196a2aac33509e613fc2ab8555115208f40f383851df208440c280890d622072252c7030dea339c252466f81c6161c225856d09e20be474741ad969e06b22fec4bd01c5129617985ce83e719b41c381f31a85070626681f281c7112c07181c10e0e17b471e41c1894a038c0e082f90ba2130c274cced0bde3ad2252c1c101c6129437a8ce70cdd129670c899e8383070450784a5038225ec22580e309e213a42b685fd0b7e0b3416f886f09fe07ac7e88123137e0e2458445fd83821bd46b38d4713c112960e0844b01c613c42b682d3094a17f450744a581c6112c16987030dea340c67384f10ada0bcc16984a5098a3592337ce59139912962fd82b70a1a153c4c489cc838313a407185530bce36ac17681c1094a273442786e90da9129622580e3094a198e71e86f51ace351a252c56d09d2038c2a985e703822164252866e838315b422584e901c6154c2f3866305d20704337cd4f12bd198e1388941138e376c4c245e19be2351a252c54d1211070660e86630df613c416985be81c71294274844b038225e40718a0c8a13166468240e3924a0f0409384110d46362c34f85b70dce39a426284cd03be0b3443684ff01c626f20e0c1c10f8628c2252c1c114620bc43e1897887af0f0419a83d68933031407f8ec883831264274844b0ada28344de87f10fda146c1c483c109e60cd42d98449128635ac150869f0d3a1abc33684cf0d021d4c1cc83950a120f5c0e0836d0152042c252449983ba13142668a0d0782178443681df12f23b0424c82ed0246249420a85931de1178617484e9047a13fc50684bf03ba112c1068211030a02244de83350cde20722e5cce71cb113a62f089d30a0a13a4506899f1c321bd467384e90bc2172c2c9890893a7112c51584f10bc23a5437a8ce713b6358417c85e0938b14142de87070ba126b62c882c6915b38941f144e98bc2112c2b684e9135a049c45689de89d31784225856d09d226b44bc44e98b6611244d68a2b13be13a42838e5907161c2c38384cf1a9a07745a5901e935b0be4278887d0b7a276c38389598a0a359236acd4f128d19c622584f10ada21f2334c5b7049a03cc2cc8e1e874b16541d245e18896178451589bd09d20cd44ef8a0d1ad6349436a43bd81820ef22f0c5e1135a) (q (ReplayFast.packedGroup 6 0x46416687030dfa1abc7ef81851b2e113c0758917125219d42428119059a1c0c37e86af1fbe06143ea85690aae2094034857f110209ec0a289d280d314b403441198cea03ac494848508a2247c22789170aee28840c28119046214b449185031a7519d622880eb123e113c48b86750d7b1224493467581d624a4075844f122e19d416687030dfa1abc7ef818502a6113c48b87d50ad2155c5468ceb110119d607587670ed62c8429ac2d312e6236208cc44f122e1f54270856909a6155c1068277104a26d444040eb81b604640e580eb0ea61f542b4855716262b8c7fb828504f6193c55041cb88a211540e581b082331b2439c830501d604641728525118d0abe548816514bd046607587d5089e115412e82af0232287c4be82e7034629444384119823214d43eb85e88a6b1364269853511d9046633a80eb05ce09747a684850af60b343ea844f052a2b2c35e81871c66046450e4027806a1154229808301a2009a39cc4d909c208a426f8b2a855f0abc33ac2950faa0c14581406980d23fea26fc45108aa073c0d840eb81d62c5c3ea8afd09be0c1439c867512e51ce63ea873915fa137c39e89728e7315a457e84510aae2a0226fc047009228b2075c7d5089e1ce426f801500b236ec39f80eb14fd137e39c84df0ff62324167897312f9137e16e84de8a47140c291473988a2155c3ea856904ee344426c84e1089e115439c805d00b601140cf822b047a36943f585e90fe11ce63ea85690aae09e40bd84e109a62a3c1648a9913b21ce41088f17010e087c06d8b2c953315a42708a8f059225f454782d10faa15a40bd85571e2e350422882771a2209e427084d310e202440438211043e193c5818ad9050a2a62547c7d50ad205ec2ab827901a2350422882771a22020c26c84e11f5e0c141174a8184ee09e4688864f1459294614a8187159528b654b828515ad28ae5158b3a8fab1f546708ad094572d242388adc86d30da41b78b3294472b3c7c18ada942b114422a8f1c8fdb1144229835289bf1cf416f82d309bd1f9652587e394a20f4451b47d581b61f8c3ea89fb09b2134c29a900b0236275a3f1c7d513f6136426981210fc6048426c84d3087a402c29b47e3a01614d23eac9fb0faa17a45ac47d588aa113c3f181d3033e2cfc137803708a2285406d87ed16460b4c3ea84870fca25cc49947ed889e11443f64a15889e11445118a1909120b0a3f1c5e90fc5281e5ac8b3908b62b4a4a0c94115851f8e4fd844f16b22ce4569845b0fc628624adc57d12b524f649e8af092e713842b48972940b113c22883811ead27ee22881db089e3b424f6c8eb137e09ac49d49e5870621a2355c1db0d5521a60ec85c68de7113c22a86f2901f0c5458c4739806613842b487390592276404880e71a811af6227845110de219435e886889bf136426f856909a6225439f8fb1101d276e5238b1907262c6a4ecc2d305be20da19fc44f08a60cfa35ec6bd0e05275e7858a8e8d7b383435e49d5947a2ac40fc8aac93a7054c3ce495b89e2256a4e8c5690aae0bac0a2827a87db114422983ed06a9271e7d782ca8d931b2424287d789a613643eb49b585c236ba3ebc0db0a691f5622787d70faa136426f856909a60b4c7d8896c92e73ebc16449419ea22ab23f6cffd143d1b2636480db0fd924f654083d115dd24062278451095623b63f886c891a72b4c57b81f914ad213e5698b1304ca2a3a034c44f08a201ac03484ae8fdb225c22887ec8fe311445ac87ed8fc612542438a268fc7113c2288ff914391f8628f8af68f3b2ba455b8ab506222ac23a9c44f08aa080c379c1d1033d1b56589831315891b2636a80db089e286422886c914451b56227845109551b3e06a8f7c8d930b0c362c48916b11aae1c085c689bb135c26e85348d4f13e46744699988e3aa2346c7070d0b17b470c468399b633541cf8bc08cff143467a4677869224ca338c5150b360a7a2fec05900ba1032184c56f09d614142c386710bfa0c1c18486ce8bfb19c42b784eb0a0a161c23c8fcf0bfa1c2a338c4eb0ade1b54674466f806e3e3a335c59305ee36ca200c04700961002334c79d0f36009a327c0cf1ce918ce0258fa085870b0c51542bf8786193c6ad82bf0e0e3f8230fcd530d721b222fdc3c10d05176627786c48b8f114422784b08adb3864379881c8a8b077c16c82f30bf615b42a28eee8adb34d429f85fa894b0b4c2e3444b89d616fa1efc1d5033d0f56064827d04f2074c72f43d397fa057c5d7433385ea33fa198c07f004d05ee0648037006a09ea071c0c900c600dc01a80611fd903361358932819309742b6844b01c612942c583bf080a03342da817b09e238f46d186fd0df61bd435786810d161ab46b3833307a60f542d585a706620324084848907bd12762f38d7487bf351c1df83df1e960d2a0bdc0cd01c6129420283bf089638744c385d902f5070648e834911e9033606689cf01c61294202844b019a1a144c040cd81c61294202844b0ada033424e868503810336066861f0ada112c07184a5080a0efc2248553099e242c334830312c1187e2b6844b01c61294202849d14121aac0bdc17b13651766285868c838303340e0899a8b432eac5fc815f187112962d084a504e20332252c0cd094a154c6a780e30896187c31988cf05a61c0c37a86990bb118ce2a980e3019a) (ReplayFast.packedGroup 6 0x182c0eb80b701ca042c07f8b3315360dfc6cf40b788aa113c6f68acf04ce1b12028cabb15523bcc067401b805a285456d8041009a014457781b7016e2aec0838b310546006c24b831503de028458c8a4b027a02c455480cf82b629b205bc05115de002c02686010cea0284776813515510286227845503de07e47758ace80a3002c30e8a1515b6013430080a114da02dc5258075019e2aec04581ef0de6014456740cf814229b40b18b250506056c54d8e0b155102de0508a6d016e04f4554814902b62aea05bc455089e37b4567800b0c162c64133813f02962aa455d80c70afd028650a8adb009a02cc00d80a11576041c56781b5043e2c940ec828905262a6a059c04503ae002c300844f08aa00dc59f819f1bda09740f78a4b000a3bb407f8aa90d9e2a6a050c00b0c3a285456d8acf0296292c028c14d163207f47b6404d809a2cc200dc35b00a1002e50a8adb00362a6c07f80cf005a010405985f7009a002c598404d815a07ca005c04d1496006c0598a9b15b6189c33280a106fe0dcc1c08b33165e2cdc1ee8f0f08e2002c1a640a180662b6c00d8a9b01fe033c01680410c2a02cc2fb80e10aba159c2b4856308a2155c05b8b331e9e37345978ee105122c941418aef0156028455d8a6d008a01f40988f70816f109459a40b388a2114c1ad80510d562cdc1b1809b86a62cba026cadb00362a6c07f80cf008200b42ae85690ac611442ab809b009a01bc090811f16662aec05285f706c23d3c291409b80d6026c2fb8051016e02fc14c4051889e11441b4404d95b6006c54d80ff019e0104016804d15de0a1c59a404d80362a6c026828114d9013600d8a9b009a0a0c592404d95b6006c54d80ff019e0104313802d051206a40bc8167159e2aa401b80511f8a01342fb401b80360a4c577401b822e2b6c020802d09b213842288453046206dc11580f70036026410a806b016602dc1a98abb16622cbc0838f54842b045c27084d9046208ac10a80f68133026c04c43699f0e3dba151c44f08a2146c28f84ab166d0a4e08b900a819f06dc0dd8aef019e2cda143c293050e0a66536815f15750a4e1438abb02b237a45544287885210b45998b3106d637ca141c9b10503057c0f9cabb166a10bc59c4069808206ec2fb405188aa113c0e9819f09b211441ad8069166e1b6c5028e071ce62cc4337805080d30da47b08363018218cc597404d81522cc2000cb39000204340888abb08822cca000c04d000201a40dc8041089e11540ec86f31bda07bc525802b0bee17d430086250352001e003808a83b301045678f6302f218a2000c001050a193c54d4069889e11441ad8b3903b22cdc7b7843d06d101461af8b2e8003000455d8293017a01441428a9b050e0a045438acf04ca05e40848f5d037206940208a33088e013414d8b39050617dc2fc85f5162a187433d862503de288c0d5806909ea2cdc238848708b22cbc14c837306ea2cc459983b50d2a0edc1df80db03e618aa14cc45108a60d541f88b348507113c228835b0506076459b428386b60da41b1811587da2cba000c293017a01441428a9b150e2b3c132817902123d740dc81a500821cfc00880150186045414180e50c12183c31286210356288c026800104fe342c2458b36817b15a42ab875304f22302028ca8702123d740dc81a500822b3c0bc82650352189c312861d0c86288c151804d019e17d424d8b36800302f4026805100010a0e0678b370b4a2ccc2208b38819f113c2288f6b1671000659881b900820a8c32186450c4a06a4000817904fe2b3c7b7835f006e074468d8b2e80a302f40dc8041050a0a6439f8a9b0022005406180cf150e3d74072860f04fe0d6c6eb8f6e809b06e4028804d0d7a2b3c0bc86c915de1ce42968abb0c4a11740d48a9b05060a6c39f8115164a033c06a8a87155203ec1ed8f810c221a5c2058b33043e10fc53680a3166114b62968a6d01461cf4598473f850a395c54d473d8e72110e55d8443167114b639c8abb0c3614b432186bd159e01340dc821f164a0a0c18382a3163209940a28a868a5b1af42964739861e027c4d88b248d7b1af457786c98156029c1888abb14961b160a48b188d7b113c22a87531bda2c64525831301522aec59c8443166114b60d2829b053a2b3c5118ecd04662bbc0b98abb0a5a2cc405486758296292a296c44f08a212d459b8489092a2ce4298891883b3076429684ae8aff041c0724535862e2bba291cdcd165d140e0fe8ecc88bb06e414281a8861b027c0558a6485973dfc7bc8afc855f122424382c282330abc0ac815b14b503ae07582f501b624a407582ed09b2138408c81cb045e1dac22789170faa15a42ab8901047a209437982df16262b4c591830f030e2b1444089d104f6009c165411988a2247c227891701d61f5408c86bd161e0c34579411981d60bb426c84e109be08a2075c7d5023203ac22e8a9d029a2c8a075c0eb0ece1dac16685351251117608c8b2301d624a408c80eb08a2247c227891708ba1b14493445d823224042978485089e03ac48b857709e21d4c0e582310eca1da43ea8b1315a62b8c3818b4d037e05e437e87010d5e17c422e831d06ca0434056862882331144075891f089e245c33a848502320b3449484f10e061bf43618503046214b429189228a071384269844f01d6245c4948675090a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d043a58405184e049c3a841a18af223f20c4c3491a5905263b0826b0eed04f60a08ebe82631b8c1e785fe822b0454098814101b63afa098c11501b61b7208dc7610e760a5c3f741158ece1fd408a852482331d9c3fa826b0ef104563fa876701c609ac12a877881ab13ac6ab40c18092011427184db045d01de000832f13ad002e03b815100ee04fc03b804d0ace15a406f800b0182052c03b40c182322a8a059cabf016629f2005c03308aa114c00540b387a2000203bc04d00ee10e421b8ac480ef01dc054804d157a108c5a3407780ee00040268a3d065e294c21487e480fb1f8c0004077809a051c51e404d814a027c0268a4f146a01dc51c8fc502b228ea03bc0a5009a0304527807714aa027c51a821d14820354526847101660114367807c816700042278451006e1f2422d8a3e80fb02940268a3b009a0294060809f146a087c0ae8a48809b02b402680c10166055458d821f06162c9a026c0c1013e01f408a821b14d6046c026815d14b9046e535816114b5045604f807d022a03545378001018201dc53b8455089e37b4530845b14c611c408d81d708aa113c6f685690aae29e429882071db1046e5398a77089e114453385a51425045604f807d084a29d2070c593049a0afa03ec07d1b02030206ac45108a63eaa03bc38100ed03061868ef30181033e1af827e818f0d8c13f40c3889e114424a848d0f95030605580a5148502f635285e8816f043458540b3815a29c2057cb51153e2d0204dc451116a026c15784951179028608d900a8137114445f88b480ff136422784d308a212ac434853880ef113c228852f1b49000619f800080d32d643f08b4c80a30a143a6404d808e035405740039342049c49c400180022a1c3278002804f15742b3804700960ff2001ca9b00022a1c0a380031575002e0228e84801324cc4aa8349128d000e0008a8702b2057c5548a6d008a009a000c00100162c1c07081c3037e2bbc05e8ace800301440058b070212000454d80c50012292c03480e5009a000a034c00b160e113c22a825d04ca098c5678b190412068a004c0011536031401f80511662002c583810901c200b422784550152000c072825d04ca2b3c05e8f4d03462bbc59b8f6f00d1000e062803f1662002c5838109005a114422986090c1e184c13f835b1ede0d7c597835507b603d414284df15b500060288b3100162c1c084802d008e01fc04d860f0002000c536803d0bee187403b8acf04ca3e040728aa9018600240c480af149607f405040af88aa114c019833080ef0144598800100fe002c5838109000629b404d860f01c215a42ab807704ba09e407280c702822aa203bc00b01c202f4577803d160e0424016844f08aa3d340d18b3700d307bc7ac400380a22cc4000809b0c1e01fc023800b160e0424016844f08aa02bc5778003159e00dc3678aa9018e039412e826302fa3d340d18b1915b62cdc0f7820900d2292c30080768007026c30780af15de0144598800100fe011c0058b07021200b41328f8101ca2aa400180090d9e17dc019861d149607e40c440af808e002c583810901c202f456782651f02039455480c303b21b3a000c00b160e02bc0518aef14da0004059409b80a2013404d40b3843a2b6a04dc051166201fc0058b07021200b426c84d304fe010c020803d165e2b6c536809b06ea0ddc5998b37043a169457785370a3e0b0a04dc02d00a22cc403f800b160e042413f80430fda2cba03fc35b06d60d7c08a8b3280a3002c07085690aae014413d80bd15de2c1c18b844280a3002c5838051157614d40288abb00162c1c04d807f14d9026e187821f164901fe0288abb00fe056c554405180162c1c028800103962b6a028c0b3159e01fc55480c700162c1c084805101ca183c3028aef0136292c0fc807681372bbc0058b070292026a059c07f1552031c0058b0702120144072860f0c0a03842278455017a068c57781ef00ee292c104809b86222c6203bc077014e022a028c07f1552002c583805102120384016844f08a21154229826504c62b3c58c80bd03423d340d1820915de01c459b81ef1496029c77686031dfe026a03fc07f026a2aea03fc00b160e0c3c18b8b2515de086c0008ada80a3113c22881b3038e070c59b8aef0a5e0e04257400b80fe002c55d805115de050440740a182822c6200dc0750115002e03f8aef00a2006c0058601026604c458c8a4b03f6029c067407f80a2002c305844f08aa0284525803300fe37b409e8acf1632099c0988abb020e039406180c51a82011c54d40a18036002c30080c1016629b403a80a1011502ce06080b700a2002c30580450166020c0d48abb020e039406180c51a822a6c0ecc06101ed06a62b48557023e34546be40c180360304028809d1bd229b205bc05104ba2cfc5678267163202dc0528133157502de00d80510016180405b80cf811601d47e28a6c816f006c050c1ef016d014605080511576002c55480c70036182c072810b087e2cca050c0511576097459f8acf04ce053458c405195520144525801b001618047b281ef01422bbc05bc1d7018209142988b3880a32aa402880b715de033c36280c70016182c072825d04ce2cfc56740cf823e006c05d80330016187408580ff16662a6c1bf8d211b3e2b6c0e98acf02922c640fb8f6c816f006c01980c70016) (q (ReplayFast.packedGroup 6 0x13447bd428d8b260a32204cbe302be2e4a1f9c8cb0492220a112c88904922342103c2251b86139207ec0fd10ca081c1768857076a20fa103c86301fa219440d83f31012092417b8593040e215a1f9cec107e503f635280fc87fb10ac25240fd81fa16746a783fc81fb214c07e885687e70fcc41740fd81fa218a1f6cc0f1e8232d207ec3c307b621341c588610b1615bc20484150246049c41787c31d762024152881b04b60a541f680f301fa2a52204c8610ade206c34e86ad0d1621842c583c301e60f8c1a1834910be1bbc35f43fd905e206c1f9c26b10c10fc6793869e87db0bd412485b5078603cc36b863d1d710e4628281df046a0bcc168853d04021934365839083870bdc2c982d3049a070c25b86f509490fae0ea81db01c50f3e14f87da879b129c68443cb8afa160445c41e983d23e9a1ddc02b014e09fa0bdc2d702f50b8e71582e2876b260c17143ab838e15521d2c1d104ed0e8e2c982e30bde16cc1e0840f0986131c69a8cc30e0d0b8e386896f0d6a358447942138a9e0ae2100c1df0a0a08d4316820083370b8c7e881eb04aa060c280819b04250e866398c6908e2316206ac2f901a90e0636f86b91a7d0dbe3ee87830f2e13dc1b7866d0dfa3a521b7c02b006240a21b4c2dd05a6220a1b0cf6d04ce188430781b286b716541a4850b07160f0c33983a0801f003c4b9434f801e0d3a1aac00f07750966007825886a7003c6e4434d801e372a043c00f010d0cfe0078d4080e7003c039433196f607e4630431b8b722ea2187c5670abe15942ac8d88861b003c1bf8d8c861736b40b5816317dd0b862d884b8857f13b426440cf8086033a15bc5b50bf50ab6017858283cb17240f242a98b1a380a153c5790bc10a8e2bc887c853315e46824039875200e214bc57316b50a4e28583a4851313cc8074287819234520d9c0ff03650a0e16f86a6850306d47d1427d8192397213dc0c91c8d09e60648f1684ef032413b4269819209f212fc0c904f108ce2db8fe8842b03243a742078af213020fdc24b04d107de2d8842683e713f455241d98ade0a9a0e2c5871f9d070e17b8fe2837f22dc00041b3818a0392067c0ad019d01861c98060830f30f41878ca082f717b4324824b1e2212fc15b4149801e13844e3411b8b3e0a7a04bc3870756025c1d1411798060e7c6034115809601146268b9b073e3122071c0c904f503661f58e6480f3045c07b80fb07e60362031c00f1a1d01860528f9280bf141c36186470752148201cc3870a0e0e8201bc5791bf100d66428b7303fa3172019c0c919f900a62828d44801f046c019800f029200d4014874119461bd4673867f0e8d00a601a80290066046c0718731030e15b43a140358066046c16f814905360524014811b001e1c0c37d86ad0b66161c0198449006e15bc2d580350db2091c01c817b058e1cca01cc06100c60aaa01ac061006a00e403183cd07960aac5eb403799ee0b8414b8249111d00a6007811b029200cc2b78e330e0217c437d86ad0c7e0b7c27c85870052017c01b829b05ee3f2c31d81bf1aaa0c6c1b7810f038a08cc2518e630d8200fc02a4037806e00e43ab875b09fa11ac3298485022a16a202fc06300c20aac007811b029200cc2b78e330dea339c0f785c900be146c28282351f6e17a4122853d19061d0407181148067046c0a4856f001e00cc03c871502630bdc6b440798066003c08d81490ade161c01b80390e4a01e4098872108d6194c24284a70e261c8c14e85a91e7a1b8a098c11b09e21124019800f029215bc2c385b30e2a09ac14d871701c61c4c16e8249111e16fa03cc0330e4a003c08d81490b6613f40d987191c321be41eb86fd0df61c7c24284890c7e1c8c23e871503860694135850d0cd601e2019c00f02921724030803900c636d42f481d9006614043c381b3066a0aac3ad829b195100ce6da81d9001e172408d85e903ce05242b785870b6600cc01b820f1ece08c4166813103661c0c38085f1037e1d6a098c061006a00dc01c806308d6241c24282ad0e6e0a745ed85a9162232a462f825f026107660f3800f0236052428284eb03b23d9c16684ca83b3003c08d81490ade1404373800f02361e0470c86f519ce3edc3ab41b383661c820a4c00f023615e40a487271c661bd42e5879e8293046c0a48e190f1105266da82c3001e1bd46738fb70eb9046e3c687ef0ae6003c2c385b300c200d4019803900c61d840a480e30e760aa408d81d916ea2d9452283cf07a235ba0ecc7ef0292038c08d806300c20aa439d876103b2003c2d981f303ee0e4c01a81fb17b210dc5ed41fb8ae60f3c1e887c483ef1fbc2b985b3006a00e45eb8ca7160a099c1e68c9b0ebe0b9c32a872b03f206fa0f9c039086610c46548393195d07660ec8037007207cc632842118cd07ce0f98035006e0e4c0fb841f18d60f445e841f7806a00dc63883d117a507ce01b8039083a10c4632839318d9076601a8033006e00e45b18b6b16de0f4420e8b6c839700fc6f540e384aa038a0e1c79b1b6a1c6a0dfc2f705360c620d9cdb50f9904660b28bec822b0a6c14e873080cb304c5cb8be8802315e4405400f822a046408a80650022003c0964065822a036c03287750eba3f9c3d782fb0fde06a6169840880cb01840328fe7081a06cc13581a883671d043b8858d080a1db464087728353) (ReplayFast.packedGroup 6 0x2dc55f436780020d941b38b448ba32a247bb41d583aa09da2e5c111021e2ad22e3c041007e2a4a2dbca0711a603f22d5c05d00b6171a086c10d10dd169e28885a68b230e7c2c842ef924e0bbc4bd45298a4e14a22d3c53b1e0e14e22cac5871e5e16aa260c5a712c510ae0dd80c68137225c427809a86eb135c6d8410586ea0412204c595098210aa085c5b7115d04160858409020a2f12298c5311295102e1b5840a8b2b130445341898b2a06222dbc88904d621ea2d7c26b120916461af8d98887b26ec21e8a188b13162443d829b115d15162c885448b130a742c445458b2615122d6c8f904d627a22d3ca0f04d624322c4c8af052a24222c1c38b071224aa2c0c29b119515fe4e6856b84d623ba2b2c5dd13e9157e13588dc8ab315bc2d345558baa25b22a2c58711fd14d617b88d085ab21fc16a88c48a63278413588f68577084c15d42b78e121c1c4b382b68a2f145c02fc4ed00bd139e38185bf09f203f226dc513047a3faa26ac4d509b614ca204c37502162f3204ec09f013a2e7206ec0dd09cd063e2b486f304d1007e13e801f031d08861108c54844b1024112452f9c1e208a10cc4f9043114b632d89388a4715bc75945218b0e3c4c2d4451f85e2236227ac4f90a8913ce49782d511bd138e0be8da71a2107e613281f9100901fe26c84d300fe14ca26fc1211af913466028c1108e22fc2261ccd519c611c463f4383941a1ba4508437f87060dfc29d44c185360a7443b41af835e28c2253c2f9090d01ce11f824100e5126e27882a6890f16f4274870709861742224c249056d10be34c8d46876b0be41da43a385ee0e8a204c24d049621ea10cc4f101f902d605a808504310ad610d82b4844305746634217842e088427243318232102419844279a1a315217ecbad187504660918118817f0bf405f40ed8b6a03b21fac2fb085d0e46276839083cb16740f243bd81fe126a1bac107090d05262b48148824b13cc09242158b120852086c83704d62092052c10d014908a626884d70451096662a8c2902b2303a052c9af1351008e352841d004610d409d80f9077a0292011ce6500460dd409f82590d4a10741decf0109bd0dd612c802308621a9420e8e350a3604fc271842684b3052c01141a183421e4a036c25918a5008e73280a5086a1a9420e8e350b72146c1ba8f0100d6019c27182451af2379428c8217043607bc2958f9d0aa601b437583bd09be050461a8bfb00450ef61bf83bc80db01b41fa443f92f2105c43640a58862399405240ad8282129a052c6a5083a38d428d84e30d4a10d405280671bd2109a052ce650d4a107471a851b09c61a9421a80a4807b130463c4023986a008c056803d188230ec5b48bcf0892098c21f44df823230a224bc4df18610f4e1e98c3c86f72fd40b08c8a814b0dec24b84c90a3e11aa04fc09f014a2d82260c285180911ae2358c4e85c315e417044af977230940b28c08894f129c260442786f6109c0ac84af0916147c608416789ea305c5f78167187d13d627a8c2102c22f9227ac15d1c35131e4ca893911d214244d044b98972131c5ca815f17c9131e0ad81591719122e2638c1a86f7315c619425989162efa06fc5690ace037a0c7c25904bd01b6036818e807b00fc01e406d86f6400a035c07100d9019e03580670819138e1c184b300db01b420644df97e6056460c444b9a223be2086c495091a2692011c10d00450dd61ba835688570a54479435b8b5a14fc2d7412d9f163e2409642cf90060b3c4b58c5b106905fe2758f3f02d315ec22541099266255c4a4835b12c1007600e816880873e5c0bf84de807b010c01e402382122f140818bca803f007c011433f9282275407e41638002082c5218aed15e610ac564406582c601920b4c0210259037e06f833e80cb01940b48b8f02d62f7a086c1070219137e22a856a8997010467944c998662e9c0af8bf4898f30cc0ac8bf486170c2c5d88c3f02be2ffa252c4a5045d1166054809d17710426084810701fe2f9a224c4590891006e5bf801b1771110e7ba808b00ea2eca04acf890129058e0b4844302c605845c144c1986632141898c8286db0db466e8363199d0db61b6835f19ad02b605684c10152028c5ae44c196ce02745cc40ad814a02b404f8b5e8973305c5ce816517dd11ae5dc815f181104360868101178d0de60cf80e281770de405d42338b3208ca0bbc17502ee01ca05dc0bb08d5129e11884a6853f145c14f44b797f2307c0b28baa895f309462781591811129e6e38315062230e2085c107021512960c08d1104d100f601e8b888937031407a44979822057c5e1448b82be3032085c10b01fe2faa243c101021e2f22235cf891f71031e02180c684f309e407b446192c60bbc48640b9840a02e222cc1bb038e30b2224cc2f037230da223c1c708c10b8e1e082e288872f84609815f172105a6221816902ba059c5c2444380ca056c0ac8b8682330cc408c815917150cc660a8119173500d601a85eb066106461e18e011a8d047e0938d671a060aea070c57b1ab102fe09380e080c7047c05f8062831f113c28084e4809f18646238e30800f06cc30786050c4206440c7804f000d10fe0168f5e8233056c08c41b1877e166473b4181830206c221ec57d19f635da217c24d03be1b4a215c1fd08b603f2213cc1b184a147c615442589ae))) (q (ReplayFast.packedGroup 6 0x2332007c5e9001d03be172884101c604ec0958353032e00ca007c00f026228244d08a11141a15cc077890b05f211e438486ad0e160a6c0c58a030b3e145c4e740ef94220be423c87090d5a1a2c340870b0d8619b42c387bf0f7a27ac22680f1080a2e940ff8bf715ce0d8c0778cef057e394c0d9413182b6003c763815b001e15e469586f519ce04c4699890882b7003c260800f1346282c50786b113fe24342bc82f50a4a0a6c0cd823910b9055e2c68dd2801f003c0ad8157031e0f0417c809b131225d204dc09b1ad5055e0d183c105f226240ab893483470e2417c84e8831f26dc49c4037824e15e412582d70b7e00dc37a84cd0579056e007815b138223ac746893a82b7003c74d81ae813717bc3868958801f056c007818f11d226e417a8eb10782026c38388411a9a12820c7c2c70b262714472400f82b6003c4728e831c71056e0ad89c1137615e469586f51ace101a0b3c2e7108d056e74d892902b6058e2928a3082b73a6c5178d6b0d3e1b0c1728841027600cc0c28943016b287c0cd88711a02278a007cd6b001e17bc38680b481370f04282815711d2026c45041578a0a321a0aac249056d054e0ee80b68003000429441498002085a092c001040d01e60008078821f000418d40f980022232075c0011139039e00088a881c7000413d40df80020f92061c0011a4502de00084e4816b141469985d3124902ce27c84f7108d02c64c28e8111cd02be34783fe815316b44a640a59d4206c450040a18cee0f8a04ec0f307c60d24499826b1449026e2c98249056e174a045c2d307f9021e4ef8a25069227d2040c9090386257a03fc51312c901f631182c280ef162c14d80f3115a0a4203ac2f5055101be20982bb071224e2036c1a708e901a600080b480c30a6c161404d8972087c0b3404381120272018c2d10401009e0408328801f34dc363853f07121524580840e801715f4092400585f608ca000c0010096011c2ae8567000a10042fe85fa800b00042d5804b008e01742278421083a107c03f8027000a178405780c3037e1f4a002c0270b56012c023844f08a21eb43e787d9055e02ba000c001086e107c5ab40018016136400284330002113c2698451001e27942998b59169a295c0df83930149003e00584d9000a10cc21a84d31e0a16dc54e8451089e010a005c151000a10cc26c84d302aa002c22784551bda15a413489e50a66137c04d400b800a10cc0aa84350b6d0016002843b028e01da002c00b000a04ec0a980b106ce000400780a1016e01340f78f3301ce021c10e81c700622af451e8aaf01520e4c2654031816200140a9813b00160284018804d8ad21bcc13b847680633ccc0738317010d003e22784511ed6003c32786d50bb9003e434806f2015002e0028153016213842698211027611dc005800f1eb61e72007c4d309b214dc270821100020cbc2278163067e0c54183400b89c2134c108855d09b2159c2b4844f08a2115425583df0a7209dc2108f8706ee0fdc07c85dd092e0c5456040058162013400780010ad2001412f8f3300150016058804d001e055c034806100ee1084002847b0002063c005c5d50bfd00162e88367000200c42ae84d90ace114422985e90bca382c10f821b00160fec2e38b1f06b229ec4f88a2b167a01b4002818f1afd00160f78f3304ba0012036c6930bee102c249806c80c3113c22884ab08f60182002c00500fa28dc03a8a5880fb1804002808b146d01a627084d3042215a4227845500d2097c0d185d503f101a627084d30422136403085370bd60b3c18340618ad2113c22a83df04d23d4a026c0690ea605040588569089e114403b84211ed6037c07180bd047a0bac0a4821b038e018402680b280c30004227804115c22b5456383ef15bd013602685d106ce000401885f71516180403e83d1168a018455540df80d202c40a080770842043c2f380eb01be0be459440df83ae15742b385690ac6155c06f410f83ae157426c85670ad2158c2ab85e90bca037e76b821f069901a6058806901660004197826f127901a603484d909a627ec29b80bc80d3136422784d308a214e403480438956010c10740b186ce05540a8813f041a15a422784551bda09a400780df016217540ad40df8ad2113c22a8ded04d2003c00081ef0122037c25d8a7f08b60b2c10d810f06d20cd4445420d82aa054409f800f0ad2113c22a820d0162056c16785d507be17ac12f420d89c2134c048820d01be3dcc3ce415b956e2a9c0ad8a68860f0004197844f08a2276c1838b21014b02944d3410f821e2adc02685ca80d3136422784d308a214e4255806916aa0b0a2fdca7b0bc1116e000844f11420cd445d41f98ad2097c7998001065e2bb45428acd148e276c0fc8afc860f0004566845b1641071e18381c703762b52183cb0f03722b82165c2cb15722ad41838ab68b6f17ec562420f89c2134c1078001065e113c2db4317843e0b2a137c001062e3da4541404380020cbc2ae85670ac6113c2ab81d304de010a2ffcb1d07a22a122fdcaf7062a2c8a2f5c001065e134c22a81d30c0d1786000844f0efa0cd43d4447789c215a416484770baa177655b8aa702b22a5a2eac8031dc63b92087cab7021e2c722e5cacd055a2b5a002c001065e00143f242cf8ad209a4270844f09a608344018ee5059e0c5405940b78b96) (q (ReplayFast.packedGroup 6 0xd5c2c282ed003a3a4c02680371d36157c496404d9bba3a6c49b829911cd0076749801c806f3a6c4c9401d8152069c036840519a60d240e340098016003c2f38e93001e002c13885e7006e007417684db001218c405284bf09f22dc44134009809a0024061404d85be3a6c40940098af2166400485090d12160c693401d801e002c13885e7000a111401b85110b72133c26d801d059a18c4052823b09f21bd47568842803b158403980870ac2032400e84d7009a14ec1148d11039e2dda026c241047e013409d8de9094900762998539003a01a40324073819213f42998539095201cc03480e904be01e41854009878214240798ea100120f8a061c2d3105502962bc8631058a16fa043c64f1e82097a00ec13b003a0f7c13440379d2600da037c4ff018500de2bc80a9034e00dc036840509b6033469486fb0d1602940c4890480db24240d4895e806f0bc417a88d0806715e448481bf12bd009e46f88d112060b4c4ad4005801e002c2f38271004e00cc71a841f054a3b2c6c982ed0b36144401c8e9309b6159401b82eb19e201b457d892512f20f2c002406d80da23a470e891480db03cc6bd86890d2235343208d6b02ae228201cc90b134228344f589fd0b32119a019c5e704e200cc20f83b906ae0a94749856519e232c46558405010d00ce2f3827100660a9474984db0aca17541758cf1030e327401c84050c7e249437088c48073192c34e806f1ad6000a01bc4db0ba900ce48589eb1162273c50186e108da06c2013c00f001601b42f38271004e38d4222849d1abe161401985110b723a4c07682cd100613fc11e80e7024a112c4f740278bce09c420f8027006e00ce019863111b623744738c8911c500ce74d8032806f3b2c01b403385ba21d2013c41f0bce3a4c28885e704e2003431880271d9600cc01c80ed85c218c412683f280730f041b488031b8a13fc14c869d007214ca036c5e704e23a4c036409785ba0b7c403406d8af20894054810b05ba0efc036890911a2162c1ec406d85ba0bd437081a90c7a24bc2f68d50807312140984037806e236c43a88e105ba126a01bc6311d260032019c5990b2e263a013c36909b6086401b82a71255003626d88028017003c6df800b007228444e087f90ffa24a41e08155019228c40d7858d0ae60b94013884110e2048c09d8129025613ec6bb827d0066382434f869d030a041432386bb0d160a246bd8a1f13f213f407784690b3e0c8c51485d704a2093c07c832913c6342428580ed090a025c0f0847300da00320aac00b007202ce0b189288073002c01c890b11d235ac2f7870d097a249201cc00b0166055417b83c1007221040918b530821055617b83c10b262de435a8155114102ce005800f0706283405980c905ca210409d827d006633840c2817d1cb2273a0bec57313421c2c38486af0d5a20747e589fd090a13f4684900301f102ce0058a0d0706003c15288b101661084124829b0b2636fc25e8b0d0e1206f401382db10b502ce124829b0b2636fc588802710b60b6c0de8709097902062a886e080730f042c9803916862de201cc6a11271002e040817d001e02cc01c802713da002c4b488d8807300e427b89bf021b149447540b3816615e469486f51ace101c0598039129e048c420810c807300e42928e9b11d500e646382dd054e2782005c2e901920f042bc89ed071213dc01c81d91a52253c37e86fb024619b434086ad001615547e5403993da13dc27f857905de25ec12682d31aa21bc42f986fd0b0a165c0ee8039202607cc50e410d816614c408682df054d05f604089a3121a283c26080db0a4a2104172813b025209f40198e09203a06142b689ff033621746f482df07a50206253808082a713f40a9408185f2003c0408579038607e4013c2e703d616ec11e80e708f63f4c09f88410d6e156c23d823d0a2613fc779802713de05f462183cd030107e62c38579019a3a3a0f3c2dd1135070e4cf89091bc6164c17b86f519ce34d428689cc8103020471b83c113123af446a408182b602042c381c30a1a069a0e3c5af1265070e69a8d870e0e1a14497416d89ee13c44cc415b85e614d2066c4f909ee20f201cc0cd144d003e007816d00721a940ad890b1c0a27ac50684050536302c7a08cb2807305b400785c90072036c472899d02b6279c0cb82c28073003c2e480db09d605b4007815b0af234ac37e86fb0c8e1b0c34586ad03863a4c05481c7142e121401c834306921afc0528904838f23bc4e687e71385070e4c588df07fe267a0dfc26b0a9a21620d3c57f127d05b6007816d0b92069c4dc88e5038606fc4f941c39ad61a743458d7b0585069e2e481a7037f036c0ad41a7834e23a44de8995015f02bc6bd41a78b92036c2dc85191d2615946b5869d0d461a0431f868b1b16068c49288d70d0e0a5c07884170ca22454197852f120e21fa0d1cd7b0dc225e40d188c50a12079c359857d1435068e4bc892507ea21b20b6c00f0d4a05b20c7c2e504f905b60078fe7031e2394161816d13220ffc2de86e482db0b0c1358dc102da254a0cbc5df07fd05b60b68d78831f056c2bc8e9b1a561bec37a86ad1ace351c4c2897f07fe236a0adc4190b3a38d422282b11a260dcc7d58d8f078900de2bc803710ea142444c41318af20f042da89330262233c761888682630a4c2b888850492) (ReplayFast.packedGroup 6 0x33cc1c983d101062ee2046c01b007e2e8402d8017033a081418a8006807f006c0238b8d0202012c5db80491746016402d802f036a02345d9808f19ca2e041b0803f03de183c05d80cf1771023e0248ba30036011c5c68b6103fa0d84083408d80922e8c0da802f008e2e34080804b176e00941ae808d16c2027c0fe85f706c218045c08f6502762e52046c08d1702006c672408d80922e8c0238b8d00b2015c02d805d0129006e0248ba3008e2e3402c805700b601740478b810036027c0558007011a2e8404ac36103de0252046c0130171006e12e8047171a023c5c081b30c1e1984302860b005a040416680431756012c5db80491746016402b801900b60174012842b1786029c5d0826d015a17dc77b8bb3064a006c22b8183066e02345dc809507262d8200dc049174606dc003801700b6067c6f681ef16c212d400d40ad80962edc00c835d022d029e12e8047171a023c5c081b30c1e1884016810100962edc0248ba300b2016c01281b502f2140c0c680cf04fe2d8422b8bb906ba3e145d9408f84ba011c5c6810100862eac0258bb700922e8c00c805d04e62e84053808f16c207f4156835d06762eca047c04702de023a053c16f008e027c047c1370971010e0248047171a034c08480a7008602b45c04043818e2d84015810900962edc00c8113173a010c047836306ba2f0c5d98ef71f322e8422b80d8811f0424024804717462e34081808f01960c4c5ca8139175d044e5b081090092011c0698ba303722e340818025025e2e540658bc101ea184c216842917722ef41b58f08818f050c0a781251739029e00b805b04ba047c5d0819d014e08241028baf0622001a053c05b04ba005c08f8ba1033a0424024804701a62e8c0dc8b8d0206012c5db802516c200ac0948b81077a098c30b8baf0406001c05383bb018e0d745e18113176504a612e8ce4824b0c4c5d7411f808e09941308b81175e051409c84b8822f3bdc5d94109808e2e340258bb707ba2ef41ed85fc820f33945c040d980922e8c0bc8047171a034c06c8b8119ca09747c1861b0c4a117206cc265015b12641de4099836a2e841e88ee71765023e0dc8285039502361e8808388622ef201fc267036500d60208dfc800f001c2118c94800f30cc0b780d9091604ec0b780d90916132464a8fc5000e14ec00f400797aa03645fa8107192a05bc264848b0106026408b8fc51922042401f800704fe183c0d980ad02820492003c0d917ea047c056816f099232542458fc519220424041809906f6041c0a08129192e32145ea80c516e62be457a813101ca183c046839302aa323462e803506fa0d0422b8006811b181432e808f07620edc04681f50a0e01ec2ec415587263b9c6464131824a325c094c1bb044e31d2092cc8517aa099c62e825d1f363b9c31c411f81b205bc77984c8815b03640b780ad0915045e016802b17aa04dc5b9410986d60d7c1b28c93191e32341f38e2281b305bc06c80470015036606c8c94820f04040838bf50c9e2f5200dc459003611642214105822e2e2a077c25b02521ada076c05d1f7d02062cc808081d31d243ca81a10edd037613582c281a72e8c1428b8c819b0a3c2d183e081870d142488ed281532fdc76784bc814b011c6de409d824e0bc4109811e80db2654036892d05a6264c04e806d125a33a437d86f50e0218fc68185f104a6237204ec09d09e213ac27c898d13221b3441d409d813a2644036892d1132336437a8d0305e225dc093898a813b226404e883b00da24b40ef84f905ae15ec7de88dc813b22644c98071132e179c036892d0af623743e8848511561b94713406d932601c44cb830300e2265c04e89910bce237414d82f500da329417282a4813b25fc27582a31315021e2b78587123501c646e859300e101ce2bd82dd1e421702038c2c7131501b6038806d00e624b471d883b05be2652039c2d3132901b603685c901b632e2038c99311320a7403682a519320b744ca406d85ea2372034c3c3023d0196125857b05ae368466c40618af224dc6ed8954809b13dc066816d0336226a01cc3750455007e20e800e801b088461440098012007c011806b1f3a107400688e500c232d2006c41d1c6a01ac7ce84311cca12746af80370ac235e410f83310276050412f800d05f9007e004841d00d63e747328259084e32d409d81410106007c7fb85890a8a0b1a01bc37f0b4d00ce27b84f1134d009e1a481908017003c00582710bce144400280c9001200cc2cd8e3503e6107c74985650072136c0138573080a131c15089aa80670024007800b0bce09c401983a7083e12742c280371d2615940328405009a042413588f480cb0f044de892513be35ac6ff809c80670024007800b0bce09c4019404d880a351c0c8869d06921a2c6bd891c806f3a4c01040338a2216e474985650042136c0138573098e35ac34e86a30c7e1a2c6c581a303821132013c43f137900864858a0d04d62582004c005001e002c2f38271001238d420f859b019207cc6c98021048e09545cf84db004e121415a853a804f08640138e9b014a399c16f8826804f02a40198db9004d00862cd80c903e6345c74984db006e0cb41e483510042034c0388ce106f100de0648d171b26166c2888483061e037411384b8803b03247eb4009801e002c2f382710012107c1dc849d1abe)))) (q (q (ReplayFast.packedGroup 6 0x107c0004013826a00040228047086e109a000c0530002004c00a801700321e4474d87c68033012c024801b00320a7c7e3859f090a0c24028401b8af2035200cc7850f6e150c3cc4017802a005c3ff878f0f82006c1188018803701240228d1d0fbe35243d140198a0a1e8c19c86cb19ce174c3b14017802a015c02d8245000e08d439640158fd21fac1618587058e1ee2009c00100a6004c00d8038802700540098017003219a40178fe7004500be33887990032005c00980150cd21e84246805b00ba12cc0258049005e1e4c20c84c2805f012c024804719ae31f41ee84d080370c0c060842501d50006029800100e2025400d802f1f6600f4074402f8f4a030421280f905e61dba00dc053000201c404a802f011a146c02c804b009200ec022804700362ffc6628c771982028c1af805507662f7433d802d018a03fc30680350bf2039466481b904ba3e34652408d9f66023c3c9402f80e21e9403880010a36014c0258019008a011c02e801b17fe3314660835f005e2f7402a8099067632fa017c02f04ba00040298cc5009633041af80450036028c0248c77008e2ffc04a80710a3600ec01680ff0366183c32e842b04fe0ecc66481b709ee001c2918527011900be0008053198a012c660835f008a006c051804918ee011c5ff809500e2146c01d801700b600bc7658ce517ba00b407f809f0766164433c81b7036a18040038c631f4a06741028b7c813f35c43db80e10e69015605183b30cf218040b28fa5184204dc5be402f803201746dd8c63005e0cf465f402f809231dc0da802f00963304022801b008e2ffc01d832500aa33945ee4099872605445be405586be028c07f80550b2215e43338d59069502563d180718002014c0258045008e006c038816b1a323012038ccc5073e330201ec1ed00e1000600087a3007a00043ff8053008a012c34185db1a9e00e6022801b00b2015c025804700b6017409684af073e30140b28c22800300f400087a50fee014c02282ed009202540b7851309b600e4397823105060b7c6ae400184e2000204ac0450096312c00d804708d6057c1cf8c048003014c02d805d0ce2169c2dc85b1008a006c025804900260064023838f012a1ec43c9806d0f4e1eac2b7838709ee378c37e86f519f2359c0ee84130002059426840958ce2012c023808f0ef61e141a48c0501e61d12047c01300320e3c338804b008e023c3ca87b7069230140798754811f144433885b91bbe376c6ea87a10fb615042bb869f0a1607dc0a987d2811b1eec3c58d371b0a173c2c283ce80a31fcc3d889ad0f7500f6029804500360bb40248047011a358438587090e0e1ab404c808f013e014401e839f181231ec1428762807b012c0248047007a1d8a028c5870bda1abc029804500360bb40258049008e016c02e8095014e121425885590a1e046c028839f06d631e401e81b90e220292028c04b0092011c6678c0918f60f7402840a780960124023836d08fe0dbc3e583ab014a302463d82850eb10296022801b0096012401d804701460e7c6028c79007a040c0d640958ade1aec2d98053008a006c025804900b6017423784b1014e02940558ccf073a0254273804b0092005c02d8219033e03f467c81f1074102ae1cf847118f502960528ed2814f12241b880a5873e337204fc09f0fe5023e022801b00b2012c02d82ab011d026602980990fe6029c2b980a4814f0a6c3b1409980a63b2c04c87db0ade029414d8758814b13f42868521090a144c29940998132027e1768d610e0e17b402984db0b861ca204cc4fd05da358438385ed0e121ab438586bb00a615bc04f850d0a42121404c409f80a61b4417680c30b1e13f47658457008a006c0238099090a0e0476985590c3e0e7c1a381111812341c142809f18de3a2c66580a50cbe386419b40a58c26189478180f4813f3e0c77a82808133012c024853b15ca13540a4409580a6136a047ccaf073e32b2046c2ed0f421e8c4b787070bda0a0c26d871c80e301240228513045d00a629e86cb0051014e21086a5011a0254029808f00e210cc05240718f6a150c038408f811a014c0258045008e041404780da812b014c0258045008e1ffc08283c1012a023c3d94095808a012c02381050716029422087f3022a19fc0ac869a811f0e2c0258045008e34fc1e187071a9a105408c816508822ed2046c7c100a61f1c022804b008e023422083f919a21e9c20287ba811b01140258047020a04540b08d610e0e17b470c877e80a71e8c3ca87a51c6e1e82021c5730b2900162198004807f2314457803f0736224201fc8af118a00fc4638bbb1ac500fe01f86dd027a00fe01282c3007e179c463403f913e0ed445740258a3602f200dc02500362ebc02381410971009600d814d175d006e00d8b9d0296006c5ce814716c2010c5d580491746011c5c680591702014c5d0803f0e0a006402e833d1702011c5c6825d0366183c33e80491746014c5d08043175609b407f801b173a0b340258bb700b6009422b818308c62f0c0dd847106c60eec25180070107146c697405383fa0d8201fcbb300362e741e884351779006e0258bb700922e8c00b805b003600fc5d0819d1b7607bc22b808d16c2027c6728b8101da2ecc192808f0376014c5e1839317720264041408f80962edc5d9835d03de011c5c68101004a) (q (ReplayFast.packedGroup 6 0x11200fc51b003d004e009804480af146c02b406f80de011201bc0370089038626d804481bb0dfc02240d99fd6011206bc4e30089035623d804481a7127402240cf84e20112065d02b0089031e28d886a818b039c02240c39fa6011205ec511008902ee2878044813b13fc02240978a3612b2046c23d0089022e29d804480fb0a0c05d40778af60eba038c0bd1d25018e2858070809b0c0c031404580ee022c03e80450dee1c1c2f6804c80ef022c03b807d008a129c4f3408b811602044ae808d077e01142bc85cc811b020403b895301ba2392045c04507360204002842f128901de03b80a500fb282c74e804480ef011400284a71a6201da026c04d008b02f44ee807d145e248474087071a9a1c24504901f02460b0c2b986ad011a28bc490858d141221047258fcb11860a94022844880fb020403e407984aa09da03ac039198d01760008046801305340044019800a011a007c00f003200bc17c804d0dea339c6b0884a809b00147544019801e129c00c401585ca011a007c00f002a0204002805d09d60a9c0458828802b09c40078005002a21242bc8e791071005605082ed0102003c00282a71a8e12fc2f78b710dfe3ab4419400f801e1a94749804a801f01443e1882d04d62162002c07901020b7c007801500f2025c42c856f1082018402880050016100c7254033802e01844204015802a003c03c82df0102006674d8846802b0b7c0078ebd00a1003e00c800f05ba005443d81e7114a143434685d2802b01e471d82ed0af2095405182cd00ea066c16e804d001e00cc00a80e30b3e030c04e899e8187386437a8d5719ce27247408904813b26044cc899b042a3582019c0791c760bb42bc82dd009a003c2a28e8e8033129c007c0db00f2027400282cd0c5e3f440cd85790246018400b80331a521bec356800f080610f4061863b0032245c13a88ea8187253c4df40198c7600641ad409d810201e2049c243012501e61698079013a00ec27b838d09ee148c060ce9b005d027604e807985a601e401d40bb99ee00fa05cc0b912aa27d416982c113d102e604089f713ea0be424389e881431a9401c8de4813f0a8c4a3409983b6397a040c0810d4a353a00bc2e5002d02062b083031d0d01e616980348077232c01d893b0b2624e4163892e807724e401d893509d624ac151892e80771a9449b809900da144401d85531196160404f80f300f2176c1f640798b72178c652807917fd00ee05c89310a221a9449b8939013201b4495892f078600ec1418827126e24e42b7809900da16e42d8854b1196160444182a507e6020201dc09900da0f0c28889370b161bec31f868b119603cc01d80a0817324e44958663125d026604c827112690266497893909d60a8c495402f81b600144b1890d049a026450882d3005e22cc02382e91a962172002c9a31422001442e82df005e22cc05bc2e50155001601788b305ca02dc0028a110d9a01fc4ff848507ad02de01788b305ca284450580db008e0b7c42e819b13fe268c3588a0e8157036c023402f84ba00ba008c01100d9029e01f80ab04d6029c43c810b10fe377c43a40ab807e21cc053888701e603c434488930b7a042a053c03f0156029c056c59d0d4a106429540ab807e02b44498587015502b601f858705aa02ae163810a814f2254135888080a3014441280a70a1a2052053c051104a206417c8051104a321c41140519032029c408882305a6014441040a79046029c05582dd0f862002055c6a5008d029e40c80a5102e208c16682e5100215ec73c8812814b1a947f3401d803a082a051c12b0d6d027e17882f5006a232a04ec2f505f2147a04cc15b08c102562238d9c81032c44040401d80b2007200fc423003d023e0ca81e90ab63c32046c51d145d01de72c89ca8033121424a8465003101d612b845f032609dc0e6801c80e30e2c1a483f11e910186172812f00c1018e28c822c80c309541ea405d858620c4135881e804f13cc4cf40198032017448b401980322444013827111f5009e4898903080a162c00c891100ba245c28888f1004e351c159890e8033006448a405d9226161c48182c7122900662758903054623c200bc017003209540028375059214ec09d825f07d63e7200cc01904aa07b4737401b843e0fa200cc25504be01647ce801780aa001600b800b086e09541dc801b00b2006416484dd000a075202dc03909390066097828703a6097a00bc2550032097c090826903a6005a00cc11d002e095402d811d0032144c0f6822b1f8a391202dc1cd039209da00cc01900b3075c1d2405785ba17a402340138b72004a02ac0390889014e21d8433001501460938ead0b8a027437a404b85d61754023400188760002019c4eb0065012607b80fb078e035c0874047808e002c2118cbc808f107465e40458b4a2c4201ec51b001d00ee17a80f300ea153c03b40358b92036c01a40398846107400540358072257c01a897907b6018201cc035007200ec6e088d6807700e46ef8034807300d4468819712c100d601a8fe712ad00d670c8fe70dea359c6b5894c805f24342928a0e80531414014400586ea00bc26e400180020012005c001001500260008008805f0004031401b800205da00cc0010619005e0008354802b00041a940138a2202da000c0130002005421c8045008e0cc2009c013002b) (ReplayFast.packedGroup 6 0x1447db87071a9a00244208123203e2142003c0190002005c0128009002a0b34732800904aa000c2e48017046a001c00d801d0836109a00bc235002e0b6c00c8403059a003c00485bb004a001c04b80c7003e032412a82790036037c00e8426803f000c17c8505007e33c40214019802e0b3411a800f0012000c17c85051aca1c2c38786c30be225441d38025000e031c02a816f01060c7c0e8807919e1005e0048025002b0054011400f80120014007802500460b9400c400980060be400480170136004200bc2f912c20014043895e80130be4004800f10b6049c171400985f2141411a84ef09ea00a429e803107220b440ef86550d9600ac17f8f29063a0c644a887bf00f605c40b980948007000c00b800900e202843528027019200b400f803d053600bc11a8007012e031c10f80490b4204cc25b402f801e20d2016c003002e01c400480ad0d4a00640238ed50aca02bc0104003802e01c4352802705d2006400140178022030400b80110752278a00bc02f004e004400b84ed071221040918d770d3e19b43618395066a02d2013c03b00120bd40138035049a00dc2758005014e15ec77d817b052a3bf403b8e211f7a1bec31e865700ca05c40b98159098a078c31b8319005a0a2c75c81fb046e01042cb848f035605fc3128011075a17d201ac03b004e00d4008403b806e009c01d894b09d60a8c017403b806e0e6c0174037802e009e00980e7000a003c01280238096011a00bc1af0007008405280030022028417680350012093400b80230d46362c02282b880471aa40084017804600da008c011004e270400580710076268400480ad00da008c4de4011804e013c01d8005002e02dc01380db009e00ec0088005004e011c0258166802f004401389bf00b200140088027009e00ec00988471c62005c02b4059809e00ec0028027016d015e38085f10022009c451833311d5005e0b780170022009c0864017809e00ec01380db002d013e0088027073226fa008c00b00e200ec00480ad0021009e013804f000a015c37a8ce700b1015e2bc805680b312f405840278026009a02bcdef001d009e027800500760bfc013404f91d2015c4d082f71e8e1c1c6a689870a5a013c6b98840809f013c03689a105ee3d1c383852d0e121ab431f8593114209246d981a5137a004c7138845090a088c06586351365013e17b80571e8e261c4d080bf0716013c01d40578a1a261a027c7090e0e18fc6a686e11e9225c4450400181c60a94000804d807232d2004c009001601c400f88d680131a9400c80a50011008e09383c30b16093468280f305f6356c31e86890199007e052804d00e200f400f84050ac9007e01186a5003e337a026c0a50736013401e826b0ade16b470a89050b36145465b86fb1a55013601e839b0ad500f60528071009a257c05082ed0d4a00f405c803700320ba401f817b0c7a1b84484404d806e013c05c80a105da1a9401e8037000a011c03482e90dea05a401f403d806e003c01b803d009a013e03884eb013d013609382d9009d00f642c807112be00dc48485790a9900de4de8a0d007a00dc512403d93be01c44bc8a0d024e26f41d480630a32079405c403780e225e42cd851513be017c34f86a8801702040058147006e002c0ba86a50846016c21c814d0ac20f5480580e301c2175464f403780161a9405e842300b610e40a6856101b2022c1ea80990baa00f2001c127006a000a005c039019e1a940058e65006e01340688d1f084d0136352800b006e033c73280a10662047410f80dd081900de06786a50016399471a80a1009a0cc410f806b086200da026c0cf001639940698561028201ac0338f9d04be038c6f48c34808b00142b2403d81c6327a00ec0590105004e0098fd104aa0b9c030804501aa00740cc813b007a3e740c74045802604fc7e8401383d60b9c02b8093013a011402680850025013602b8045011a0132022c07d008a01bc173800500b901be01f8a0d07462492022c05700fa01cc03f89a111420a74474824905ee151c4d980bb00de07ac1738093011a0354061809101520114036407f80e601f42c382f916f2015c17380e301aa024404680c30b7603140f58093015227ac022c085071e011419580d680e701f42c3805705ce01cc2b98e190df61ab437e866d09ee16ec06280d5070a022407185a9090a01fc1d3839680e701f42c382c7113601cc46f407d81660b9c00280aa80af0b9c03880e500ae01f449280e70b2626f40758a0c80fb039c072857501c61bb407180e901ce039403e80ed074623a203ec495090a03bc48589fd04920c04280847900fa1c2462880a30c7e27ac146859f034a1204047834e81db161c075c50515d503a607380e50aea038c2c382f9038a12344d98e391405039e0388a3100e2149449440e581ce2284072803e81cf0b9c012801881cb01c446485870a0a2bac458407d8ab61584193401d85d20072025c0e5059a038c0f78235000e025c6be804b00e20be417a892900fa1c042f8832102c205745fc8d83183d03960f78235000e025c6be804b00e20b340718ca50632087c72486590cae19545d58c1f0c7e17b4673816500fa2564464892902ae28c2071c40919e200142bc849f0b1101166fb804480e3146c0384017802e0112049c0930089016e02d8044806700cc022407f80fe))) (q (ReplayFast.packedGroup 2 0x1c0d74013800e1492007c0071251002e0038a3080130c14003c00b0007000c2e48007060a0be40128074800f004c007800710b6003c003886d000601447db87090d1600246bd88548013001c028800f10da0a6c0018fb70e121ab431f8009101a19ac2ba8e27034a062c242847d10cd002600780070006) (q (ReplayFast.packedGroup 1 0x440008053000e22c400a802080030974000400b829a05040064007800e0be46fa800712de35844ef4007800e002c00780db002600560018032800f) (ReplayFast.packedGroup 0 0x2980030002001402380070066038c152804c800f002401c800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21929 : (runProg 6 (evenMask 217) (s21929,get4 s21929 0) p21929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h87 h91 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21929 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5073 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1100,(R (R Z5829 u109 109) u124 124),Z1100,Z1100⟩,⟨Z2241,(R Z7271 u64 64),Z2241,Z2241⟩,Z3373⟩,⟨⟨(R u65 Z208 65),(R Z5326 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1343,Z6122,Z1343,Z1343⟩,⟨Z2663,(R Z7640 u47 47),Z2663,Z2663⟩,Z3710⟩,⟨⟨(R u4 Z551 4),(R (R Z5479 u91 91) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1572 15),Z6497,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u117 Z2786 117),Z3879⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R Z6900 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 (R u42 Z2956 42) 57),(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5099 u91 91) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1164 87),(R Z5864 u126 126),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u112 (R u110 Z2483 110) 112),(R Z7369 u64 64),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,Z3493⟩,⟨⟨(R u4 Z340 4),(R (R Z5361 u102 102) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1413 32),(R Z6230 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2684,(R Z7696 u64 64),Z2684,Z2684⟩,Z3739⟩,⟨⟨(R u68 Z592 68),(R (R Z5504 u91 91) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6562,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R Z2880 u64 64),Z4166⟩,⟨⟨Z914,(R (R (R Z5685 u102 102) u109 109) u126 126),Z914,Z914⟩,⟨(R Z1998 u47 47),(R Z6958 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3060,(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5134 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1218 87),Z5978,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u112 Z2499 112),Z7461,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3579⟩,⟨⟨(R u68 Z379 68),(R Z5412 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R Z6338 u47 47),Z1476,Z1476⟩,⟨(R u53 Z2726 53),(R Z7781 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3799⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5536 u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6646,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u57 Z2916 57),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R Z5707 u102 102) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7035 u47 47) u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5180 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1299,Z6046,Z1299,Z1299⟩,⟨Z2585,(R Z7530 u64 64),Z2585,Z2585⟩,Z3637⟩,⟨⟨Z440,(R (R Z5448 u91 91) u102 102),Z440,Z440⟩,⟨Z1518,Z6442,Z1518,Z1518⟩,⟨(R u117 Z2748 117),(R Z7848 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3854⟩,⟨⟨(R u15 Z711 15),(R (R Z5564 u109 109) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1827 4),(R Z6730 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2938 121),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u53 Z1033 53),(R (R Z5751 u103 103) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2212 u47 47),Z7179,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3260,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5082,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R (R Z5833 u109 109) u126 126),Z1119,Z1119⟩,⟨(R u42 Z2258 42),(R Z7282 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3412⟩,⟨⟨Z228,(R Z5332 u109 109),Z228,Z228⟩,⟨Z1358,Z6150,Z1358,Z1358⟩,⟨Z2668,(R Z7657 u47 47),Z2668,Z2668⟩,Z3718⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1608 32),Z6513,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2817 53),Z3883⟩,⟨⟨Z885,(R (R Z5662 u102 102) u103 103),Z885,Z885⟩,⟨(R u53 Z1879 53),Z6910,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3001 57),(R (R Z4502 u102 102) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5104 u103 103),Z35,Z35⟩,⟨(R u87 Z1177 87),(R Z5868 u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u112 Z2487 112),(R (R Z7396 u47 47) u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3505⟩,⟨⟨(R u4 Z347 4),(R (R Z5371 u103 103) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6262,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2704,(R Z7711 u64 64),Z2704,Z2704⟩,Z3775⟩,⟨⟨(R u78 Z631 78),(R (R Z5508 u91 91) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1692 65),(R Z6590 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2898,(R Z4180 u124 124)⟩,⟨⟨(R Z938 u23 23),(R (R Z5695 u102 102) u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2033,(R Z6989 u47 47),Z2033,Z2033⟩,(R Z3074 u64 64),Z4600⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5139 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1239 57),Z5994,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7471 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨(R u1 Z395 1),(R Z5417 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1498,Z6354,Z1498,Z1498⟩,⟨(R u53 Z2732 53),(R Z7796 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩,⟨⟨(R u78 Z692 78),(R (R Z5540 u103 103) u126 126),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,(R u57 Z2921 57),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u68 Z999 68),(R (R Z5727 u103 103) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2131 u106 106) u109 109),Z7048,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3211,Z4674⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5186,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1310,Z6062,Z1310,Z1310⟩,⟨Z2608,(R Z7551 u64 64),Z2608,Z2608⟩,Z3671⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u78 Z1543 78),Z6450,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2754 53),Z3861⟩,⟨⟨(R u15 Z719 15),(R Z5574 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),(R Z6790 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2943 121),(R Z4367 u91 91)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5793 u109 109) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2221,Z7193,Z2221,Z2221⟩,(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5088 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5837 u109 109) u126 126),Z1126,Z1126⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7292 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3420⟩,⟨⟨(R u78 Z262 78),(R Z5337 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1366,Z6174,Z1366,Z1366⟩,⟨Z2674,(R Z7677 u64 64),Z2674,Z2674⟩,Z3724⟩,⟨⟨(R u4 Z566 4),(R Z5495 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1617 32),(R Z6529 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2834 117),(R Z3914 u91 91)⟩,⟨⟨Z890,(R Z5676 u102 102),Z890,Z890⟩,⟨Z1928,Z6923,Z1928,Z1928⟩,(R u57 Z3011 57),(R Z4512 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5111,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1182,(R (R Z5872 u124 124) u126 126),Z1182,Z1182⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7431 u47 47),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3547⟩,⟨⟨(R u68 Z361 68),(R (R Z5395 u109 109) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1452,Z6302,Z1452,Z1452⟩,⟨(R Z2716 u124 124),(R Z7724 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3782⟩,⟨⟨(R u78 Z680 78),(R Z5526 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u42 Z1720 42),Z6606,(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2905,(R Z4254 u91 91)⟩,⟨⟨(R Z967 u91 91),(R (R Z5699 u102 102) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2052 u48 48),(R Z7008 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5146 u103 103) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1251 57),Z6010,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R Z5423 u91 91) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1502 32),Z6394,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u117 Z2737 117),(R Z7824 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3829⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5554,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1813 u103 103),Z6682,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2929 57),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5731 u103 103) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u42 Z2151 42),Z7089,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z3235 u47 47) u64 64),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5192 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1326,Z6078,Z1326,Z1326⟩,⟨Z2623,(R Z7558 u47 47),Z2623,Z2623⟩,Z3680⟩,⟨⟨(R u15 Z505 15),(R (R Z5458 u91 91) u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6474,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u53 Z2758 53),Z3866⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5579 u126 126),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1848 68),(R Z6805 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2948 57),Z4386⟩,⟨⟨Z1081,(R Z5809 u126 126),Z1081,Z1081⟩,⟨Z2233,(R Z7226 u64 64),Z2233,Z2233⟩,Z3339,(R (R Z4723 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5094 u91 91) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1158 87),Z5859,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u112 Z2433 112),(R Z7340 u47 47),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3467⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5354 u102 102),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1400 32),Z6198,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2679,Z7688,Z2679,Z2679⟩,Z3733⟩,⟨⟨(R u68 Z581 68),(R Z5499 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6538,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 (R u87 Z2847 87) 117),(R Z4142 u102 102)⟩,⟨⟨Z901,(R (R Z5681 u102 102) u109 109),Z901,Z901⟩,⟨(R Z1949 u46 46),Z6940,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3015 57),(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5127 u102 102) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1202 32),Z5962,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z7443 u64 64),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3570⟩,⟨⟨(R u68 Z372 68),(R Z5405 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,Z6314,Z1470,Z1470⟩,⟨(R u53 Z2722 53),(R Z7740 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩,⟨⟨(R u78 Z684 78),(R (R Z5530 u102 102) u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1741,(R Z6626 u64 64),Z1741,Z1741⟩,Z2909,(R Z4303 u124 124)⟩,⟨⟨(R u4 Z978 4),(R (R Z5703 u102 102) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u112 Z2073 112),(R Z7026 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5169 u109 109) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),Z6030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2575,(R Z7500 u64 64),Z2575,Z2575⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R Z5430 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,Z6414,Z1509,Z1509⟩,⟨(R u117 Z2742 117),(R Z7834 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩,⟨⟨(R u15 Z706 15),(R Z5560 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),(R Z6710 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2933 121),(R Z4352 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R Z5746 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u42 Z2162 42) u46 46),Z7122,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,Z3247,Z4696⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5318 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1337,(R Z6098 u64 64),Z1337,Z1337⟩,⟨Z2659,(R Z7617 u64 64),Z2659,Z2659⟩,Z3690⟩,⟨⟨(R Z543 u91 91),(R (R Z5473 u91 91) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z6491 u64 64),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u53 Z2762 53),Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5584 u124 124) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z6840,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 (R u42 Z2952 42) 57),Z4418⟩,⟨⟨Z1088,(R Z5816 u126 126),Z1088,Z1088⟩,⟨Z2237,(R Z7247 u64 64),Z2237,Z2237⟩,Z3353,(R Z4729 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5074,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,(R (R Z5830 u109 109) u126 126),Z1113,Z1113⟩,⟨Z2242,(R Z7275 u47 47),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u65 Z212 65),(R Z5328 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1346,Z6126,Z1346,Z1346⟩,⟨Z2665,(R Z7642 u64 64),Z2665,Z2665⟩,Z3712⟩,⟨⟨(R u4 Z554 4),(R (R Z5482 u91 91) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u87 Z1594 87),Z6498,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u53 Z2807 53),Z3880⟩,⟨⟨Z859,(R (R Z5659 u102 102) u103 103),Z859,Z859⟩,⟨(R u68 Z1864 68),Z6901,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2981 121),(R Z4493 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5100 u91 91) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1165 87),Z5865,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z7382 u64 64),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3495⟩,⟨⟨(R u4 Z341 4),(R Z5362 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1418,Z6234,Z1418,Z1418⟩,⟨Z2689,(R Z7702 u47 47),Z2689,Z2689⟩,Z3741⟩,⟨⟨Z599,(R Z5505 u91 91),Z599,Z599⟩,⟨Z1659,(R Z6566 u64 64),Z1659,Z1659⟩,(R Z2881 u64 64),Z4170⟩,⟨⟨Z915,(R (R Z5686 u102 102) u109 109),Z915,Z915⟩,⟨(R Z2001 u47 47),(R Z6970 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3068,(R (R Z4548 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5135 u102 102) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1224,Z5982,Z1224,Z1224⟩,⟨(R u112 Z2500 112),Z7462,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3581⟩,⟨⟨Z387,(R Z5413 u126 126),Z387,Z387⟩,⟨Z1495,Z6342,Z1495,Z1495⟩,⟨(R u53 Z2728 53),Z7782,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3800⟩,⟨⟨(R u78 Z689 78),(R Z5537 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,(R Z6652 u64 64),Z1765,Z1765⟩,(R u57 Z2917 57),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u4 Z987 4),(R (R Z5717 u103 103) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2095 57),(R Z7036 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3182 u46 46) u64 64),(R Z4645 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5181 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1300,Z6050,Z1300,Z1300⟩,⟨Z2602,(R Z7538 u64 64),Z2602,Z2602⟩,Z3641⟩,⟨⟨(R u42 Z456 42),(R (R Z5449 u91 91) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1531,(R Z6446 u64 64),Z1531,Z1531⟩,⟨(R u117 Z2751 117),(R (R Z7852 u47 47) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3858⟩,⟨⟨(R u15 Z713 15),(R Z5565 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1828 4),Z6734,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2939 121),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5752 u103 103) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2215 u47 47),(R Z7185 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3261,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1123,(R Z5834 u109 109),Z1123,Z1123⟩,⟨(R Z2267 u48 48),(R Z7286 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3413⟩,⟨⟨(R Z249 u14 14),Z5334,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1362,(R Z6158 u47 47),Z1362,Z1362⟩,⟨Z2669,(R Z7659 u64 64),Z2669,Z2669⟩,Z3719⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1609 32),Z6514,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2818 53),Z3884⟩,⟨⟨Z887,(R (R Z5672 u102 102) u109 109),Z887,Z887⟩,⟨(R u53 Z1885 53),(R Z6914 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3002 57),(R (R Z4504 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5106,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1178 87),(R (R Z5869 u124 124) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u112 Z2488 112),(R Z7397 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3521⟩,⟨⟨(R u4 Z351 4),(R Z5392 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6274,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2713 u124 124),(R Z7715 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3776⟩,⟨⟨(R u78 Z633 78),(R (R Z5521 u102 102) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),Z6594,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2900,(R Z4182 u126 126)⟩,⟨⟨(R Z940 u23 23),(R (R Z5696 u102 102) u126 126),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2034,(R Z6991 u64 64),Z2034,Z2034⟩,(R Z3075 u64 64),Z4604⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5140 u103 103) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7473 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R (R Z5419 u91 91) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z6358,Z1499,Z1499⟩,⟨(R u53 Z2734 53),(R Z7807 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3826⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5541 u103 103),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1788,(R Z6669 u64 64),Z1788,Z1788⟩,(R u57 Z2922 57),(R Z4334 u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5728 u103 103) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z2138 42),Z7071,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R (R Z3232 u47 47) u64 64),Z4676⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5188 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1311,Z6066,Z1311,Z1311⟩,⟨Z2609,Z7552,Z2609,Z2609⟩,Z3674⟩,⟨⟨(R Z490 u106 106),(R (R Z5453 u91 91) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6453,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u53 Z2755 53),Z3862⟩,⟨⟨(R u15 Z722 15),(R Z5575 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1836 4),Z6798,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2945 121),(R Z4368 u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5794 u109 109) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2222,Z7197,Z2222,Z2222⟩,Z3317,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5090 u91 91) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z5854 u124 124),Z1127,Z1127⟩,⟨(R (R Z2319 u46 46) u47 47),Z7298,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3422⟩,⟨⟨(R u78 Z268 78),(R Z5338 u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1394,Z6182,Z1394,Z1394⟩,⟨Z2675,(R Z7681 u64 64),Z2675,Z2675⟩,Z3726⟩,⟨⟨(R u68 Z574 68),(R (R Z5496 u91 91) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1618 32),(R Z6530 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 (R u87 Z2836 87) 117),Z4126⟩,⟨⟨Z895,(R (R Z5677 u102 102) u124 124),Z895,Z895⟩,⟨Z1937,(R Z6929 u47 47),Z1937,Z1937⟩,(R u57 Z3012 57),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5112 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1196 32),Z5923,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z7433 u64 64),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3550⟩,⟨⟨(R u68 Z365 68),(R Z5396 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1455,Z6305,Z1455,Z1455⟩,⟨(R Z2717 u124 124),(R Z7726 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3783⟩,⟨⟨(R u78 Z681 78),(R Z5527 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u42 Z1726 42),Z6610,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2906,(R Z4282 u109 109)⟩,⟨⟨Z970,(R (R Z5700 u102 102) u126 126),Z970,Z970⟩,⟨Z2053,(R Z7015 u64 64),Z2053,Z2053⟩,(R u57 (R u53 Z3116 53) 57),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5159,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1253 57),(R Z6018 u47 47),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R Z5427 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1504 32),(R Z6398 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z2738 117),(R Z7826 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3830⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z5555,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1814 u103 103),(R Z6685 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2930 121),(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R u68 Z1010 68),(R Z5738 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z7092 u47 47),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R Z3237 u47 47),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5313 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,Z6082,Z1328,Z1328⟩,⟨Z2634,(R Z7566 u64 64),Z2634,Z2634⟩,Z3683⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1557 32),Z6486,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2759 53),Z3868⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5581 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1851 68),(R Z6828 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 (R u42 Z2949 42) 57),(R Z4390 u109 109)⟩,⟨⟨Z1082,(R Z5812 u126 126),Z1082,Z1082⟩,⟨Z2234,(R Z7235 u47 47),Z2234,Z2234⟩,Z3341,(R (R Z4724 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5096 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1160 87),(R (R Z5860 u124 124) u126 126),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R Z7342 u64 64),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,Z3488⟩,⟨⟨Z334,(R (R Z5355 u102 102) u109 109),Z334,Z334⟩,⟨(R u32 Z1401 32),Z6202,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2680,Z7689,Z2680,Z2680⟩,Z3735⟩,⟨⟨(R u68 Z586 68),(R (R Z5500 u91 91) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6546,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2859,(R Z4146 u103 103)⟩,⟨⟨Z908,(R (R Z5682 u102 102) u109 109),Z908,Z908⟩,⟨(R Z1950 u46 46),(R Z6943 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z3036 121),(R Z4538 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5129 u102 102),Z88,Z88⟩,⟨(R Z1205 u23 23),Z5966,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z7450 u47 47),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3572⟩,⟨⟨(R u68 Z373 68),(R Z5406 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1471,Z6318,Z1471,Z1471⟩,⟨(R u53 Z2723 53),(R Z7756 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3789⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5531 u102 102),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6630,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2910,(R Z4306 u126 126)⟩,⟨⟨(R u4 Z980 4),(R Z5704 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u112 Z2076 112),(R Z7028 u47 47),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4640 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5170 u109 109) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1280 121),Z6034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2576,Z7502,Z2576,Z2576⟩,Z3619⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5443 u91 91) u102 102) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1511 32),Z6418,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u117 Z2744 117),(R (R Z7841 u47 47) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩,⟨⟨(R u15 Z707 15),(R Z5561 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,(R Z6712 u64 64),Z1818,Z1818⟩,(R u121 Z2934 121),(R Z4354 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5747 u103 103) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2189,(R Z7127 u64 64),Z2189,Z2189⟩,Z3256,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5319 u91 91) u109 109),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1338,(R Z6100 u64 64),Z1338,Z1338⟩,⟨Z2660,(R Z7622 u64 64),Z2660,Z2660⟩,Z3691⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5475 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),Z6493,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2763 53),Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5585 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),(R Z6847 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2953 57),(R (R Z4472 u102 102) u103 103)⟩,⟨⟨Z1090,(R (R Z5825 u109 109) u124 124),Z1090,Z1090⟩,⟨Z2238,(R Z7254 u47 47),Z2238,Z2238⟩,Z3355,(R Z4730 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5076 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R Z5831 u109 109),Z1114,Z1114⟩,⟨(R u42 Z2245 42),(R Z7277 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3376⟩,⟨⟨(R u65 Z214 65),(R Z5329 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1349,Z6130,Z1349,Z1349⟩,⟨Z2666,(R Z7651 u64 64),Z2666,Z2666⟩,Z3713⟩,⟨⟨(R u4 Z555 4),(R (R Z5483 u91 91) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6501,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u53 Z2808 53),Z3881⟩,⟨⟨Z864,(R (R (R Z5660 u102 102) u103 103) u124 124),Z864,Z864⟩,⟨Z1871,Z6902,Z1871,Z1871⟩,Z2999,(R Z4496 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5101 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1169 87),(R (R Z5866 u124 124) u126 126),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u112 Z2485 112),(R Z7387 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3498⟩,⟨⟨(R u4 Z345 4),(R (R Z5365 u103 103) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6249,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2691,(R Z7704 u64 64),Z2691,Z2691⟩,Z3756⟩,⟨⟨(R u15 Z613 15),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u1 Z1663 1),Z6570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2883 u64 64),Z4174⟩,⟨⟨Z917,(R Z5693 u102 102),Z917,Z917⟩,⟨(R Z2003 u47 47),(R Z6979 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3072,(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5136 u102 102) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1234 u96 96),Z5985,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2505 112),(R Z7467 u64 64),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3585⟩,⟨⟨(R u1 Z389 1),(R (R Z5415 u124 124) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R Z6346 u64 64),Z1496,Z1496⟩,⟨(R u53 Z2729 53),(R Z7786 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u78 Z690 78),(R Z5538 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1771,Z6654,Z1771,Z1771⟩,(R u57 Z2918 57),(R (R Z4324 u91 91) u102 102)⟩,⟨⟨(R u4 Z989 4),(R Z5719 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2123 121),Z7038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3183 u46 46),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5182,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨Z2606,(R Z7543 u47 47),Z2606,Z2606⟩,Z3644⟩,⟨⟨(R Z461 u14 14),(R (R Z5450 u91 91) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u78 Z1532 78),(R Z6448 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2752 117),Z3859⟩,⟨⟨(R u15 Z716 15),Z5572,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),Z6737,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2940 121),(R Z4365 u91 91)⟩,⟨⟨(R Z1044 u23 23),(R Z5790 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2216,(R Z7187 u64 64),Z2216,Z2216⟩,Z3263,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5086 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1124,Z1124⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7290 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3415⟩,⟨⟨(R Z250 u14 14),Z5335,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1363,Z6162,Z1363,Z1363⟩,⟨Z2671,(R Z7666 u64 64),Z2671,Z2671⟩,Z3721⟩,⟨⟨(R u4 Z563 4),(R (R Z5487 u91 91) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1611 32),(R Z6521 u47 47),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2820 53),Z3885⟩,⟨⟨Z888,(R Z5674 u102 102),Z888,Z888⟩,⟨(R u53 Z1891 53),(R Z6916 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z3003 57),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5107 u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5870 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u112 Z2489 112),Z7412,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3527⟩,⟨⟨(R u4 Z352 4),(R Z5393 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6294,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2714 u124 124),(R Z7717 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3778⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5523 u102 102),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z6598 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2903,(R Z4184 u126 126)⟩,⟨⟨(R Z942 u23 23),(R Z5697 u102 102),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2042,(R Z6998 u47 47),Z2042,Z2042⟩,(R Z3077 u64 64),Z4608⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5142 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1248 57),Z6002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7476 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3594⟩,⟨⟨(R u1 Z404 1),(R (R Z5420 u91 91) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨(R u53 Z2735 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3827⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5551 u109 109),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,(R u57 Z2927 57),(R Z4336 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5729 u103 103) u109 109) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u42 Z2140 42),Z7077,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R Z3233 u64 64),Z4678⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5190 u124 124) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1316,Z6070,Z1316,Z1316⟩,⟨Z2611,(R Z7554 u47 47),Z2611,Z2611⟩,Z3675⟩,⟨⟨Z493,(R (R Z5455 u91 91) u103 103),Z493,Z493⟩,⟨Z1553,Z6454,Z1553,Z1553⟩,(R u53 Z2756 53),Z3863⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5576,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1837 4),Z6801,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2946,(R Z4374 u102 102)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z5795 u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2224,(R Z7199 u47 47),Z2224,Z2224⟩,Z3331,(R (R Z4721 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5091 u91 91) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z5856,Z1128,Z1128⟩,⟨(R Z2320 u46 46),(R Z7304 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3424⟩,⟨⟨(R Z277 u102 102),Z5339,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u32 Z1395 32),Z6189,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2677,(R (R Z7686 u47 47) u64 64),Z2677,Z2677⟩,Z3729⟩,⟨⟨(R u68 Z577 68),(R (R Z5497 u91 91) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1620 32),(R Z6531 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2843 117),(R Z4130 u91 91)⟩,⟨⟨Z897,(R (R Z5678 u102 102) u126 126),Z897,Z897⟩,⟨(R Z1945 u46 46),(R Z6931 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3013 57),(R (R Z4524 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5113 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1197 32),Z5954,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7441 u47 47),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3564⟩,⟨⟨(R u68 Z366 68),Z5403,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1464,Z6306,Z1464,Z1464⟩,⟨(R Z2718 u124 124),(R (R Z7731 u47 47) u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3784⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5528 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u42 Z1729 42),(R Z6618 u47 47),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2907,(R Z4284 u109 109)⟩,⟨⟨(R u4 Z973 4),(R Z5701 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2055 u48 48),(R Z7019 u47 47),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 (R u53 Z3122 53) 57),Z4620⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5163 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z6022,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7487 u47 47) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R Z5428 u91 91) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1505,Z6406,Z1505,Z1505⟩,⟨(R u117 Z2740 117),(R (R Z7831 u47 47) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5556 u124 124),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1815,(R Z6686 u64 64),Z1815,Z1815⟩,(R u121 Z2931 121),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5740 u103 103) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z7117 u64 64),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,Z3244,Z4690⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5315 u91 91) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1335,(R Z6090 u47 47),Z1335,Z1335⟩,⟨Z2635,(R Z7577 u64 64),Z2635,Z2635⟩,Z3684⟩,⟨⟨Z517,(R (R (R Z5462 u91 91) u103 103) u126 126),Z517,Z517⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z6489 u64 64),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u53 Z2760 53),Z3873⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5582 u126 126),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u68 Z1853 68),Z6831,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2950 57),(R Z4410 u124 124)⟩,⟨⟨Z1084,(R (R Z5814 u124 124) u126 126),Z1084,Z1084⟩,⟨Z2235,(R Z7237 u64 64),Z2235,Z2235⟩,Z3351,(R Z4726 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5097 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1161 87),(R Z5861 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z7350 u47 47),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3489⟩,⟨⟨(R u4 Z335 4),(R Z5359 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1407 32),(R Z6222 u47 47),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2681,Z7692,Z2681,Z2681⟩,Z3737⟩,⟨⟨(R u68 Z587 68),(R (R Z5501 u91 91) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6550,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2866,(R Z4148 u103 103)⟩,⟨⟨Z911,(R (R Z5683 u102 102) u109 109),Z911,Z911⟩,⟨Z1981,(R Z6945 u64 64),Z1981,Z1981⟩,(R u121 Z3037 121),(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5130 u102 102) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1212 87),Z5970,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u112 Z2497 112),(R Z7452 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3574⟩,⟨⟨(R u68 Z377 68),Z5408,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,Z6326,Z1472,Z1472⟩,⟨(R u53 Z2724 53),(R (R Z7767 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3791⟩,⟨⟨(R u78 Z686 78),(R Z5533 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1762 u106 106),Z6634,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2911,Z4310⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5705 u102 102) u124 124) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z7030 u64 64),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4641 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5171 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1288,Z6038,Z1288,Z1288⟩,⟨Z2581,(R Z7511 u64 64),Z2581,Z2581⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R (R Z5445 u91 91) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1513 32),Z6426,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2745 117),(R Z7842 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3840⟩,⟨⟨(R u15 Z708 15),(R Z5562 u109 109),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1822 4),Z6716,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2936 121),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z1023,(R (R Z5748 u103 103) u126 126),Z1023,Z1023⟩,⟨Z2198,(R Z7144 u64 64),Z2198,Z2198⟩,Z3258,(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5324 u91 91) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1339,Z6110,Z1339,Z1339⟩,⟨Z2661,(R Z7626 u64 64),Z2661,Z2661⟩,Z3692⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5476 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1566,Z6494,Z1566,Z1566⟩,(R u117 Z2780 117),Z3877⟩,⟨⟨(R u65 Z840 65),(R Z5586 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R Z6855 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 (R u42 Z2954 42) 57),(R Z4480 u102 102)⟩,⟨⟨Z1093,(R (R Z5826 u109 109) u126 126),Z1093,Z1093⟩,⟨Z2239,(R Z7256 u64 64),Z2239,Z2239⟩,Z3357,(R Z4731 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5080 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,(R (R Z5832 u109 109) u124 124),Z1116,Z1116⟩,⟨(R u42 Z2256 42),(R Z7280 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3380⟩,⟨⟨Z225,Z5331,Z225,Z225⟩,⟨Z1350,Z6138,Z1350,Z1350⟩,⟨Z2667,Z7655,Z2667,Z2667⟩,Z3716⟩,⟨⟨(R u4 Z557 4),(R (R Z5484 u91 91) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1607 32),Z6502,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2809 53),Z3882⟩,⟨⟨Z882,(R (R (R Z5661 u102 102) u103 103) u126 126),Z882,Z882⟩,⟨(R u53 Z1874 53),Z6908,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3000 57),(R Z4498 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5103 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1172 87),(R Z5867 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u112 Z2486 112),(R Z7391 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3500⟩,⟨⟨(R u4 Z346 4),(R (R Z5370 u103 103) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6254,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2693,Z7707,Z2693,Z2693⟩,Z3763⟩,⟨⟨(R u15 Z615 15),(R (R Z5507 u91 91) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),Z6578,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2892,(R Z4178 u124 124)⟩,⟨⟨Z926,(R Z5694 u102 102),Z926,Z926⟩,⟨Z2030,(R Z6981 u64 64),Z2030,Z2030⟩,(R Z3073 u64 64),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5137 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨Z2507,Z7468,Z2507,Z2507⟩,Z3589⟩,⟨⟨(R u1 Z392 1),(R Z5416 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,Z6350,Z1497,Z1497⟩,⟨(R u53 Z2731 53),(R (R Z7795 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3806⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5539 u103 103) u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1777,(R Z6662 u47 47),Z1777,Z1777⟩,(R u57 Z2920 57),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u4 Z990 4),(R (R Z5722 u103 103) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2125 121),Z7042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3184 u46 46) u64 64),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5185 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1305,Z6058,Z1305,Z1305⟩,⟨Z2607,(R Z7545 u64 64),Z2607,Z2607⟩,Z3651⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u78 Z1534 78),Z6449,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2753,Z3860⟩,⟨⟨(R u15 Z717 15),Z5573,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),Z6787,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2942 121),(R Z4366 u91 91)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5792 u109 109),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2220,Z7191,Z2220,Z2220⟩,(R u112 Z3298 112),(R Z4715 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5087,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R (R Z5836 u109 109) u124 124),Z1125,Z1125⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7291 u47 47) u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3417⟩,⟨⟨(R Z254 u14 14),Z5336,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1364,(R Z6166 u64 64),Z1364,Z1364⟩,⟨Z2672,(R Z7672 u64 64),Z2672,Z2672⟩,Z3722⟩,⟨⟨(R u4 Z564 4),(R Z5494 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1612 32),Z6526,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2833 117),Z3886⟩,⟨⟨Z889,(R Z5675 u102 102),Z889,Z889⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),Z6917,(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,(R u57 Z3010 57),(R (R Z4508 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5109,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1181 87),(R Z5871 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 Z2490 112),Z7421,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3531⟩,⟨⟨(R u4 Z353 4),(R (R Z5394 u109 109) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨Z2715,(R Z7722 u64 64),Z2715,Z2715⟩,Z3780⟩,⟨⟨(R u78 Z679 78),(R (R Z5524 u102 102) u109 109),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,Z2904,Z4188⟩,⟨⟨(R u87 Z950 87),(R Z5698 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2046,(R Z7000 u64 64),Z2046,Z2046⟩,(R Z3078 u64 64),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5145 u103 103) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1250 57),Z6006,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7478 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R Z5422 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1501 32),Z6370,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u53 Z2736 53),(R Z7822 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3828⟩,⟨⟨(R u78 Z695 78),Z5553,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1805,(R Z6678 u47 47),Z1805,Z1805⟩,(R u57 Z2928 57),(R (R Z4337 u91 91) u109 109)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u42 Z2145 42),(R Z7079 u47 47),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R (R Z3234 u47 47) u64 64),Z4680⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5191 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1325,Z6074,Z1325,Z1325⟩,⟨Z2613,(R Z7556 u64 64),Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u15 Z500 15),(R (R (R Z5456 u91 91) u103 103) u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u32 Z1554 32),Z6462,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2757 53),Z3864⟩,⟨⟨Z758,Z5577,Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z6803 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2947 57),(R Z4380 u103 103)⟩,⟨⟨Z1076,(R Z5805 u126 126),Z1076,Z1076⟩,⟨Z2230,(R Z7201 u64 64),Z2230,Z2230⟩,Z3337,(R (R Z4722 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5093 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1157 87),(R Z5858 u126 126),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2321 u47 47),(R Z7306 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3427⟩,⟨⟨(R u15 Z290 15),(R (R Z5352 u102 102) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1398,Z6194,Z1398,Z1398⟩,⟨Z2678,(R Z7687 u64 64),Z2678,Z2678⟩,Z3732⟩,⟨⟨(R u68 Z580 68),(R Z5498 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1623 32),Z6534,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 (R u87 Z2845 87) 117),Z4134⟩,⟨⟨Z899,(R Z5679 u102 102),Z899,Z899⟩,⟨(R Z1948 u46 46),Z6937,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3014 57),(R Z4533 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5114,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1200 32),Z5958,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 (R u110 Z2494 110) 112),Z7442,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3566⟩,⟨⟨(R u68 Z367 68),Z5404,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1469,Z6310,Z1469,Z1469⟩,⟨(R u53 Z2721 53),Z7736,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R u78 Z683 78),(R (R Z5529 u102 102) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1735,Z6622,Z1735,Z1735⟩,Z2908,Z4298⟩,⟨⟨(R u4 Z976 4),(R (R Z5702 u102 102) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2056 u48 48),(R Z7021 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5166 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R Z6026 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2560,(R Z7488 u64 64),Z2560,Z2560⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R Z5429 u91 91) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1507,Z6410,Z1507,Z1507⟩,⟨(R u117 Z2741 117),(R Z7832 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3835⟩,⟨⟨(R u78 Z699 78),(R Z5557 u126 126),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1816 u103 103),(R (R Z6706 u47 47) u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u121 Z2932 121),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5742 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u42 Z2161 42) u46 46),Z7120,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,Z3246,Z4692⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5316 u91 91) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1336,Z6094,Z1336,Z1336⟩,⟨Z2649,(R Z7604 u64 64),Z2649,Z2649⟩,Z3686⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5463 u91 91) u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1560 32),(R Z6490 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2761 53),Z3874⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5583,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u68 Z1854 68),(R Z6836 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2951 57),(R Z4414 u126 126)⟩,⟨⟨Z1087,(R Z5815 u124 124),Z1087,Z1087⟩,⟨Z2236,(R Z7245 u47 47),Z2236,Z2236⟩,Z3352,(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5098 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1163 87),(R Z5862 u126 126),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z7352 u64 64),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3491⟩,⟨⟨(R u4 Z339 4),(R (R Z5360 u102 102) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1412 32),Z6226,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2683,(R Z7694 u47 47),Z2683,Z2683⟩,Z3738⟩,⟨⟨(R u68 Z589 68),(R Z5502 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6558 u47 47),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2878,Z4154⟩,⟨⟨Z913,(R (R (R Z5684 u102 102) u109 109) u124 124),Z913,Z913⟩,⟨Z1984,(R Z6956 u47 47),Z1984,Z1984⟩,(R u121 Z3039 121),(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5132 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1215 87),Z5974,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u112 Z2498 112),(R Z7460 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3575⟩,⟨⟨(R u68 Z378 68),(R Z5409 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,Z6330,Z1473,Z1473⟩,⟨(R u53 Z2725 53),(R Z7775 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3797⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5534 u103 103) u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6642 u47 47),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2914 57),Z4312⟩,⟨⟨(R u4 Z984 4),(R (R Z5706 u102 102) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7034 u47 47),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R Z3180 u64 64),(R (R Z4643 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5178,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1296,Z6042,Z1296,Z1296⟩,⟨Z2582,(R Z7521 u64 64),Z2582,Z2582⟩,Z3632⟩,⟨⟨Z436,(R (R (R Z5446 u91 91) u102 102) u109 109),Z436,Z436⟩,⟨(R u32 Z1515 32),Z6430,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u117 Z2747 117),(R (R Z7847 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3841⟩,⟨⟨(R u15 Z710 15),(R (R Z5563 u109 109) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),Z6725,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2937 121),(R (R Z4359 u91 91) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2210 u47 47),Z7173,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3259,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5325 u91 91) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1340,Z6114,Z1340,Z1340⟩,⟨Z2662,(R (R Z7631 u47 47) u64 64),Z2662,Z2662⟩,Z3707⟩,⟨⟨(R u4 Z548 4),(R (R Z5478 u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u15 Z1569 15),Z6495,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2783 117),Z3878⟩,⟨⟨(R u65 Z845 65),(R (R Z5654 u102 102) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z6873 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2955 57),(R (R Z4484 u102 102) u109 109)⟩,⟨⟨Z1098,(R Z5827 u109 109),Z1098,Z1098⟩,⟨Z2240,(R Z7264 u64 64),Z2240,Z2240⟩,Z3359,(R Z4732 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21929 ok21929)
