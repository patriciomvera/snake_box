import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s26042 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 927837185984872494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 954876378217087054) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 7010483405318030360596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 125353251864630) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 837768490630168628) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 123152819290202) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 140749837615126) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 126450683035653) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 102260621656118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 972895731106496662) (lf 17181376635) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 7969840204539308245024) (lf 3162371) (lf 3162371))) (node (node (lf 172045) (lf 1144001175226859550) (lf 172045) (lf 172045)) (node (lf 139650795946142) (lf 8486457139288823463994) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658228184424664186910) (lf 6124985643284297842702) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3227973) (lf 104465953439806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 9371783754641110941742) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 927853687049044106) (lf 1008919574282502222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 1153018271562596372) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 102263507779642) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 8412553066105004310580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 1035951067651424352) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 1153009475872096282) (lf 2007221) (lf 2007221))) (node (node (lf 963857191810515078) (lf 1144037459580928096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559979) (lf 116555749425206) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297449857048) (lf 6936642381429482881036) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162383) (lf 1153030366995988512) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915351) (lf 8412634118803669221406) (lf 52228882915351) (lf 52228882915351)) (node (lf 13624729795) (lf 1144016568389943354) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 7010456380421731205134) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342673) (lf 1153035866433257532) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1144001175697211422) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 9371873826633658515502) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 116555749474388) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 1153029266679037972) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 113258623877198) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 7896161325630509187124) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 1022435872601735188) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 1153024869035114522) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 139646433427461) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1035951066443415606) (lf 12685107381) (lf 12685107381)) (node (lf 6510305365) (lf 1153006176397639692) (lf 6510305365) (lf 6510305365)) (node (lf 3178789) (lf 1153018272770555942) (lf 3178789) (lf 3178789))) (node (node (lf 105014166282391) (lf 963857187716382750) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670172895966150788) (lf 927853679464792140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 1153040265150922822) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 837768495663366196) (lf 1384581) (lf 1384581)) (node (lf 12685025451) (lf 95665028546606) (lf 12685025451) (lf 12685025451)) (node (lf 8781587041621250719886) (lf 1144030862041350228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 693636812295585814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570224147) (lf 116557158940756) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 98963563429940) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 101166881726512) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089087) (lf 6936768493214165762080) (lf 2089087) (lf 2089087))) (node (node (lf 102264984453258) (lf 7822230222052832739358) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 8412634134196832010298) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 855785093665898508) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506487) (lf 1153024870511509552) (lf 3506487) (lf 3506487))) (node (node (lf 6509830175) (lf 9371954882630858309662) (lf 6509830175) (lf 6509830175)) (node (lf 8486466157489772093574) (lf 112157702963276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 6936651393026784149524) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 95665565122606) (lf 15369281699) (lf 15369281699)) (node (lf 15638077641) (lf 8265105228598277226574) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 720657310548230164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 139646903238710) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1008905279020384308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1008921229322191048) (lf 125352379449434) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 936831192174034966) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813060) (lf 9060614234) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416614568) (lf 102262098051126) (lf 12416614568) (lf 12416614568)) (node (lf 1108003719927611542) (lf 1044959922079203408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 7674701306558673305632) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454295) (lf 7896044219945569435678) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094042145) (lf 963872580879171642) (lf 4094042145) (lf 4094042145)) (node (lf 6510338137) (lf 7674512145478718750734) (lf 6510338137) (lf 6510338137)) (node (lf 3162439) (lf 1044942878038360132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 837756401035460638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 918829987535618094) (lf 2751782949) (lf 2751782949)) (node (lf 5436448781) (lf 1144027563506401358) (lf 5436448781) (lf 5436448781)) (node (lf 1958059) (lf 891813891221798932) (lf 1958059) (lf 1958059))) (node (node (lf 7600770206283894702214) (lf 102263642062906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 9371783757939645825076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1144039658134306916) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 828759098794573850) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 125353252028516) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 1008923970718318646) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509769) (lf 8559955859918876213260) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326223) (lf 1153035864554209312) (lf 3326223) (lf 3326223))) (node (node (lf 34636696838159) (lf 7896134291938117009438) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 1008908579166224442) (lf 1613893) (lf 1613893)) (node (lf 140752589553824) (lf 1153006176531857422) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359063) (lf 7674728344649111994430) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 954858784151683077) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8486457132691753697326) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 8486511196778003169364) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 1153035863748902932) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 1035941170838618117) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 8486457135990288580660) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 101165405331482) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693419988264583256) (lf 8560226083593100328986) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6107160603) (lf 7527055295275178770462) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 125351842578486) (lf 4228341815) (lf 4228341815)) (node (lf 745557) (lf 7010483400919983849484) (lf 745557) (lf 745557)) (node (lf 3309863) (lf 1153024869840420902) (lf 3309863) (lf 3309863))) (node (node (lf 105014032031887) (lf 963857189729648670) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687948871) (lf 7896161338824648720460) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 140749837549582) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211615) (lf 1044949469739335760) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1646737) (lf 1026919680013271092) (lf 1646737) (lf 1646737)) (node (lf 12685025445) (lf 1008901981559586862) (lf 12685025445) (lf 12685025445)) (node (lf 1712209) (lf 1144031961552732246) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 828750302432985110) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 1144030862511161428) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1008905280094470196) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 104465953480766) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 792721501656055840) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 270363) (lf 8412526032412612132894) (lf 270363) (lf 270363)) (node (lf 34638307647519) (lf 9371864826031473524794) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701855) (lf 101164465766412) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440955) (lf 1153035865627951152) (lf 3440955) (lf 3440955))) (node (node (lf 123705863954585) (lf 86869472575518) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973286983) (lf 1008918474234003532) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 6493947549655459119124) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7822257252446690033710) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1008919572671840334) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 7231862348601457147924) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 963872583764852794) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 98964100005940) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322158224) (lf 1144040757645852762) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131109) (lf 1153049058022850582) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517438318590189256710) (lf 139646433181701) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 112156226453558) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 828740406157099020) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 18144022421519) (lf 8486340030305348829214) (lf 18144022421519) (lf 18144022421519)) (node (lf 175926021586976) (lf 963872582355566650) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332690018337) (lf 828744804337893390) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 140751448506448) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 954849991481524254) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 918829989548884014) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 8412679184486756958292) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857051963562) (lf 1044936278552674324) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 112159112249420) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 918833288083767348) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 139646433427568) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 855785094605422618) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 126452763590758) (lf 10268893333) (lf 10268893333)) (node (lf 846779546229620890) (lf 1144031961552699446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008925627905638600) (lf 7969669056758351577100) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211543) (lf 140748226543648) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 927828392710619166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747289283) (lf 9371972912422530613306) (lf 117111747289283) (lf 117111747289283)) (node (lf 827491) (lf 7305631307199385174030) (lf 827491) (lf 827491)) (node (lf 3211609) (lf 8560262132181328658494) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598041) (lf 95666437832750) (lf 598041) (lf 598041)) (node (lf 1433771) (lf 963865983809404974) (lf 1433771) (lf 1433771)) (node (lf 114912858300559) (lf 8486529211176512684116) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 1153049057888632852) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1144027563976278094) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 963869282344288308) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 1022413883174158368) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1007707) (lf 140747823890458) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 8264925058224903012382) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 8053981238) (lf 4228309039) (lf 4228309039)) (node (lf 794701) (lf 1153009474932572172) (lf 794701) (lf 794701)) (node (lf 3391797) (lf 1153040263003439142) (lf 3391797) (lf 3391797))) (node (node (lf 855771900802187414) (lf 1035914782559649822) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 118211393167559) (lf 8486457149184428113996) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003056068993060733092) (lf 1153030365788028942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342687) (lf 1153049062452035672) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7379454317793767374980) (lf 98964099989509) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103365905563812) (lf 1026916380605972526) (lf 103365905563812) (lf 103365905563812)) (node (lf 62128917192783) (lf 1008923972329013334) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 720658410059857942) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1026938371710943318) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1035926877858742324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 118759604641880) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358887615) (lf 855785095008075808) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 499739) (lf 837756396002263070) (lf 499739) (lf 499739)) (node (lf 105015911243935) (lf 8265069188806141919290) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364451407) (lf 846753702068322316) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 855787295641944124) (lf 3350935) (lf 3350935))) (node (node (lf 123156108132496) (lf 7822230230848925761582) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047028805) (lf 1035940072535146572) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 7674539170375017906196) (lf 66527500755045) (lf 66527500755045)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 8412553062806469427246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1144027563506221134) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 6936768486617095995412) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 1008908580172857402) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 7822257255745224917044) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 7010483408616565243930) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 1035951066443415557) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 1008919572671742006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 5903624713299868942348) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 1153029267484344352) (lf 3293449) (lf 3293449))) (node (node (lf 52229017165839) (lf 7600977379558972555294) (lf 52229017165839) (lf 52229017165839)) (node (lf 5570601027) (lf 1026922976333479994) (lf 5570601027) (lf 5570601027)) (node (lf 6510223393) (lf 1153003977508569102) (lf 6510223393) (lf 6510223393)) (node (lf 3539279) (lf 140753059119208) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1351813) (lf 1035914784774340638) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 927837186790375470) (lf 15637749927) (lf 15637749927)) (node (lf 112713499443340) (lf 9371909876321398472788) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211047) (lf 8560136008302017871892) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 112159112495180) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 927840485325258804) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 124806918930444) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 1044936278955327514) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 8053981189) (lf 10805780629) (lf 10805780629)) (node (lf 499771) (lf 7516930102) (lf 499771) (lf 499771)) (node (lf 1008925627905540248) (lf 6936669403027247153164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326231) (lf 1044936279626416164) (lf 3326231) (lf 3326231))) (node (node (lf 88521357615255) (lf 8412670147600688250910) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377247941) (lf 102262635364410) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 1153009475066789902) (lf 1892579) (lf 1892579)) (node (lf 3342681) (lf 140750642462788) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384583) (lf 95666438078510) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 9371909855430677545006) (lf 11745452195) (lf 11745452195)) (node (lf 113813078204559) (lf 1035944470581657684) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712428351662) (lf 6936669408524805292054) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7674638256168252850316) (lf 1008922873689800788) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716799950764670996) (lf 9371909858729212428340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098995421161226388) (lf 1044959918857977888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17181868220) (lf 828753601639006240) (lf 17181868220) (lf 17181868220))) (node (node (lf 837756402512576650) (lf 810734797969588254) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 7822338323837052616762) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034767) (lf 7674638245168773726220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 101166881685552) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 8412724190796216795166) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 963882476483821644) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 1153049057485979662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 10403029131) (lf 112159112134710) (lf 10403029131) (lf 10403029131)) (node (lf 103365905514636) (lf 9371981913024715604014) (lf 103365905514636) (lf 103365905514636)) (node (lf 101553901350691461298454544) (lf 1144031961552912470) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023669) (lf 8560036930209727168534) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 1144031962022789206) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 918836583665713206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 15235219550) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754603065534) (lf 101165807943712) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 4093911053) (lf 1008893184392478750) (lf 4093911053) (lf 4093911053)) (node (lf 105015844126878) (lf 9371873833230728282170) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232641437727) (lf 140746884366348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3473729) (lf 103366441812028) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 810743597954924590) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 954876376740692046) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 6051252713483388846100) (lf 66527500754985) (lf 66527500754985)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 954858784151748654) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 954876378753957966) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 7231844334202947633172) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624270987) (lf 8926396470) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 927840484519755828) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573265) (lf 123153356161114) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023635) (lf 1153024868766679062) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 7516930053) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 1008908577555300406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108004270019068054) (lf 1044959920871243838) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 846764697184600096) (lf 3195139) (lf 3195139))) (node (node (lf 499733) (lf 7527109338470707314718) (lf 499733) (lf 499733)) (node (lf 4228358193) (lf 954865383100809274) (lf 4228358193) (lf 4228358193)) (node (lf 105785658228184424664121374) (lf 828743704826249230) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260741) (lf 140750240546878) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 7600977388355065577518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 9371954909019137376334) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 846777894948012052) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 102263641997370) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 8486340042399976734772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 123153356292192) (lf 6107586627) (lf 6107586627)) (node (lf 16443547861) (lf 7010510430214329516058) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1144037459715145824) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 116556286296118) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509781) (lf 7010429357724455305228) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 7969930276531855818784) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 918821192918990878) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161600707) (lf 8412724206189379584058) (lf 14161600707) (lf 14161600707)) (node (lf 140752589619408) (lf 7674539167076483022862) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162451) (lf 1153040264479834172) (lf 3162451) (lf 3162451)))) (node (node (node (lf 581639) (lf 1144001175831429150) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 7896161322331974303790) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 116556286345300) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 891794096388620308) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 113258758094926) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 954862083089530932) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1044959918052671508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306077785) (lf 855768597904474138) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139161) (lf 139646903238776) (lf 14564139161) (lf 14564139161)) (node (lf 1548475) (lf 123152819290166) (lf 1548475) (lf 1548475)) (node (lf 6510305357) (lf 6493974566855176880140) (lf 6510305357) (lf 6510305357)) (node (lf 3195173) (lf 846777896155971622) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282383) (lf 8265105202209998159902) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172896167501956) (lf 8265069198701746569292) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280644) (lf 846777894545358862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539291) (lf 140750776680518) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 837768495797583924) (lf 1646725) (lf 1646725)) (node (lf 11879669901) (lf 95665565417518) (lf 11879669901) (lf 11879669901)) (node (lf 1071971074416656526) (lf 1008923970718351446) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992432) (lf 8559982887014198624278) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 116557293158484) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 98964100300852) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 124806919225392) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 7010555469509138186272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 837756402512576650) (lf 7896017198347805163550) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576082975) (lf 8486421110491804434490) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001951) (lf 882806691430170636) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 1153025970023153712) (lf 3522871) (lf 3522871))) (node (node (lf 270353) (lf 8486529181489698734110) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 112158239834188) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 7010438369321756573716) (lf 131407143297191) (lf 131407143297191)) (lf 3506535)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 15369314469) (lf 1144009971319881774) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 963883577471844430) (lf 15638143177) (lf 15638143177)) (node (lf 128108541313192) (lf 8560009907512451268628) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9887797105876965343236) (lf 927843786880041018) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155307) (lf 1026919677798301748) (lf 105015240155307) (lf 105015240155307)) (node (lf 8265082710607389065360) (lf 1144039658134208602) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 1153035863883120662) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 8053800965) (lf 1237015) (lf 1237015)) (node (lf 12416614552) (lf 102262634922038) (lf 12416614552) (lf 12416614552)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 855771896439357472) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454287) (lf 837756398149779486) (lf 18144022454287) (lf 18144022454287)) (node (lf 175926021685296) (lf 8265105217603160948794) (lf 175926021685296) (lf 175926021685296)) (node (lf 6510338129) (lf 666610816484802574) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 108863999950918) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 837756401169678366) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 8265060175009817395246) (lf 3288670247) (lf 3288670247)) (node (lf 5167947789) (lf 1144027563506466894) (lf 5167947789) (lf 5167947789)) (node (lf 1859787) (lf 936849887495585812) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 1144016568860000314) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1144039658134372452) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 8560081968405024210970) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 1144039658604183652) (lf 2214797333) (lf 2214797333)) (node (lf 855787295844221098) (lf 1035945568885194806) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622509721) (lf 1153002877862707212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 972865486751203360) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 927828390697353246) (lf 52228882882575) (lf 52228882882575)) (node (lf 55531042086981) (lf 9371954898024021098554) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 6493974567954688507918) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424599) (lf 891817186132803646) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 954858787440328750) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 954858786031042606) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 1008922872280514644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 8560262109091584475156) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 113258758275150) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 954862084565925940) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 124806919045146) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264484952) (lf 1153035864151556122) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3959644179) (lf 7600842271570151194654) (lf 3959644179) (lf 3959644179)) (node (lf 4228341807) (lf 125352379449398) (lf 4228341807) (lf 4228341807)) (node (lf 745549) (lf 7674566187574735667212) (lf 745549) (lf 745549)) (node (lf 3457327) (lf 1153025969352065062) (lf 3457327) (lf 3457327))) (node (node (lf 105014031999119) (lf 9371909846634584522782) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 954875277229064268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004484) (lf 1153024868229808142) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3244383) (lf 140751447769168) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1384601) (lf 1035926877187244037) (lf 1384601) (lf 1384601)) (node (lf 11879620749) (lf 1008901982096457774) (lf 11879620749) (lf 11879620749)) (node (lf 53331750412365) (lf 8412724221582542372950) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 6936696430122569564182) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 1144030862645379156) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 1008905280631341108) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 124807724597316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457101795695841518534718) (lf 8560081971703559094304) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812111373) (lf 810734801861902366) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 7822347331036307374138) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 1044936278015803404) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473723) (lf 1153040263674527792) (lf 3473723) (lf 3473723))) (node (node (lf 123705863954577) (lf 1144001175227400222) (lf 123705863954577) (lf 123705863954577)) (node (lf 7047028807) (lf 1008918474770874444) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 828747003763834900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 7896044228741662457902) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1026933971449757774) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 7010510426915794632724) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 1144013269854765108) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008921229187940496) (lf 8053981274) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131093) (lf 6493974574551758274586) (lf 8121131093) (lf 8121131093))) (node (node (lf 118207768879251) (lf 139646433181703) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 1144026463994478646) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 7010402336126691033100) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))) (node (node (lf 34636831121431) (lf 837756399626174494) (lf 34636831121431) (lf 34636831121431)) (node (lf 175925887369248) (lf 963872582892437562) (lf 175925887369248) (lf 175925887369248)) (node (lf 53332689952801) (lf 7010438366023221690382) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440975) (lf 118759604600920) (lf 3440975) (lf 3440975)))) (node (node (node (lf 565253) (lf 963857190736281630) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 9371864819434403758126) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 8486466160781729382484) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 140749837598740) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 1026932874152804428) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 9371864822732938641460) (lf 7583703057) (lf 7583703057)) (node (lf 963886882651390098) (lf 1022398488668962828) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800663) (lf 936849887898239002) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 126452897808486) (lf 10805780631) (lf 10805780631)) (node (lf 855786745484361882) (lf 123151745499190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8265118743802991411352) (lf 5903651734897633214476) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227927) (lf 1153049058693939232) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572614550798350) (lf 9371873817837565493278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377182403) (lf 1035930176393625658) (lf 125908377182403) (lf 125908377182403)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3227993) (lf 8560181070686570725444) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014184452) (lf 95663551791111) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 8265105211006091182126) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 1026937271326900308) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 5903651740395191353366) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 1144027564110495822) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950764785700) (lf 8265105214304626065460) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 972894631594852500) (lf 124806919094304) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007675) (lf 1153049058291286042) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 783713204097630238) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309023) (lf 139646433361974) (lf 4228309023) (lf 4228309023)) (node (lf 696397) (lf 7010510422517748121612) (lf 696397) (lf 696397)) (node (lf 3424565) (lf 846777896827060272) (lf 3424565) (lf 3424565))) (node (node (lf 855771900802187406) (lf 86868935524382) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127008023060679) (lf 954875278705459276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099004218327990436) (lf 1153035863346249742) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 140753058463838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 98964972961844) (lf 1006739467) (lf 1006739467)) (node (lf 96768433094796) (lf 9371972905825460846638) (lf 96768433094796) (lf 96768433094796)) (node (lf 62127843434513) (lf 9371954913417183887446) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 8560009908611962896406) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1035945568885194757) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 98964100481076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 124809066774616) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754603131118) (lf 891813892027105312) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 2214764557) (lf 927828389891850270) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866543) (lf 8412643141396086767674) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909873183) (lf 1153024868095590412) (lf 52232909873183) (lf 52232909873183)) (node (lf 3375425) (lf 882808893406216252) (lf 3375425) (lf 3375425))) (node (node (lf 1008894837821472912) (lf 7896017207143898185774) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973352521) (lf 112158240014412) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 693635712783958036) (lf 66528037642343) (lf 66528037642343)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 8486340039101441851438) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 8412724217184495861838) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 7010555462912068419604) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 1026922976333217797) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 7896044232040197341236) (lf 105015105904783) (lf 105015105904783)) (node (lf 5704933443) (lf 1026943867859796064) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 7674566195271317061658) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 123154228707424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 1144027563506122806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865689) (lf 6051198665889813790732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217))) (node (node (lf 52231030448159) (lf 7822338308443889827870) (lf 52231030448159) (lf 52231030448159)) (node (lf 13356277955) (lf 1035930175722438714) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 5903651735997144842254) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178833) (lf 1153025970828460092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 86870479208478) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 8265069182209072152622) (lf 11879653541) (lf 11879653541)) (node (lf 114362968211596) (lf 1008922871206723668) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523751535) (lf 1153024868632461332) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 1144026464464650316) (lf 2214731789) (lf 2214731789)) (node (lf 97318457376912) (lf 8265069185507607035956) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973385285) (lf 1044959917515800588) (lf 5973385285) (lf 5973385285)) (node (lf 7986667575) (lf 140749837647898) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 8053981191) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 8053801014) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627771322520) (lf 7674539165976971395084) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195163) (lf 1153024869706203172) (lf 3195163) (lf 3195163))) (node (node (lf 88521357615247) (lf 954849989938020382) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 1144016568390123578) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 8560036925811680657422) (lf 1859779) (lf 1859779)) (node (lf 3391835) (lf 936857580453101638) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 95666572296238) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 1008901980485795886) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 9371981933915436531796) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913457) (lf 7010456384819777716246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1008922873824018516) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 1008905279020679220) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098997070629994644) (lf 140752723378208) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17181868220) (lf 8560036935707285307424) (lf 17181868220) (lf 17181868220))) (node (node (lf 86871821664394) (lf 6862999530218191224862) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 7896125300132025040954) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701915) (lf 8560081960708442816524) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 1044936280431722544) (lf 3408183) (lf 3408183))) (node (node (lf 270367) (lf 8486511167091189219358) (lf 270367) (lf 270367)) (node (lf 7896134315035445444742) (lf 963882478497087564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 5682272796012252938260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 11476770955) (lf 113258757996598) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 95665565597742) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 1144031961552978006) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007267) (lf 1153018271696814102) (lf 2007267) (lf 2007267))) (node (node (lf 5704687637) (lf 1144031962157006934) (lf 5704687637) (lf 5704687637)) (node (lf 34638307680279) (lf 927843783054671926) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 127558584041576) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204243271870) (lf 1044936279357980704) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 270349) (lf 1026907583170396190) (lf 270349) (lf 270349)) (node (lf 139650796044462) (lf 7896161328929044070458) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418591) (lf 1153049057351761932) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522881) (lf 140750106329148) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 9371756733043346669614) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8265096221399022469198) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 6493974571253223391252) (lf 66528037642341) (lf 66528037642341)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 95663551856686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012101) (lf 9371900865823608832078) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 7674566191972782178324) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476885643) (lf 9060614198) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 954862082686631988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085556937) (lf 1144037459110920282) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 855766398881218582) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 8926396506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 1026922976333217846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1022435875822960708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 8560136014899087638560) (lf 3260675) (lf 3260675))) (node (node (lf 499725) (lf 7600896314765679738910) (lf 499725) (lf 499725)) (node (lf 4228358177) (lf 954865383637680186) (lf 4228358177) (lf 4228358177)) (node (lf 105785658228184424395685918) (lf 7010429358823966933006) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293509) (lf 936856486981271620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 783713205641134110) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 7822338317239982850094) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448837) (lf 1035941172046774350) (lf 5436448837) (lf 5436448837)) (node (lf 1958115) (lf 855785094202769428) (lf 1958115) (lf 1958115))) (node (node (lf 113811198828687) (lf 102262634921989) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 837768494254080052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586579) (lf 1144037459111116896) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 7674593216869081333786) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 1035953265466703877) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 1144030862041055286) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441764553) (lf 7674512144379207122956) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 936836689732173856) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 918821193455861790) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161633475) (lf 8486511182484352008250) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 693632414249074702) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391829) (lf 140750105591868) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171591) (lf 95666571755566) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 954858784554647598) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 1144030862041104468) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 936830092662407188) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1008919575289135182) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 124806919012374) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164312) (lf 8560181047596826542106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 6641611579735509680158) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 123153356161078) (lf 1548469) (lf 1548469)) (node (lf 794715) (lf 828750301761896460) (lf 794715) (lf 794715)) (node (lf 3309861) (lf 855785095410728998) (lf 3309861) (lf 3309861))) (node (node (lf 87421577519247) (lf 8486466131094915432478) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 8412643151291691417676) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 855785093800116238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178845) (lf 972891875030270032) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1253521) (lf 954862085975212084) (lf 1253521) (lf 1253521)) (node (lf 12684976293) (lf 1144009971320176686) (lf 12684976293) (lf 12684976293)) (node (lf 1071971074416623758) (lf 117655261102166) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510795824) (lf 1153006177068728342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 116556286296069) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1144013269855060020) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 101166881923120) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 7305703374689027883040) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813717) (lf 810734800385507358) (lf 2214813717) (lf 2214813717)) (node (lf 69823216705583) (lf 918836586081779770) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 936849886958714892) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 1153029268558086192) (lf 3359035) (lf 3359035))) (node (node (lf 794657) (lf 1026907584512950302) (lf 794657) (lf 794657)) (node (lf 4899528773) (lf 1144026463994593356) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 7969669061156398088212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 7527109347266800336942) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 963883578008715342) (lf 1663051) (lf 1663051)) (node (lf 128108407095464) (lf 1153009475469443092) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13758472331) (lf 954865384510095418) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510351) (lf 1035926877187260468) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 126451354222682) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1108019663920054450) (lf 1153040261929697302) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447049751) (lf 8926462042) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 1144016568389681206) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567))) (node (node (lf 34636831121435) (lf 8264979101420431556638) (lf 34636831121435) (lf 34636831121435)) (node (lf 175926021685280) (lf 8412679170193105797178) (lf 175926021685280) (lf 175926021685280)) (node (lf 6510338081) (lf 5682272792713718054926) (lf 6510338081) (lf 6510338081)) (node (lf 3227975) (lf 972891881070067792) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106501) (lf 927828393717252126) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 8412634127599762243630) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 963886874530332756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 972878684514615316) (lf 1859755) (lf 1859755))) (node (node (lf 7600842271574581174406) (lf 1144016568994218042) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719401) (lf 918833286070501428) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 126451891175526) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 1153018271965249562) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221082) (lf 117655261069366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622493385) (lf 5903633720499123699724) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227925) (lf 1153040262600785952) (lf 3227925) (lf 3227925))) (node (node (lf 52231030431767) (lf 8265069173412979130398) (lf 52231030431767) (lf 52231030431767)) (node (lf 97926090784102505085681668) (lf 8486529196882861523002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214162190496) (lf 828750301896114190) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3490135) (lf 7969930293024530235454) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204817) (lf 963865986829303854) (lf 204817) (lf 204817)) (node (lf 3959775267) (lf 954858786567913518) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 1008922872817385556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 1153040261795479572) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 113258624122958) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 954862085102796852) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 124804905287706) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693419988130267224) (lf 1153040262198132762) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3959644171) (lf 7822203200455068467230) (lf 3959644171) (lf 3959644171)) (node (lf 4228341791) (lf 1144039658134208566) (lf 4228341791) (lf 4228341791)) (node (lf 6510256205) (lf 720652912501719052) (lf 6510256205) (lf 6510256205)) (node (lf 3309873) (lf 891803991993270310) (lf 3309873) (lf 3309873))) (node (node (lf 7010483411371519295630) (lf 1008893184392773662) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004452) (lf 855762000834707470) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277151) (lf 1153049061915164752) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1646745) (lf 98963563118597) (lf 1646745) (lf 1646745)) (node (lf 12685025421) (lf 9371954891426951331886) (lf 12685025421) (lf 12685025421)) (node (lf 62127843434573) (lf 8486511197877514797142) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 117656670388310) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1026919679140855860) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 124807858815046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953199) (lf 1153018272367902752) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 221205) (lf 810734802398773278) (lf 221205) (lf 221205)) (node (lf 69823216672799) (lf 7896134307331279798330) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451415) (lf 140749837533196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 140749300285488) (lf 3506491) (lf 3506491))) (node (node (lf 88521290481808) (lf 810743594062610478) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416069) (lf 8486529206778466173004) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 6936669407425293664276) (lf 1908841) (lf 1908841)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 837765194242801710) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 113257214591054) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 7674593213570546450452) (lf 909411) (lf 909411))) (node (node (lf 43433863667727) (lf 102263507599418) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 7527109350565335220276) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 139646433362010) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 828750302701420570) (lf 8121131061) (lf 8121131061))) (node (node (lf 118208171548823) (lf 139647037456474) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 954876376337989686) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882073) (lf 7674485122781442850828) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 7969876233336327274528) (lf 3227913) (lf 3227913))) (node (node (lf 52229017165847) (lf 837756400163045406) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 9371909862027747311674) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 7305586271203111387150) (lf 6510288977) (lf 6510288977)) (node (lf 3457359) (lf 140751985377368) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 86870479028254) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 7822347324439237607470) (lf 11342766245) (lf 11342766245)) (node (lf 114362968260804) (lf 963886876006727764) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194637) (lf 7010609506107596963860) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 1035940071326973957) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 7822347327737772490804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 1022401787203895308) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 972878684917268506) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 126451891093509) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 125351037190198) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638552) (lf 6493947545257412608012) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550765582) (lf 954849988461625374) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 1035930176930496570) (lf 117111747322053) (lf 117111747322053)) (node (lf 811075) (lf 720654012013346830) (lf 811075) (lf 811075)) (node (lf 3277145) (lf 8560262135479863541828) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187975) (lf 95666438012974) (lf 1187975) (lf 1187975)) (node (lf 1532075) (lf 8486466139891008454702) (lf 1532075) (lf 1532075)) (node (lf 114912858267791) (lf 9371972926716181774420) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 6493947550754970746902) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 963886877416013908) (lf 14027071633) (lf 14027071633)) (node (lf 11363716799950764785684) (lf 963869283820683316) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098997070630109332) (lf 1022431475360464928) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985277) (lf 828752502127362080) (lf 17248985277) (lf 17248985277))) (node (node (lf 102815008776339) (lf 783713204634501150) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 139646433427510) (lf 8523341879) (lf 8523341879)) (node (lf 1567305452923551820) (lf 828759097855049740) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3473717) (lf 855785096081817648) (lf 3473717) (lf 3473717))) (node (node (lf 855771900802154638) (lf 86869472395294) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393151171) (lf 954875279242330188) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 972855591146553358) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 1812062219) (lf 1144013270325116980) (lf 1812062219) (lf 1812062219)) (node (lf 103365905563788) (lf 1035923579323858990) (lf 103365905563788) (lf 103365905563788)) (node (lf 62128917192781) (lf 1035945570093285462) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 1153009475603660822) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 117656804786262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1144013269855240244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 118759604838488) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061708850118846) (lf 936849888300892192) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4093911061) (lf 954849988058726430) (lf 4093911061) (lf 4093911061)) (node (lf 140200551866527) (lf 927843785336537146) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451359) (lf 1153035863212032012) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408193) (lf 936852088934760508) (lf 3408193) (lf 3408193))) (node (node (lf 123156108083344) (lf 810743596478529582) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 1144026463994839116) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 8559982885914686996500) (lf 62129454243913) (lf 62129454243913)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 837765195719196718) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 8486511193479468286030) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 7674638249566820237332) (lf 811051) (lf 811051))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 837768492777685044) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933395) (lf 1026943868396666976) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 720660609083113498) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 123154228772960) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 116554273030198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 6493920523659648335884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178765) (lf 891800693458386976) (lf 3178765) (lf 3178765))) (node (node (lf 17044242358287) (lf 918821191442595870) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624713411) (lf 102262098313274) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 6125012664882062114830) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 1153029269363392572) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 86870345056286) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 927837188266770478) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 1026937269984641108) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7674701299961603538964) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 963883578881130574) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 927840486801653812) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1022405086275698708) (lf 5973385237) (lf 5973385237)) (node (lf 17114783975) (lf 846761398649716762) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 139646903238768) (lf 14563877013) (lf 14563877013)) (node (lf 499765) (lf 139646433181750) (lf 499765) (lf 499765)) (node (lf 6376087579) (lf 693631314737446924) (lf 6376087579) (lf 6376087579)) (node (lf 3490079) (lf 140748494979108) (lf 3490079) (lf 3490079))) (node (node (lf 105014166282395) (lf 954849990474891294) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 1144016568390189114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1153012773601722382) (lf 1859747) (lf 1859747)) (node (lf 3440987) (lf 1153035867104346182) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 1144009971319816197) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 1026916379263713326) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 116556286525524) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695761) (lf 7674539171474529533974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 1026937272199315540) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1026919677798596660) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 124806919127076) (lf 1761367) (lf 1761367)) (node (lf 2097340) (lf 1153012774809681952) (lf 2097340) (lf 2097340))) (node (node (lf 102265185853586) (lf 7527082316872943042590) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576148527) (lf 918836584605384762) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 1153018271025725452) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424567) (lf 140749837828144) (lf 3424567) (lf 3424567))) (node (node (lf 2214846489) (lf 1008893185466564638) (lf 2214846489) (lf 2214846489)) (node (lf 8486430125394151096454) (lf 9371909871923351961676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 5903633724897170210836) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231))) (node (node (node (lf 13624254603) (lf 116557158711350) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 1144009971320356910) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573325) (lf 1026943867054456922) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 846777895082229782) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 123154362794074) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 954865381221548086) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 17181376611) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 140749837697056) (lf 17249067233) (lf 17249067233))) (node (node (lf 499745) (lf 86868935229470) (lf 499745) (lf 499745)) (node (lf 139650796044446) (lf 954865381624414266) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364353055) (lf 5682263785514463297550) (lf 69825364353055) (lf 69825364353055)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 837765192095285294) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 8412670173988967317582) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 828750302298767380) (lf 62129454227529) (lf 62129454227529)) (lf 3424627))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 11342749859) (lf 1008901980485500974) (lf 11342749859) (lf 11342749859)) (node (lf 14564335817) (lf 963883575995449422) (lf 14564335817) (lf 14564335817)) (node (lf 128108541542568) (lf 7969714097152671875092) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624369291) (lf 8926462006) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 98962086740020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 125351842578522) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 891795195900248086) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 7516930055) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 1035930175722176566) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 1022435876628267088) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293443) (lf 1153024869437767712) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 4228259873) (lf 9371900854828492554298) (lf 4228259873) (lf 4228259873)) (node (lf 1843297) (lf 7305577264003856629774) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 972885284000301124) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 86870478733342) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 7896125293534955274286) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 113257751642190) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 882806691967041556) (lf 1958091) (lf 1958091))) (node (node (lf 6420178585566483398790) (lf 102263507845178) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 837768494790950964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102157552558725185994768402) (lf 1035953266674679908) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 8560036932408750424090) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 125353251962980) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 117653784674358) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441764505) (lf 666609716973174796) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260687) (lf 8560226086891635212320) (lf 3260687) (lf 3260687))) (node (node (lf 52231030431771) (lf 9371864810638310735902) (lf 52231030431771) (lf 52231030431771)) (node (lf 8338874188302428700867) (lf 1008908578629353530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589619360) (lf 8559982882616152113166) (lf 140752589619360) (lf 140752589619360)) (node (lf 3424597) (lf 1153049060572987452) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 837765197128482862) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 8265096203806836424750) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465414) (lf 8412724220483030745172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 8560226080294565445652) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 1026933973664432206) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 8412670159695316156468) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1022405086678351898) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583272) (lf 936833391197290522) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959676955) (lf 6862972508620426952734) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1035953265466703926) (lf 1564735) (lf 1564735)) (node (lf 6107603021) (lf 6936696424625011425292) (lf 6107603021) (lf 6107603021)) (node (lf 3162407) (lf 1044936279760633894) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031895) (lf 963857189192777758) (lf 105014032031895) (lf 105014032031895)) (node (lf 47834057990211) (lf 927853681478058060) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598678076771388835266596) (lf 101164599984142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162463) (lf 1153040265822011472) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1384593) (lf 98965106933812) (lf 1384593) (lf 1384593)) (node (lf 12684976269) (lf 8486511175887282241582) (lf 12684976269) (lf 12684976269)) (node (lf 1071970524325265550) (lf 117655797973078) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974965) (lf 6493974572352735019030) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 116557159006292) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 8486511179185817124916) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 103366441852988) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 7674638256163890004000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4093911067) (lf 8264952079822667284510) (lf 4093911067) (lf 4093911067)) (node (lf 69823216705567) (lf 918836586618650682) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689936415) (lf 972878683977744396) (lf 53332689936415) (lf 53332689936415)) (node (lf 3391803) (lf 1153030368069730352) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 1035914783767707678) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 8486511192379956658252) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 5903651739295679725588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 7600896323561772761134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 9371909873022863589454) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 828752501322055700) (lf 909421) (lf 909421))) (node (node (lf 13758505101) (lf 954865384644313146) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155303) (lf 98963563135028) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229322190992) (lf 126451891093594) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007157) (lf 1044917583902130198) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 8053800967) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416516248) (lf 954875276826345526) (lf 12416516248) (lf 12416516248)) (node (lf 66526426882133) (lf 6124958620587021942796) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 1153025968949411872) (lf 3383707) (lf 3383707))) (node (node (lf 52229017165851) (lf 8412553054010376405022) (lf 52229017165851) (lf 52229017165851)) (node (lf 1441185969645944864) (lf 8486466146488078221370) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018385) (lf 5903633721598635327502) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 114361558089808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 172037) (lf 954849991347306526) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 918829989012013102) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 8265105231896812109908) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 101165002637332) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574514024582) (lf 963882479369502796) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 8265060178308352278580) (lf 7583703087) (lf 7583703087)) (node (lf 14430134467) (lf 1144040757646000230) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 846777895350665242) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 126451354222597) (lf 5972959257) (lf 5972959257)) (node (lf 855787295844155546) (lf 117655797940278) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622493337) (lf 828744804203675660) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 1044923081460269088) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431759) (lf 927828392173748254) (lf 52231030431759) (lf 52231030431759)) (node (lf 97926681115943860034904068) (lf 1026922977675739194) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 7010483402019495477262) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 936853182406590526) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598033) (lf 95663551791109) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 9371900848231422787630) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 9371954912317672259668) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 140747421237268) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 113258758340686) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 9371900851529957670964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704470204565) (lf 1044959918455324698) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 1044919782925385754) (lf 1040507) (lf 1040507))) (node (node (lf 6107389979) (lf 783713202621235230) (lf 6107389979) (lf 6107389979)) (node (lf 8523341883) (lf 126451891093558) (lf 8523341883) (lf 8523341883)) (node (lf 794709) (lf 8560009903114404757516) (lf 794709) (lf 794709)) (node (lf 3375413) (lf 8560226090190170095654) (lf 3375413) (lf 3375413))) (node (node (lf 720663361889681550) (lf 1026907583170691102) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821735768226848774) (lf 8412670172889455689804) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1044961022799544484) (lf 1153025967741452302) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 140751984640088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646761) (lf 98964972896308) (lf 1646761) (lf 1646761)) (node (lf 12684927117) (lf 8486529190285791756334) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434569) (lf 1008923971792142422) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 7969714098252183502870) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 9371972909123995729972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 124808529903696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953151) (lf 846777895753318432) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 221197) (lf 9371756724247253647390) (lf 221197) (lf 221197)) (node (lf 69823216607263) (lf 927843783860142138) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909938719) (lf 7010609501709550452748) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522875) (lf 1153049059767681072) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132504) (lf 6862999539014284247086) (lf 123156108132504) (lf 123156108132504)) (node (lf 5973286981) (lf 1026932873280389196) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 7010456383720266088468) (lf 62129454243941) (lf 62129454243941)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 8264979110216524578862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 113257751461966) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 828759098391920660) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 102263641817146) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 7600896326860307644468) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 139646433427546) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 6936696432321592819738) (lf 7852564565) (lf 7852564565))) (node (node (lf 118208171532435) (lf 1026943869403299936) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 113255738097718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 8560172043696106668064) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121423) (lf 9371783745845017919518) (lf 34636831121423) (lf 34636831121423)) (node (lf 4765294659) (lf 1008908577555562554) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 675618015739559950) (lf 6510288929) (lf 6510288929)) (node (lf 3490127) (lf 17181376606) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1220741) (lf 1008893187010068510) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 7896134300734210031662) (lf 11879653543) (lf 11879653543)) (node (lf 114362968260748) (lf 963886876543598676) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 846758100114833428) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 112159112429644) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 7896134304032744914996) (lf 11879702697) (lf 11879702697)) (node (lf 5973385299) (lf 1022405085738827788) (lf 5973385299) (lf 5973385299)) (node (lf 7986798679) (lf 101165405290522) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 1144040757645852677) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 126450683035702) (lf 4094124085) (lf 4094124085)) (node (lf 977398781112287384) (lf 828747003226963980) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293463) (lf 1153018272636338212) (lf 3293463) (lf 3293463))) (node (node (lf 86441664369572064459407374) (lf 8265096195010743402526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 9371981919621785370682) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (node (lf 3293529) (lf 1153040265016705092) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253511) (lf 95666572230702) (lf 1253511) (lf 1253511)) (node (lf 1400971) (lf 963865985822670894) (lf 1400971) (lf 1400971)) (node (lf 131405666967695) (lf 1035944470044786772) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 828747003898052630) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 116557158760532) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 963869284357554228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 124805307940896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2097396) (lf 1153011675298037792) (lf 2097396) (lf 2097396))) (node (node (lf 102815008776331) (lf 9371729702649489375262) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 7600977394952135344186) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034775) (lf 7010555458514021908492) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 936849889374634032) (lf 3522869) (lf 3522869))) (node (node (lf 855771350710796430) (lf 1144001175227154462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044291) (lf 9371900864724097204300) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 140747018584078) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 9597722763) (lf 102263507337270) (lf 9597722763) (lf 9597722763)) (node (lf 103365502861452) (lf 1035923579860729902) (lf 103365502861452) (lf 103365502861452)) (node (lf 101553310987325458780586000) (lf 117655798153302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 7305658333195195957270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 117656670634070) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1144013269855305780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 12348842078) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754603131070) (lf 972878685319921696) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 270357) (lf 86867458834462) (lf 270357) (lf 270357)) (node (lf 140200551768223) (lf 927843785873408058) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364418639) (lf 1153040261258608652) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440961) (lf 972880885953790012) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 8264952088618760306734) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 7896161339924160348238) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 1153006176934510612) (lf 62129454243881) (lf 62129454243881)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 837765196256067630) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 1008919573745631310) (lf 13893197963) (lf 13893197963)) (node (lf 1007659) (lf 8560081965106489327636) (lf 1007659) (lf 1007659))) (node (node (lf 113810124972175) (lf 1026922978682372154) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 8264979113515059462196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1035951067114553440) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 8560009910810986151962) (lf 2007253) (lf 2007253))) (node (node (lf 963857191877664902) (lf 123154362990688) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124557991190806554) (lf 1008922871206674486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584074776) (lf 828743704692031500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 8560181050895361425440) (lf 3195149) (lf 3195149))) (node (node (lf 34636696870935) (lf 8265060166213724373022) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161584323) (lf 102262635184186) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441441) (lf 6493947546356924235790) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260753) (lf 1153030368875036732) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 86870479274014) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 927837188803641390) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 1035944469373599828) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 8560145015501272629268) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 963883579015348302) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 9371873829932193398836) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 124806918995988) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 8560136011600552755226) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 139647037456496) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 1026943867054456886) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825607806998102042) (lf 8559982881516640485388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522847) (lf 828759099599880230) (lf 3522847) (lf 3522847))) (node (node (lf 88521357582479) (lf 9371900839435329765406) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 7822347340931912024140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 972886377472131142) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 1035923578652672046) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 1144030862041284692) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 7969687076654419230742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 1035944469373550597) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 1035926877187555380) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587207) (lf 1022435873675477028) (lf 48934106587207) (lf 48934106587207)) (node (lf 1999036) (lf 828759099197227040) (lf 1999036) (lf 1999036))) (node (node (lf 102265185853578) (lf 7600869293167915466782) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576148511) (lf 8265060181606887161914) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 846777894411141132) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473719) (lf 7969840213335401267248) (lf 3473719) (lf 3473719))) (node (node (lf 2214846481) (lf 1008893186003435550) (lf 2214846481) (lf 2214846481)) (node (lf 8486466154191170060422) (lf 1008918473160212556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 828744804740546580) (lf 131407277777095) (lf 131407277777095)) (lf 3424615))) (node (node (node (lf 10403045515) (lf 117656670355510) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1144009971320422446) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 1035951066443415642) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 101165136855062) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235091) (lf 125353251864666) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 963872580610506806) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004270019068102) (lf 17181728952) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249059040) (lf 7010609512704666730528) (lf 17249059040) (lf 17249059040))) (node (node (lf 4093812749) (lf 86869472100382) (lf 4093812749) (lf 4093812749)) (node (lf 1144019321196232862) (lf 8265096210403906191418) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105784551419033653416149022) (lf 5903624714399380570126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195205) (lf 972881985465417790) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 918829986595913774) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 8486457150283939741774) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 6936696429023057936404) (lf 66528037642313) (lf 66528037642313)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p26042 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195483347c18b6e1f022e7c0610b9d0be602582f8a077095481d50298cae40a2827c047209d40ce3239032a01300dc804500d806e403210fc049043d08860248220844b012411243df80960f7a1eec04b07b90f6e02583da87c3012c1f042238092088a048c035012108062de8200874f16ec1d34107806e041a082c0370209040e01b81028157011405540af808a02ba2f5c5b90bd53fce01b8ff28237011c08d411d808e0472090c0470241047e023811e815b011405640a7808a029a054c045015104660238118a1db00dc08445cd8b6e17322e8c5b70ba117a62dc85e88bcf16e42f345e58b721792107c039041d0ef601d83bc877700ec1dd43c180760f021dfc03b077d0f0e01d83c28ba716dc2e94e458072391278bc03b1e2d1c06380800ca1d7043474050e9814e020e04080830c61439e0868e90a1cb17cc7cc4ddd9a5a37740b58e5284bf18b412f825d0d1a438e25784b100514386316862b011240d23cbc025003a10820f8c6cf0c8e112c37581f10f2d437e22790dd87420f7286dc0830151436602280490545435e02585009e9716f4316820f04e5373e6e7827f1e95435671981651d75434e0a081f4a1a3105c2314faf82ee05ec6934e4580b2006c1074e439c8a362c2208e429f5737347d784411f5542fe00b801902b51dbe3b7877d217d433e40b87d4a19b16cc32286b9042a176a865cfd507194326125907a9fbf092c7ef50c784c218c23cac7f50f2943162b686e289e313c434650c385820b4a860c2cf0d1942fe4119048a17b41f485d47d98fb21fd43aa50bb857e0bfa85cc74b0ed53fd67fa8676a16f1c243b947df83ca3cc23c9c7df10161e4a85ac7f50fb142ce32085d88e2b200c38a805288c30f1423050b1826a01c2857c4f703a942b63d7872f90221cba855c7e10f7d1fee40a87fb0ced42a627388be8e57204c39550a781ba0442604cc090aae15642ad8c0e98133024611856b18e530262b6857118114296608857718c5428e634855f183142862b08565180d427e09b8118a13b0c0440e875d90161d7284dc6990ffb202c3fe86768ea320543a847b390061eca390c8110e4142663f0876a8e3f204c38f509781aa01c23a1c053040a1d0c389471780a61c5c3da50958f66200c3ce492d925624b40385093819601c20afcfd5071505760af801d02b9136e18d908b0a7d134e269867d09b542461d1839b09a1423e06a81f3211b01b4248508b8ede1df43e150898d7a193437a50878da60d848284ff1869e3fc418c50858a8a2baa3d5c80b0f55420e3e987969e7b3ee42e08f3ca1031df43b7507f880e140283ec75f0fc31fd43f050218da60d8481046e58d9e1b943388316a0f71b4c1a49020a0f31b6433f832aa04b16cc81250778792176283ac5ef0cc541ce56690718a922b8a6f7c1771bdd41be1208310a0db105c21a506b8e2e014a834c23f0c1513b624f84eca0b3148c82c506786e61be23f4c63b0dc5188e3f48622a0cb1afc379506388da1992830c25b0c61417e37d8685066541760528462a0b70ee421a50598952140a82bc25b06e6195419586850df5411e1a18607208d1ba636786e8a0ab191c374505383de3cc2828c6b50dcd413e07581208a6b1a7c26a45318a6201b429a44ab895612b4014450786ea1bea280c5070d061402826c6490d9e1ad41b586e4a097107c20e8028a0931b3c35886410dc917762d985dc8fcf16e432783d90d8217aa3e0c239046a17322e7c62b00de08e411a85ce8e1f1c3c3f386228e171c2c3e050478a922b32822c8150f75410e1a190418d3a1b7a81fc41b083200a2247c48f0f7540f6012815a874b1a3404383a501e600a281dc34304e140e614782baa06f1a7c29184d4a06b16ec2de8028a0671acc2bb86e2a063205c3f6502f8c7640b636786e48b9f105c20e85cd0b9e1a8c1dd502b8b6e1a742e65029814a096c1b882a4a04f202c3ef502587921772811c0cf05753fae7f586eaa0430b0c18b501f84960b0c18f46e38d9e1b8a80ec69f0dad1d2e3fa874a8e2f1fac38b42f987360f72177c039046a07e410740e985de19fc17c40e781d2039c346501b858a0caa80cc6850d1613fa2f1c5b90bc618c280bc04b0742105c1ed4f178b6e16ec1de4f13846e08d41384f119e220f9c1f28f129e233c6c1f68f1087d70fac78f83e51e2d0fae1f583f11e2140561fc83fb0869404e12a8630a023193c807c4170c6140161289004a01b0394081500b86f219541be500981ca04ec0815007827e07b2802c6510545400e02583ff00e14006799865f1e510c1e2dc86bd0d190b96172830685d3039417481029fff03340f6474390261d0a7fdc2351ff53ff609f81f29ff701240fc82208f1320443c44ff9890a01c27fbc6cf0d6a0db43754ff58ffa202c3b44ff381c6041a299c0650a651d9632b84668e1320643b2448f8e12206a244c48900d2123a7f8c6710dc93fbe1ea80289fdb1b3c1b2864904961ba47f5cfe10635172e2db85ca9fd31ccc40187248ef7208c1c7870d8e1a1dea7f3c151063d06c608681b09fcb08347f1c5b70772174a7f0c81b0ecf20543b34fdf85820c5a7eec3091df93f6e202860a86171c84408879a86130c2c03583089fb314443568fd78d2a1b227eac773102f206440b46078d3e1b7a0f8c70b104107be0f7806503e11816302806f0c0d) (q (ReplayFast.packedGroup 6 0x434a8fec58d1dd947ee2c3850b0b223bb484780d5038212441fd8500a3f3035c24891f780de0aea8fac62f04e147ce35086dea3e310bc31851ef848a45da8f6c4c509921a328f5c0670c1547a6078807923cf0c940b051e581e21a328f1c1fb041d0b8e1718102846b08d410f51e18b9218328efc4cb020947760728104a3b7178430551d98e4e1f328ebc079012147563a38740a3a70f64305409b80e6026a8e8c0650a71473e03b80c501511b9640b87090dc947363ba87730ece205c37251cb8da619b4311876b103e1b92336c66d0ce647268168fe1062d3fbe87191a709fe045c7f751c7a09646628e2c2bf05a5470e0c88127236e037c3928733022147061bd80a506f93fae2b68feaa37f1f1c36351bd8d2e1a643488acca3770cf457b51b98e322012338c671062d3b9e05b80b51dcd46de03a8098a36b030405c8daa9c2300bc01980311c2146ce036806f061d469603391a4a363019c0328310a35f127c24b8c44a35b04d418751aba3522bdc34d8c60a3531a4c34a8acea34f438c28151a580ca0c3a405c3f91015468e3e3881ca2570cf41c6432d866244ac19651a1827a43b2197c255065d467e1668330a33b0aac151519b8266047a8ccc64f0c61465e03c815aa32b1d643a7519380fe056a8c8c19d1b5d463e34d82bf231b03ec16a518b85820cdc18c518980ca0aea8c3c6a90dcd46168c28c350a2e31da8c2c5110a1a31728c1c3091de1097e12f832a8db30d0c36c518181d6046a235cb7508d62d928bfc629066545f612584daa2f7080c2e251798c9e1b041ec85e4a2ef102c3065175857e1ff28b9c621063d45c61b786e6a2df1a8436c516d8d561ff28b5c251054945a61288630a2cf19541b986fa85ef083417b5165858a097c80d51638826192c2265161864a1a3287bc6a521ed3d4637b86f90d0a3d428afc47d2247105c3279122a2bb1ae43578cac94eb192453a515b8c8e3fda8acc6bb0d5e31da8abc1310231455635c8215219a41f683e82fea2a716cc35c87fca2a30b14196514f8bda179a7f2c6a31fc945363e386c8a29701bc035853aa2930434276512985860c62892c137023d3fc63ab86769ea318a4195497d92fa3fc489291290dfa3d42894c97d224a2d0c2ae8b38a24b25f48948b5306b644940ed8b510d521b9c411870d228f181c19a838ca2533fc437e9128874b1bc437783a5202544968928b38a28b1a8c1fc83bca28712a426a5141827e0c3a89fc065092544f60a38318a2770b14179513986460572890c57d224144de0998118a26b08342e9513380ca14ea898c7c70ed144be191837ca25b0954195512b84b60e02894cb430a8a2ce2057c081015d449e12a901a9fe32ce47f886d6a24b1524590512387b21172890c35b20a9447e1cf83baa23b1af432686f2a237007c16751198bda0f142f251178a161b1288ac39b07b5444e32686bd07fa102c2f251118c9a1af42f585e5047218327f8c5491fe1443e25484d0a21b08e410f510b83da16aa3c3c3ad0f0e014a884c6910b85441e3fa86c50f531ea4402510584b60aa2881c6910be21b1a880c2450c15096615282a704b2088287fc13b020543f612d832aa1f7039c08150f988fa16a287bc20d05e143d61dc84d0a1e71c0c39150f18e5e1c12877c69d0b9543a61dc84a90a461a8c268505b88fa105c82d50b380fe02a2853c47d082e117283bc65520c9414632a86f8a03f1a8c1dc85ca9ea33d445a94ff18d3e2c827f3c65320c93f7e34e86d69ea315d459c4f4b8d26145c36248198486182a40ac6530de5204e06480ac88bf189c22f48119ea2175c7e0480b87360f7a404c7010e09200e28786c490031b4c7f844db8da6136a3ffc04521d11fe62db8f4a8feb1adc83b47f38da63f9a3f5c6d31fbd1f6e01f90a68faf16cc85947d386ba407a174c6cf20a1042601a810885cb04ec174423d847a0b9218dc6d30635170e2d885c28bb316cc2ec4205806208121d6c0330759022e016808a822300fc088410f807e043a07ec02f01f9025e01e8096813700f404d4099807a026204ec03d013908660208218842f010410b43af80660eba1e6c04307990f2e02183ca879f010c1e746e78d9e1b9a2edc5b30bb51e9640a87a48fa320543eb471990321c623d4c8190fb51e7e40c87a88eb320643ac400d8fd600323c1c7eb0f051c9e3f587268f1f1fac3cf478d8fd61e3a3c0c8030f011cce40187328e5b200c396477d90061e323b1c77d0ec51d5e3be87568e7f1df439f47ad8fa61eb239ec7d30e79188e3fa86228f9f1fd43f947c7901620223a9c80b0ea51e9e40587a68ee31dc43e847878ee21e1a3dcc7710f711e863b887a08f231dc43c8474d8f9e1d323a4c7cf0e911d163e787448e07204c381477f90261dfa39dc8130e75129e40884a68e03204438047a390221f1a3a3c8110e8d19de40086768e371ffc33b47198ff219da253c7a3094d014e38d80528e271c6402947118e26014a382c71100a50036382800c8e0f1c1c00647038e0600327f5c3650c921b3c0a7824b1fd51eee2ba836702a20c6433a86cf0636188433886190dd6206c40a87bb0a7d41563679054862f1b4c18b431f8da60c7a18cc6d306310c76369831c8dd71b3c375453f8da214fa2e2c5b10b89171e2d885c6a1bb012c86e50df8096437a86dc04521b5427e023909ea0cf) (ReplayFast.packedGroup 6 0x48d636287a90bb148ce81692318c320c5a917c7530f8e1ff416a84b90d9148b6363922b8f8e1fc2259c0f309650c5630e83150ff548a68d1902ca44f0b043fd88070d8d3fc68e282bf1fe1489615f8718a44742dc1c552218c7618d423a8660a43f0aac331521d8bda407a90dc6fd203941b623e906c83630db40d8520d8d0a0bc27e3cfc7103d48161dc85d305da1362901c2ed09a547f60ed835b0ef640b28dfc20d04e11fbe3e887eea33346fc40e517b8bf6171483fcfd10d8d413e25485388b8717ec2e14fd18fa2201a7e7d0b522f53f1e3e7866293ff28341b089fe9f830ee426c4f2186c2280a3f2c7e50ec60c12746c4890926032c23341138046007408991a6938b0f7c1ed9017233103be08e80ed81de03b4346481180ee031404891cf014e1e1620b865722d11ca63c887288e9b08743a3c65105411d0e165825d06611d063a287848baf175c10c4723a01e0eea38ec62f086d1196011801f02c1117e22f84648e27193437d42b58e261d3415a447b86b20d2c1a88b0c811711ec04587de87c3165c7e741e7808200c40fb874304321d1c3a087050bfa081204dd04f0c15022e04d858d011611ec2c38f210b123cb2045c08b08f601b403781e70e3a3ca4800858f08163cb20f3c06f00da11ec203830f24063bf2045c47b01364474045855f08e2159c0f3806d00de204487289c9061e27142f98f9108123e620f3c08b087a026c88e858707c2079c24880d701963d9c2228dc083cf022c238847b23f9022e23d809b0b0e022c21184750e4620440f38f291ed216447e3871f0a71079e2c3918903cd2046034806f05763bb47b48591080e3daa391c08b08ea11ec04d90e5240a01b4037830f023e41fc203840907f61c8c7b585911dd91c8e32a86f921ca447414787230b223bf2391cf2d1fa23a347e081e110221c8a83fcf2903c2164483f8fc6a40b022c23a842308f6026c2c381e7231247f62c68f28a313035c24941e78b0e3bb47b48591092647447b5408b88f6026c045858d03cd41fe872806d023e195420383fd1ed23ef4745907f09d211944d44cdb81a212420f3c5871dda033c0f38f290b1e3cb466d82bb20cb01bc827c06b0a71336e88e865521ca41fc37c8db9051e3b7466d8f218a72050c77e4cdb80da102c1fe811f1e663c8473a85d703561c8e27489c483cf033c66d911d03ce36e4391865521ca1be4147828b1dba47c4249806d08120fec203811f1e663c847968e750bae138c0d589c48e47033c15d91f904c601bc32991f10925079e83f91f904c64812045c47b011602c40f38eed1aa202cc6dc907f0576090477e408b88f6026c83291fd0b1a35440458db88e3f01ac8c4408b80e6413c04c87230e3e022a827c187034a06ac750904f1ce9481622886530c6147f6064907f0576090423d908f83ca3bf283fc65505261be2832c47b23f9216e09f81f488f7161c90d9205211e11ec88e906500d2019c069860b10b641fc32f91411f214196902908f08f644742c3906503ea01ac09f860b057641fc42d865f1f2141962c39064a40b026c2c39216a11f11ec04d8587240a0504847806900de102c0f9920d21ca0aec7b65205a40a11ec04d921d1f963f3c23a8587240e216c1578a310a22289a90ec587243743940f7520588f6026c2c3920504f60abc90b885b0b0e481a902c47b0136161c90d853103de4394902823d1f963f3c2388a370a1a28d290dc58703de48148729207223a08f47b68fcb241a11c43028a37147e1a8c1dc85d30a22082c7e7921b21a5481632984172409486e88e858700d2031c847860b10b6483411e90d18ca6434290cc6790d06135290bc141211e485603481f4a40b118c0e186f8a1cb19541bb86f8a0ff3f342c78fd094ab189c21b485b9eda3dac2c78f6888f7026c88e858720fe194c40a86f90cf21a0c23d837703dd11ee06a9215055e11ec42d84090c1601ac52a485b81aa161c42d908f14aa04fc7ca4a558b0e07d242dc0d500da01bc1fd840703e60c3c7e08fcf038229542748e8c88f703542c3847b20ca124a23dc0d50b0e11ec20b885b0c161814035823f03e6174c0e1880b08cd216e23d80d50b0e481428580d522822954288850d10b6216452680710272135252aca5521ca295a90ac0d50b0e481c905c1f523f704fc7ae508f828214e283fc0d50b0e1244832c06d03e908f611e85570abe28e211eca510ab228da04dc5871fce1afc37b809b047a423c06a81c109220fec83f423d813647ec15782ab20ca18a435f86f720ee3f9c88e8587242e3f2c905858703de0dd490a8559142a0ce47d08f91027e08f290bc09b23f60abc35f86f720ee3f9c2c38471242b07641a381ef06ea283c50083391472053c909d12924231c24907c7730719482e13980cd03de434c0fa81c10a02140c03683a307b9026e04d81e5241548367e5865f1fa51d0e01885f50bde1d0a8d6c143061d1c761878f910b263e5a04dd1fb05660abc7f385870912108c90681e51e6246b424880cb01a236e46a8807301161c7439080970ace026a8d6c3fb080e14048d68efca41b01bc0338490a40716447ca51fb8d7e1bdc83b8fe70b0e480c8fc8f6d23f63dac203849101aa07947765203a0ee480c0f28587240e482e798858b1e514826075909ea40f034c15d920580d607d2901cf6d2403162c7b451ff819a))) (q (ReplayFast.packedGroup 6 0x110c2c5853d013247642c152ab8d7e49e2954c24500e14a9e0dc9180a54b01cc0598098a54703ac08e52a180ee0314048529f89d20f2a94ec23f20054a6e23b879d0f361e0439083ad00120262421c0e302392106421884100e14a6632986f8a52f101c2ce8538859f004400c807083f707ec1675295801e005c038529381ce0412948c3e7087e11da947c39d07791f763fd87dd0bb91e1e02183970f0d4a3632785e6a01303cc0b0407d85ce402203dc07b00fa18c22e4c5c907794a2e221819901314a261418096a50f110404c5285833a46da8efc0e523bd4a0e34f86daa50304dc8c0527f8952142293ec035019a01c2228c45108ae18c293dc4070b36124a3bfc3e5072e0f2c1d6877f0f1549e632986faa4ef0cdc1a587eaa3e71ad41aa815f2059116e1a291f2852f116422d8630851b0a3414b8630a11b019484651db80d601b48ed51e1880a478293ac06900ce0efc939c027041d498e01080aa8a6701a4299521f80ca01a429b52158f1a41ac00283caa3871a8434e820e9e2f09c413b80cf0121341605a91c299ab197c66a4c518be63142087c12501ba043a5f8c5ef17e1340e0628077014d33ee01c803504ed33e6036921499e704c407181048b5f16bc33d86de99df09041874ced80ee02aa675d22b0cc5338e39a8110999f01b46674ccd82d233322d7c345061216ba667c06f0621332e0e081ec998b310c0a78b84996f04e4876491798a617bc62c45af922e16bc2c383450c561a1c2db85b90cf633fc2d0859f0c0a33bc6798cfb196e331467584d1086a12ec5ea8bd10be22f3a662ccef07ea33cc67c86810c4a18ac34385b70b7600ec6818cc507820efc80a843719da117427f826d087e138c671865f1815331667986870cf612d426a81390ff207b40818cc5030e036c65fc12909ca32e608890ad0a3932de34385b70b7619ec2118429084a32e467580cd01223c5c1e0801d00da040c26a491799a60d1448b4cb581ca041a48bc17b02ee05a465c8cbf1996403402b8cb48ff304c493145af922e0d142d787f9196e49d466c4cb78b6e16e46678d0303ea01b4035860919f51fe62d789170ff20d1434385b70b7a16ec33d8cd3199e340c86981f519e601b40358139041e135465f83bf097a32dc62345af922e1fe42d783450b6e16e4939921f19b2341448b834524e616bc90f8cd90ff216dc684521f8b6e16e4122860900da0c4248bc3450612245a685c67b0dad245e48b817b1971245e93a87f90b5e0d1418489169a0b341464c4d098be217cc64d4d078e121d3a48bc5b919f6245c2f88d058bf6327a48bc5b7122e05dc0b48cbf196a332a660c4351867007404847f98ff20d140f2830919a530c609381108ff30d1466087f90b5e1a1c2db85b90cf649cc86981f500da01ac09981390c12135466f8cf30a22145c6198c310be233ea66fc6810d0e140a660c3450b6e16e42de921f24e6333c68190d303ea01b40358139041e182431586870b6e16ec33d84d5077e10d46848d0b1a0a337c6838cc1084a17042608bce9a1716546774d099a121654685521f83ca487a93ac5b70b72181290fccd50b16335a3fcc05d00ce034406b87f8a17b1d9c18b4cdd8d720d448668215217932ee24f9152996b00dc90f45af8cf616bc1a28687197649cc6678d03196a07d409c84d50a9e16e42db860518ba314c62c85ef19f5333e02e805f03e932ee65d806100be0c440f28cd2997716dc65d8545199e324c2f78c88999f16e46474cbb8b7216dc3028cba998f15145ce4cc3880203442198492997b206c3b38318997733640b481771976333c6618057201932de66e85c119d532d668190d2996732f465b816902ee32d492a8cb2997b05ec0b78181198e495465e5273a4e604fc02e81f4997705a465d50a58dc2302485252739a06216a938c149172d32ee667817702f6330c65d921f81ca01e481a4d0380ce034c06687f89003019c0fa45af8b5e328a316c14f231516be64185b90b6e18146508c9d0bde0d0c5d4834515d60cd40a78ccf02ba16bc63885b9194216dc64e85ef0c0a333c31c86810d0e18b4813871b1a06071c28483c50bb21ae45a2471b86922d12316c5b9194218e434086250ed22074400871a8b5f0b0436985b7193a1a642dc8ca10d0218942d7849f0d6e18b43fe856d0ed21c6e652918b068e1bea316c5b919421adc24f85ef0c7218cc368867b0b621ff438d87f1216a1714101862d06862ea40a792708c5b18b490f8270a4e31ef43b4853f0c420c7419a86dea4df035c248526d8c761aa4816526b8ada156c5c55269971215845cb47178e2e1472933c1ff059d49962e582eea4c7038c0815261895a047292fc39b077d1e0e3c187b4a4bb0ff429b44fb89f613f4346525b81c604c408e425d85960974195510d8bd644342f252598ba608fc2e5525788ea11c45115255827a40322e1c6910b85494e023804503ad494606990d2a29b0d54174914d1039493e09f8310a49b1ad4816524b868247ca924c34122dd1fd62d987f48a0f194c283524787b245e492185090bd6427c11c92458046087a0f3c23103cd441e31e85b30be6441a09ac135023d118623084eea4870f6436084fea18b1acc86252418bf61b12808c5b9202148fe0a88e64a47b20743e386c4a4774204411902c9fc71a8c7f1523986aa40b291bcfd10d89) (q (ReplayFast.packedGroup 6 0x3bc2121c7d90686095436f867f0656090c1c04f139e2e01e413b42438686410438f906f096a095436f867f066232d4770832b02aa06f49a693752376090c11d826b057649d406b843a848717ec1558255068633ec2d78277019e0aec02c8f130486080481f90130c6e1fbc2608e308fdf18cc2fd87ef0b853b865778e19867a3d7a3f7c7ef0cc51f6681d820304aa0d0c36f867f0662410425a91ab196a38643198ee1055e29fc4fd85fb01f60cf42e287d905b13b861a184b504aa1b7c33f8331196a0cac7708381037a0c240be8ede9c332bbc539833d01f60abc70c5379882e41729bbc62708693dce25a8e23098212f47b98f77077f100c1df53759c4605dc7775373a61e0e2c386880e9ebf03ec7114ee19c3212f47af859f1dc14dc67128177097a3bc42cf8f7ea6cf3ac40b68e24a6cb4d940bb9366a6df18fc331536da61e0afc403875105a940f6010903ca6d70dc499247a180a61e8423b536980d201b40f65367a6ca05b474953659bd205a46fd53638d5a143c36453618bda080c2e6535f83b60b541c687510ee94d76754816f02d205b46aa8edf0212385a9adc54915c94d662a48c68a6af095419593558cfe1b7a1ebc04b07ae00a29a9c46908754d4606981eca69f021c03c8436a69b154c2a48be4a697011c02281d4a6930ffc99c53478c0608ec2e653458a92325a9a1c54919294d062a48b3ca67f12f46f5533d992e30ac2b58c7aa13f406484f8508a6770eec99cd2590c16172a3d4c6ab0c7217cc2ed87a90d8d4cde36884990ff54cd63e093338b9a3f6c2e9533184d217342e9840510314cbe18782f4a20f1a4c883532d8d521acc61b505d8cae4172926c3552499096e12d837106654cae348930f226244a27e7c5fb0d2218cc7e3926d0556207c7e78270a6530ffc306520d8cf24832993d327069e0d245925327970e0d5457e532584b6406a991c2af1f8d4c8604f845ea63f038c08d53018d6a205c384902d0c3241ea074c03900c200dc02f830f01d13fe6014804b2601121e2438ff8a63b1aa498d4743803e1d0a98dc5fb263346649364fc78c7618cc93685fb1f8d4c5e5c1814f18814c562ba81510dd21b9c30c86170cde136a989c3ff07b541d61579074a6231a64987c5fb25f1007e00f802302b54c3632482af0ef61ba2916d22d0cc541e612a9078a617468c9365309937615d4620530785820cec89e4c518bf6314297cc6af0d8d4bb619c92f88fbb16cc3ee51c78b72471a8a2c4a922891e0e1f787828f0f0f943c35215808648528a6c6a92299474e1ff91d2a4771ad491d526b80ca4772934c3f325d9160e03a8582836315ec0d85157a4d649a2089c05f0225187e0719156862b187c18a52058d4a481204dc40b013519b630a866ca6031934980524d8c76493284bc047212d4a1e05c9286a51702e494545d7845a175a881c6ab22051d0609b87408bbf0ffc2ef529782824a5a7dfc41b1f7d477e09e91dea3c308fc8f045c9880a17228b3c6bf22cd170e31985c28feb190c3fa4ee781723b9a8dac0c32369456e2be915a8fb704943ed47d78d621f5a3e9c6d30fa5042609c810885cb00dc17252f1818a4bc2982c13923b9497e1fc925e99db031467647138d7a1c4a89ac6a5226944561fc9114a1bf0fec86f42f987f20be2981c657014a0aa291dc36124764082980c6bd22194b6e19b82af2605371e0c881951b8d0b2616492daa18705cc7114c478d2a430a5e6cc4b0c66311c820834316fe4c04625845b158a18cc6239305189e313434a904106862dfc16083350d3a16dc31a8bcd0c260c5c3b487090ea61dcc861838b04060aac15785d3148e19541289169086209ca982cc4b0c66311c7ef86e10dfd4c0e1a5922324ed4c061a48b1ea5ff076c1c652fd868a45ba97dc17707194be61a7814f24760c6a97bc2510541183e307861323914bd6205853a8bd319442f4474189f204722e8c7fb0eb60bfa175c13b21da0bac94945c18b9a0efa1f8c6a30ba10ebe1f885c10122108c1d7874125dd4bce20385369a0f0cdc68352f180ee473c053c657014d1c5601f81290e294bbe11685c103ee0812120c2410e3e0c3a976c58f088611da975c30b08ed4ba606a81f4a5cf444430252e5853618c2971c62904e14b8606a90d2a5bf04f429d4085810e021431852dd81aa124a2efc5df08a60f7295cc0d125714b6e1638028a5b3090c30652d781ae123211ac1f90469122e065848a9a0f0b0493b8d0705a9451690c84d509a6451428250978266425a3c1c78307594b5616382c92095303e2dd85b90d0e1a0427f83fb07b915e62bc89cb136615ac4eb45798af2303c2b98c688af315e42b78c18a3a304e40f642a780d2474214fc2a70c520a7a0d8c1b10e7e4b4e4118ff6a5a3082410052cf8b7616dc1df50b3818e42ca883c6b70a1e441a7dfc08d04ae02226eacdd51f8a11047df529f87da0e5c21f929ea59b0eec8ec839d08b9479607991e4a5973f8c302480180d62002964c58b0a7a15fa963c06b00ce07b210bc1f7042d4b168f88090a5870064008813d080e01c2960c3fd00e14a1e03a9286a577034495d52bf87f611541ed52bd884611da95dc01d257310cc04852b7830e07b295ac1410a754ace16880fca563050493e4ee182ee3b82957c1bb10211e0e3c1851ca55b033404851d987360fe41dd45838172) (ReplayFast.packedGroup 6 0x125c9b993db8da61d9c9ed53f98c9240b29f4c64927d14c6e354869326363f7c5d153f7a7e64fd62a48adaa7e7401437f92fca7e30d3c35486cf05820cdc336922f27db1da49f653ef8cda19dc3fe908127db2074919466d8c3a19b2845d08b0a7d4f961ac8a1698474f94611857d0aea3042611cc850ae6308a9f5c1d503a201fc05553e98c8e28ea9f3cdcb03323c1a9f2c9e1139a15c44d653e3880614ea9f0c5030a0212bc1ee53df99da073a536c34b14d9418632a9060a6e7201c9b151f780d247da802c45b26e6152425a900515b54dce22d854926e54f767d28dcb03563a0a9edc6730ff54f6620083c2a00b03ec19e8b970686095480283091c4632d419853d786924ec4407870d07194f568d281f4a7a70ddc93c532586824c92898d13106294f4637786f126db02149b653cf8eb21dca9e6d1a510b50f5e1eb910ca797434c0a080690a754dce3498c8115b60ce496d82c126e6296c3ab880f26c6318c9de89cd069a4d7a9e4c54917bd4f1e1a1912ca26344c49d840818102119a9e2c3dd0a014f0e9e193b0a6834bd42059340a7872014912c6af2449179632685e4a3731ab48dc8802a78316bc8b4536f855e4dba9dfc46908bd4ef635f93b2a7771a742e953b9855e18fc33253b7807600e42e9532586e64c929dac6bf09fd4ece32a83770df54ec635786c8a75f16cc32184130c4545b62d9916ca75b11f42d246738c3a19cc18b53ab8cae118a9d4c5ed0752172a9bcc47d26f14e9e3258622a74b012402585eaa74718bc13953a18d5e0afc91745db8c7217cc35585daa73f17cc35586c6a737283c509917914354d162d9939a810f1bf40439344a687019461950c181ce041a383c7490e0d009e01280272181021e37e8087268548c60a7851aa17b05941c6451b8696092c18d4315869244a2006c3390d261abc161834907161ddc3ba875d0f8e1d9c18086c926c641ec894851b049a093c0a3814b062a044424d800d0e69198e1c586630eea184c85e48038d26200a331c38b0ef21dd43e787672462198a9c6c62106354d8e3499362a70718f47f85373858246329b8c3ab0b85311e19b8c469ac701e40b048038d5a200a212cd65084a358a9b6d1e502c14d1e036934180d618327f9c6330bf619827f8c46d0cc1339630d87fc819315245d040878dfa4d0422d86fd01920d24043833526b64e3407c865b82d20e32043c0c908b60c2437e80870cb609441a4869320823394101827105560ce49b9838b271a2bba672c6af0da61a4c1218aef066e311c7f88757096e203c364465b86920c241bd83391ee111260a789d681931bf43498087161a4e0c22d8aa906120afc0648ff30892196c67283350daa09a407d936d05aa2ec43ab85cd101e17b497c4ce588b62aa425a80fb067a388c65b8ce1996a33cc0e8465b810e1bf422d8aa9057e1abc25a8ce519c20cf49178777072605dc9ae8cb51c2d1126128845b15520afc35785af0d260aac19e80fb05aa1d543ab8795101e4be436485ed0be6197c32d850f176e2e5432886c122f218c415285e516f2103404983c508913fce1a3845b15520afc35786931fe62edc328833d01f60b543a787570eb2203c17f92f90d9208442f685e70a1e1b045ca4ff388b62aa415f86af0d2616cc2f992f9100e4cdc5d040c9810e1bf4586830915520dec510847b055e18fc66e8f5519d62edc5d8869d268e0aec06980c9096a07547f99370a707021c37e8b0d132e0d4c22d938315514e761bb8712a7371adc3fe539981f6341a9cbc70d272b0cf41c54ceb8c6617ec6759310a29f1d2c3e782870cc608448a7522384960abc9118316a727193435e85e683cf194c8dd40f9a5b60cdc160869306924e34894838b0ed20acc3a9875d0f8e311c16a80f903cd4e4636987bd0f861ff4840861d063d12e619b82c1069a1a4c357938d071a0624180875b0ec61d9c3a8880f20f60b5436484b906294e36357833705821b4c3bb8775245e1d9c30e907aa45f1a4c91741e78d5e4be40f390ba9f0f051c9c64e279f0e389a8ddc41723754e3e20984daa5cb105c97291baa71b0ce41a681db24254e2e34983ab1fa34c3c7e885c2a7131c4c30253878422179a1cfc39f080a0eea9c2c47d0d4b105c21b42f78d4a0bda8bac6af22e9401e8d890069fe3339c7f840878dfa021a9c1c2bf26bd3e1e25e84c11f0d4cfe99f8eb4a6bf1a6c07d833d26bd371e6e393829c4f389c25d8e2ca7073be473481ab1b59371e6e38e7f03323642696ce951df206847344d0d9a9a34340d58d2ca70304ec8ee537f9dde060c6fe537d84aa0b1419f833099bb17cc66e5127867e449a9bdcd611c4a05ac7585375882614fa831c63d20c54d3610a87a8a37711f4231517b886218c2770c71f26a1021e0438ee0a00b0b3408385c49dc309541a1845b0dbe19fc1988af5096a32d419e80fb0b8b0c24711408788b6021a121c63322f5021e1219275096a32d41a18309235616bc12a90410dbe3b8433f863306560dc47b991bb0bf6171415582b7052a404c04390051e2e105c9a6863d0cc61fc43e3930f067a2a4a9a6c33d157d40163a191c28b8b0d0c12a86df0cfe0cac1b890410b5e40ec13a820305de204480286050b8a38c485a84bd101a1b327b9d03d1ee549d61a1825526aa0cc2837c07b01213d7e0ba81791a3d1f667b88f550712)))) (q (q (ReplayFast.packedGroup 6 0x146488b880d0f9e003419a833720821b7c3508ab915c22b7424dc63d08e23fca07cc2c30d5e0d242a48003010e03e419c849d001a1a4c30a907709721d9c3a8831704964bf424d44b9a23a1abc3ad8775100e0c041c693b10216076428584b90b5518561a482c318ca488c30a44b98d7e14041fd93e0893750044fa40f985861abc1a480030a92021c481849d0b0e1a4c3698913192a244432d82d101f20c2425c8cfd27423e5c3b48581062e50040a5814d0f9209343a7870309361c62481c3370cb74bf4572400d801a0c8419c85198a2e1a4c0f293d6893b1a4c9b9400d801a000c04383490d261abc16186d31fbe1b7419a849d244614647f393730c2b29448728f87138114666458a650b5e1e149c58be4893b32546438fe7223a16c46328c8d0be246e2006c4990006021c1a486930d5e0b0c36e833527b61dd4403838d2762076428585a68007000c34983610d5e196c81686150c320b0c3698ff500061a4c1b0865b24da1abc1618903120e0ce400693ed26024fbc3ae87c70ee6127424b830105fe4ec41c6822b0a322b7a843c6c12831000e1b086af0cb640b431b93372092421c93694250006508c6208c572612238c52588e10ada029461a86c107b245e42f5845f08ce102411c821d0906107c038852b1fdd000e1b0865b210e49b40018c410ab6312a001c0030dc25082a12c3610cb649b4357902d0c8e3004a11c0030c0d508634f9370a83f0fdc38b4adf817e2b7aa0ecc3b0a2230b210cc3390431505e129821e8cb7208c386881b0ece0d8419c865aa73f0e6c1de51738ece41148b945cb8d46172a88bc6930a2e4ec265cc6a3203e0ee42f6911709a11e460948cb888e711cc2234305808200fc18243cd8f220f328b9d1730a7d4c563138438a4831a5497c523b828e274a8cec5c322060ea428584d0a2071a44920505d8f8e4fb25e2c47108ea2f12810c40309b1081632b820490db195c052821123391eee32b916a8f6f1eec7f093148e934204411876d0e16127c2b686eb0c2e14fa3a2c5030e6f1b0417c44d78952148c28085030cf21b0417c84d680070cd41b08003260207949074003868a000a336c5f30fe9000e0018695066a0d84357866d0e8a4c043b9838d0e6e1864816881b0ece05a48944737a04248ec840863b0c82208c39b90868e8b000c34a833506c21abca0b881b10461d9c386865b8cb644a239bcacb15e22ba4570856d15aa129e25487368433053c8944205814a0a8a001c33506c20b0c35793ed0f8e1d4c9f78495040a1a7c00182d50d9203dc28584d480070d141b082c3066a4c043b9838b071a02fc35793ed0eba0bfc3e393b1060204a49f784e1007e4be411683f7239219b42cb851d0e2e1edc001886d0e924e7c10c40058a3a1c5c3d78005094d1cde2919242840b0cd41b082c30d5e4fb43e3875d0ea647243708313283a0b4497c82d505a6417418486c906020bfc11681f70b0e144437f8f8306fa061c3ed87370e921d1410c91030409507619a86af06c20b0c9f793ed0f8e1d748e4866d068a1abc4f88acb27624be418082ff273e17b4270821115925034560505d866a1abc1b082c327de4fb43e3875d0ea6472433692f905aa0b4c364830105fe08b406e812507ee13840fb851d0f6e1ebc3a4872f04320444320905c95bf00fc09389030e0a3e1c3978c308cdb1a4c19a83610d5e0b0c98093ef23924fb433688050932125c3ae92f905fe17b4108834513ea2b84568939f281a2b7aa0dc517064150661ec8508a82f49b481694158c8e2af2a09c6470ae21baaa08c6470aee1baaa00c69305865002a07c2510545503636086510bcd502e2d392f30b5146fe15591bea77f0f149df8664a813095413a54078be61f5aa02c6572781500e0a789cca80303ec19d82d48c3715bc30d53878c9a1af49c353f9822a14ea9c8ca550872100424845058a76141299bc36b27f119b61b082c30d521b4c9f6866d274148de10a87690eba0bfa88cc40f0cc2446422350cd8be61f4c84c90cc8c97092c32542a19ff60a827fac499266e1ff440d8769210e14f418f47f38bf648dc2e145db842a176a30dc35f05861b4c24c8151272214fc310861b1fea1fca9c8c35f058605449c847e98d521fa29ffc48f21894596350834122c94ff631d90c4a75302140b051b98d26125c8dc52ad9fc249b2401c07925591e9e28784970d261e9c3e38803098547261b2864904964722401d3a9100541760a38367197a40b2672c0a50cae417431782a48fab1c243ea470f99ca14fa325c64b081e1c3a9d3c413274d4fee05281d4a7ef33b40e95233902e1c2491953f38ada270a64cc5fb1931188e3198622955f4fcc55753f583b627829f9cae908da2aea9f4c6bf0d194c7e01d80371c4d0b7e16f868ca397191c20791ca826304c498f510d87b21b04327910ca7930d649fc43218aa60c829b8c6ff0db54c6e93690cf26e10c8619093c8a00b15ec631432186420cf49fb4cff86722a7a190d3f30612401498d93fb0d9e1aa49fe835527fe4fd4a008cff19fa3e0c9d08321103a0ba481686370c62105c611837127d1500680286fea7ff4fcc18490050dfe3dea98dd3f3200a1a4c9fd86a927fe0d54a0093f10dfe4c6c5d35401953e2b6c161849927dd4ffe9f98a8927e22c0a9f7c6cf27dd4ff62a48b32a7f740142a48c84a6e7) (q (ReplayFast.packedGroup 6 0x181c1378fe2a60f0d34983541986620ce45d45381855e0e2a989c76d19060cc45d48339029e0c545a246718e1620843e19081069e19c285cc5eb0bce0e84989471b86621c6c5d4428786ba432410a90b9050d467e74181911b9540963219024a1ef041c65a919e99771afc35e8c7119763282198c3430661171637f86dc8663181c22d8aeb189a03ec198867f0d0a1a2486085c48663116c5758c4d01f609541988cb50b8b116c575833d0b890bde19f937d058a0bdc87b8fe5270150462a58beaa81b1ad45a2540183a201fc0ea50a39812428a997c6a100c200e401b805f265d39be0868e6ea7db262c0068976893b07bc24e53a7a74e14fa9ebc5b10c961fb47f853b18cea14fa91ac6ad0792190c91a53a78f861cfc0db4ff18c7a3fc2325c6d30c951c4605b8710a743003458d538b8c5e10d29b9c67d0cf214ac08a8502a16706ec8594c198ace30629b0c70d19f94c2e354930a8faf17c43eb535b962e000c5b7530ba616440a91ac5f124694cde528857714714c8e5bf8003163d3fc62fd8ff0a61b4c342cd859d1e614c367e5859f1e494c061aa8976a5f718ec3248a4aa5531aa43f491a3220549a61aa82e8a48f05748eb9408941328241b08a1ea47315c44d846718dd21b9c30c8670a46f092c9d3461b8d76186a901c67d0cf214228ccc57120a9279e2f789e6a30f18ec374514787fe08fc30651338c9e491a5fed3c91fc2146a5dbc6470ae21b8a5dac3750ded2ece1b68b0a974b1aa48cc87e8973718f431f8a40922f314448b4b8f9802300c2fd8bfc8ccb2e6c33292029703194c22e46659736199491b499186b6432c8c34665a03a19944c88bb30dfa2edc5da835b24da208c38681db228d2c1e35183b9087649642434aa3812a0abc6eb88131ed91fde20492a88ccb2ecc3328b8f17361fdc5db86b30c76431440e87c7154644ca3fbc7f7174a48e490d8b80954748e45c08607176a2c1c1a28aa3240b1a543634b07976a48e45c08bb30bda17ec5834bad86b24c32583d01f1759199658386649fa31aa43714b078fee2e949028b070a4612a434f84d117660ea45da86911fa148e62a48b9aa46f15145d252059736480e2a48b80a32b0abc1c75117828201c41fe840708bd33ae35a923896c714040df845e8ccb2ed45d69041066a1a74332881d160e41ec22d8aa28ccb19945db86a9232a40b41aa8b06943712c40b046658d7e199437b86fd174a1fde2a28b9a8fa31bf436b4665976619945d293bd14360abc58391950dfa2ed497e8fdf154633ac5d64665a77a0d1c3328b631766286c1578b07176a1f443ba88070716445c19a860717011f4635787d10fee2e04254869f0c0e0cd41c587770f8e46745d6920520f62a8a3fbd1172406203a332cbb3277a286c1578347232a18d423a86650fee480e38681e5072146565d9863b0c7e2edc9de8a1aa267152c5b150bd80e6025a83dc6950ea61f1c8e29361248134061a1860699fb0d4c97f4cf782724032489c3871f05202627a845e8eb335140c08dfc896f12dc9ad470f810e1b5a33bc087064112de3498309057e198c15f86930d5e1d3c3ab880f2762445c19080871a0233f425b87188cc70cf48c6461380ca040a2f4cfe30772480a1dbc5ed20550ece07b84d8860b116c5724005800a44cc0f1c6ff2039038619a8606800b44cc001845b06720d2416186af000a19a434a869115ea2bbc91189fb04a22b94161834915ea488c4fd8f8712de1a7c10c814f0ed21db4384875d0e161dcc17f838b04220aac1028abf082614fc2b5854b15b2244c559400588b60ce4184858706920b0c00686d30d5e3e1c00287690e121d743e38773060a0c0417f93b125f20e34094822d07ee078c91b84e509c233dc3fe4005a266000c22d83390b0e1c3c7c389d70006161c3878315192a41ec12483490ce6432400286070d3e0b0c36986af15ca29946458677092a0ecc9d892f90a16038426a821101ee0bfc8ca82d48767201c40787510e1a0e6685e82d481c317b42f9902b21de324413483b3076e50342f4820507b500162c3870f06920b0c00686d30d5e16c41cc87690e121d743e387fd0ee60c1418082ff27624be4070838d0716049c11583f709c2078c00243998b0e1c3c1a4800305861abc18a907b029605343098619049a325498785fb048620344038805101e198c018822f216a1f3c9ed87590e1a0acc2e18661060a0c041c6839907da049c404513189ca139c29f86170bb11c3e7c383490586003436986af0432053c3b4876d0e1244c43ae87c70e161dcc182830105fe4be41c6812707ee08b40f19237093e139438752378f22000438b51b98d824db2899c00d0006426622d8acf2356311419c8349058608643b487090ea61dcc97d82d48cef1a5433b87fb0eae201c16993610d8d1ede1b387b6a0f30d649915063817249a22c1c1a50b05044e02b81129feb1acca084ff38d7e1bda7d7c34320f139062cf9250990f400c038804508bd2b7e033860c922712a429190f492233ebc70481811a99176e86490990bb5241e161923721910d7e1af89568bcb1af42f2461d8f7a1f0c3fe90810c3a0c723e4c6bf0f91240e2a9854915591f26379900b0ded146603685188cb712ec720461580d244ca2d5c0a50ec91466032848c897303b408c449d83c23cb207cc63520c500362a480f90642) (ReplayFast.packedGroup 6 0xf2a3e4c403259d1e6661c8c050ad631123b1ccd919aa33423b0c6150ebf101c248474b8e96082a3adc4a9206d1d2e1908c4e8e7f05a40bd8d408d731ae4706817b1a551ae60bb86b88e7b101c84946bb8642082a35cc1811aa11916470854f1235185e20292cc8bbb12a429a44118cf219f410943cd8822226402b804b008a016c2ee85370d3e0f34445845f0b361b5a1e6c05700b6177429b901d082222642ee88a3112622a41e6850b0dfa22b42bb90332552207444f87c720823f5c1a288628bbb104444c8523111e152444b454788fa117a290cdd3088a3ef2230cfcb1f8611046eb44158ca6105c23344118a8a225a1e6c6a90d5622b418186648703407429d436d8c8e3f4218cc05700b614e2181c64d0d7a4e92174c3fd080e1172156c6a926310a2601c929c850b12dc62f4213808e012c28441df8d0a427a0eed40506f506de1c483871f3506d602592c083670b0c1a486bb042a41f448340539926151402941b1a362216a04ac3390f6d014e5a880530a92324a029cc5d00a634045dc4053812a1f4c4f48053184e456c40d87671926054418c4053812a1f4c4f48c930aea014c63b85dd03622ee40d98cad0c823fdc40d8767063106ce641820a8363014c63b820b192606c42a38cac8363025432087d313d202541b685dd0362195c64985751fee208439e820b19261f4c4f480950aea076c0d9809323762faa0d8c05318ee025435a820b19261f4c4f485750dc229ec8b888230702320c3b182151959014e3e989e9192605243e989e9021a324c24f809506da15d402981b7274e1cfc30b92d280a71f4c4f48c93093e02541b685750126014c29f870b10420ba2029c05314f6195c3e989e9021a082c649849f012a1ad42ba840d0c2e10447fb8bf3103a11f43d5846080a71f4c4f4810d1926127c21e80950d6a0db42ba893b127219248b8881d103620843d590450e7a452427783e9036a085410985dd036214fc0db80b5025e10541e68052836b02543e989e919260db408686b50aea45c440e875d0605025665887c91772025453d820b0dfa419a04ac095041632c43e48bb916a206d462e8087194506d625a87d313d20d5c6498c770ade127c49d893922b204343228af306120afc180875f0eb61d843a590450e7a1eb48a484ef07d20f1435c8799036a07740ef85210f6a41ac10982ad05121864142479999261f4c4f48c770ade062c73f919b1df11ae664987d313d215bc24f853f036e10342098093184e194c23346458d421f4410545dd8fa62d1204accb104161afc04a8c270dfa205204ac5dd0fa627a410587c9177232c48b38a7b06ae324c368809518ba021c88e8cad16a216cc35c82150ba2492457945d1857e1a6c2e840958fa627a4105916714f60254649857308260d5c35f9059021605249d345dd8fa627a410587c9177232c48b38a7b06ae1afc64984950cde19d424c8c5d0a46416408585dd184e15cc3cc45dda76a0f149218cad16a2085432287e50bb91e6624a820b1962324c24c8c5d0a464ed41e286bf20b2042c3e989e90f922ee48b38a7b06ae02548b187990e7e05240db47c996a232c416187d313d20d341058c9302a20c4c37e911d0f92457463b849f0ade04348b9875b06010a1e32282868fa71f4c10547498d661d223e9cc9d1772324c0a787d3069e2ea43b690810e16208c38d8c770a962fcc82482e9195a15c48af8c2697530d3c8c58c708fa732c43e98ba90cf21f423e9cc9d17720ce4649814f06ee2d4453d82c30fa61da43a986fd25fa407436b8af318ba1a3c8c64ca58ae23e02651cc5d25fa0d0c12a8af3061243dc70c4ca186861b72331c69b0cc532766498d010a923172641cc930a8f129c8af8c5d0a8e2fca638c45b15e50c66161836106720c62626c1731add30860c58dcc85d30ba45a8431f8ada127c3a49173063e206c30c86ea97d7152c5f9476386a21d8c85d912715e52ea665886fd0ded2d164f4814919252bae24f937493bf105c9d5420b8416320a483c6b720491f7624b86b327dd0cc635c89068417508430383311752053c1058ca5069e1f746388beb19421b041a28aeb23161da4840875d1046277ca098c2107b2193c2f5821121762d125f5c34515d6082c652833117521dbe1a7814f0ede462a535c5b90d820f6432790870d1a17ac076926693bf082ca068ca4923f107c05184668fbb082c65293130e160cc45d4871b869e15b4359849f0672053c29f87492719082e989870b06622ea438d8c210826082c53587dd13be4ef4a118c708fbb116c575941906622ea40a8834d23161c243b992fe841750441988ba90696092c651871b184218f420986d32832082c64e86230ef24e02105c91f123a1a742a48c4d0c0e3f8c1dc820b04de4b0c21c46238b62188a38dc71b13be0cc45d48f8716891c6e3298ca30b5e49641988ba90da64e745a282c30e3629ac3c293d3014a09441bb93bd26062fac35386bd19760a9463882110c6a32843f882ab093e4efc3ee471b99460cc45d48b4505861c6ca0c9222a847127c2b5814f0a7d496692c9410a73b18fc31c8a6b273a328292cd259284315246265259a4b20ee4a1252598c0e1a3c48f891d2842508c64e925925873f8c20d862b041209bc81f84ab0876134426c92c301ce1afc153542188725084a12cc9d28471a6422d8aeaa843))) (q (q (ReplayFast.packedGroup 6 0x3c02e80350072018415d827880270d14009403b86920cc201bc63327ad004e01b8d41001e004c0308063043e1e1c01d405f84960a1a01dc0e907e200ec030805f062203a46a080630a76191403180610c123e6498f89168077003c030834300be0c4407480630daa21fc29d803b263e212c43292db11c11e1e32686bd0c1a179a2f8cdfb049306046a14037849221d412482d101d224840f2805f00ba07d401b803500c20c443ac40e981d2350447f879f203a152446e40e98f3e003c0748851203a152442540e981d224342f8854911cd17c63cf901c81d3003c02e806105761a442f882af0f3e00e4074903b203a21bc450939911c117c63cf8d4104920184031860d108e24f43c385f1223a24c23c3c037006a1e1a423c5fb1edd1e7e6a08249001e017401b803500c2018c37e885f1256250c49e82bb0c1a0abc2fd87879ab6060470f45bf86ca1faa124c78704921e7c07485be8f3f003c02e8061057600e481d42498f0e003c02e80610576092401c90790f3e40ec46c479f84921e1c83c8d4125b603a4434478784921e1c82688868f0f003c02e8061057600e43c3903b114d1e1e124881b0ece49dc07488728dcf18cc1ac864920ea40c482445bf8d520924450886f09db0cec17dc2c1239100ee030805f062200dc01d8e27111909260078855001e017403082bb001e214417d863b006a00e481d8273108e092497642fb801e1aa442c402b82be1ba200ac8170e9d003e00a802b11d200546a080e905f6003c030805f062200dc031889d111a228430685fb01f638c2007c00f00064fc443e42fb9a82003c01a803910d2094413988e910de0aac17d886081d30d1407442fb869e3f1a015c8e70a92243200ac0370076134c2858d410056003c00a88ff120a3404985834f112900562a58014805700542a5890c802b0fc40078037006a00e401d806100c6005445c8fe309da24a200ac3f1001e0bec00a8d411165005625a86e100be017401b80350056005401c803b00c2018c7f184d3087635bc234859b08fa183449388f107b6231c6bc930d1fa6393c7dc8fc3025602ec300878685f70fc40078037006a00e401d806100c616fc17d84ed89a610ec6b7859b08fa18342768f3d1fa513b637088bd11810bee34885b1001e1aa4440850b0a460bec4029103116d0bee457800f0d9e205c3cf88b111da127c27686e70e320bec43c4881806e00ec26946778ab61fa21f8c69f10fd0c362b2836c801f003c33b830d07e222ea43fc05f006e00ec031887e87e3017c01b80350076018c34f901d09a6136421d84a90b3614e2186c00f0cee24f403080631a8218344a183f111020b4402f8035007601841868f89085635aa440c00f0cee21d21f8c05f00ba00e401d806100c617b42fd83f1125921fe269904f09b121d647c88748023004421c48778b62426a41ec1a5033a39c234bcdb50342363a33bc05f006e00ec03184d30cee1a5a417c55d1e0519de33b86550dfa1bca414c68b09b11a5e29c84a90d3e136233bc0370076186e33c868309b1046674c91911cd9004620b8490801f222445588890232004400781608233222408c861b111a21f402f801120ee439408e88d5105e043491f88d68c3719dc453888720ee439447b883d1a8224a448686970c3519de02f806320ee14dc8728829001a19da414c05f0022047401b803510ee2244414850f021a3794698816b1cbd19de01b803510fe143c2a6cecd1c9a05ac6bb41199112046433b88a7110e021c48e8881123a19542a688b9082e4f02440c8cd00be017403185870a76124402984710b0e017c02e834911020ddc0f9883d03c2159c7924881806e00ec7d48fad097e38f233bc889023219dc450800d110519de44481190cee222408c806100c634b430685bf110134b6444811900be018c2c3853b0a2e00dc01d88810bf6392c2608fb49103220400688d99a822272440cd411101046602f801100c2375c1bb830f02321bf4417805f00ba23640f981e11a59375e446887d00be00dc01a806106920c3c9bd4889911233ee1a1905691d30d0c67d488991d222244a188f9096d22ae44488e91286003445548f9928622249978005058a22aa476c8af0ada22c2468c3dd0a11231e4968577118d23064768577118122f645e856d0ad6234245ec8f90ae222f26b7c0370076148c2694d418d3a4eda67dc25119f5336602480450c5e189c1544cd599aa15d42be88c299ab20b42b888349977032c65d4cd187f24e7a0fec21f046a07f4139425b82aa0b3412d4cbb87f611542464cb181960fec22a926307b932b61ad834d1441328e3508308993b46843509292898f131c266868c9927142c641c4690b450cae195816098ef18ac21c4c71872e0f2a087cfe9021d31761f98477212a14725f9c0df0f2116f62de85bb008a01dc5f94c2788aa0be25f9c0290d0e1a240df81bb01e92fae21e856518452ee606691d0975303340a081ec96a3015c0fa467b8d0e19ec26a4b458b3a4b82579d0a1214929ee09992a693d318143b1484585fa211249dc13d080e14e249cc13925d1246e28e941b0a3d22b61aa89fc8ef71dec82448a38be217bc029489f86a60d244cb489983ca4fd2224c1470891224e0a1830f00de14ea447cb8721322c92173c2e70611222e2c386fe90c705540ab90348fcb083c13947d38f12) (ReplayFast.packedGroup 6 0x51c0a48b8899c7396c74c81911b41335666a81a3031a067c6c74cd58232062c0c48d92907b1a5c41e8189031e365a1d9c445076532760ed89ac8b27164c7684697993a20f434b4c9d9b36394c0d58e9c990f076c0f2896698e70f9c21f83b298e3355470b816b1d51314e68a8d8902d6368a626c461088610fc6e84c09876200a25f9c60507fe0be499c4beb830a35425d5c16d1c192e6e4619012961b169c2d187f7827e03543fb42df8d420b7a583c65127812bce4bf8af308b625b2579c99513aa053c583820b05a2079418481ef15e52c1e90d805313d61ad431d88f295e7053c0ae8e9495db03948cb400f808a003a452c0df07e62fcca0d88a494eb19fc34584d08813035c204848c94db19c438d470786960cdc383483d831620f2504cd9f1d26064472a431f829e0c7a4f0c1ff0441164e76585931d41250e0a78992928311244cb493d85820b0c549492d858224b249bc35d06ca2c4a476d32111d924864909403131924860a3927091ff248447f89e118e615bc64249358c765052498c9311a4e05b469e493182de06046f9492fa4a6075c0e880c700e124b615f8b029257012411c807092530b0448a48a18b0e22820bfd1e50d1a446c0b0417982fe05e470444818906120403848ff91fe40144e648ff8aea4fca47ec8fd1a923bfc0bf8e0091fb23fc0ba88fc924f29a42368a3a924b35c471b81731e0511ae031846b174d018e0318b5f08e22d5a491cead1d96197c7694921924215a42b1855d18d1248649089d70aae272a490c5610ab6270248ec91d14da2eaa48ed3e506ca0d84503436f86c62c341b78970923328841ad894686bf0d841af436386ca0d741b189809163302445848a19142156c2b489aa859f4a541678160922f39840c88da491632bcc4588c84922b2a7415f8b00921b2c3415f8aa8920b0d0436f4901867a47ca47fcc4d1c690c6e125836506351b16350834126e10c5e1608337062d17662d7868c89bf1ab481387c722da176426f86c491fb38040bc8d228fbb1a6c16087dc91f301b489f48f7a0421352479c34f205a3f848c548e5a37a2bb434d8c528c83190431d8a7491bf094c96848c988660eea45ac07b25892296094851f215a03a2438c355219649a2435c44301391fae1ba8f5089170fec22a848a8edf41b492f88608487080c1214707871e42dc3f5421780821c1c10b475581a2123239ec4010919171e1a5922285b30b642e388e51216340422d921b114a21c43b789408b8f152448542f783d207ac03842d992020b642a488de85b3181c16c845b10d50b6617b8335006200bc16c8755216a171c4928fdf0a96151445a8919203e1bf4874905b0bda24dc49a892f11e623242b58ba48b8f171c319892e8b8f00c401986990b8d0bde34a8934841b095419f937d041a0bdc789400f801e1cf2431c00f10c516f600785bc836b003c0da48f1801e2c1a477c00f222d23b60078c8687af003c1eb48e9801e4592243c00f090d239e0078ff891c3003c84b48dd801e4b52164c00f0591236600791c691af003c7f748d5801e469a12fc00f04bd233600790e2874b003c1d248c7801e4382462c00f2095230e007903e8957003c25548c1801e40d245ec00f200500a6007802880e3003c038436b94120dac1b28b0a9177490443c880491730a9c93d47fb8b621a6415f87fa8617110c2c581ab08ee0c2c952403987e600e245bc13d19390c7e359831e83bf1a2c0ef48b38c663fc2458c587214522be348923491570c8499143018d5e0c02453c6d1246d0cc6236833091431b845f5489f86aa227a44ec62721710f961f28c70842f08a410b48958c762e6a448c0b321792236350913a85e31a8417842f38d420bca444c6952785221e32b92e491070d2499548818c4e4e42391d2cf0e4521fe360913288e718f4239487da83650723f9c6910fe521e634a922490e71a548ba42438d22090a437c69126392196348930e84330d2410c43b38356049406e84e90f1a338a01cc58f00710b5e35183b91fc6080c10482d7076612b600783b9095a12ac81f808d087107ce022804b08be07ca334c7e9219e170a282c0570096011c02d86790cfa1a7c28244e789ce37520f9c86519aa21bc41b88fd118a104c0f9886910e6415440e881b0f8e4114334804b008e064443ace8708823a22334c8fd106e012c02280471b2e062429f86690cde127c47785010a161b241054873808a011c0cb81931b2d07ce02b805503e521be66a805700aa07cc2a288c3106a0784434c04b008a3c946da84411e3916562ca8f2490cb248c2a2891490c311f4853845f25e2295217ac6a105e9217e21c84370802032c2484859887a2fac611855913ad1fde00787f6898f04f42638c9c8f1b1c9c3c6809900120f2a42ac4cb027a4f8a428c1290b121c5a425c06923d51e4e356863d079217cc2ec8793088d16ae052865706e2441210ec00f0cae1b041ec85eb0b56247c10e904b21c6211e08b85088f3f15dc2be89c08f0f0fb41fa8fb28c8b15dc95446098c7a1f3c3ca846d22310fc63e3875d0d5e490417f85ed270d0cc6207863d088d0c46010802502c10a1e4898efc84f301fc0b040e982520442031c47508da2dc2030c3891b8609fc7a1405d9b5a3b6413f8ede807304b427281ab123642b43ed4035801e011c85840139b8a09fc7a2400f8026)) (q (ReplayFast.packedGroup 6 0x74137826704da1bf415390d30b5e340434f811b0de21bbc03d86311aee02442188fe309b2365415080830152444c1d1911081531bf4153875f21a63404370850b013602b44f28d1b015102b634b85ff01590a8609b8d9e82371bf4153875f21a61b843898e8f0236026c0e8902b239e329c6f28787070e02b674f8f271b6e160c797401d88b616bc34f801d0dde02b4057c13d21f502b600e86f118fa1bf4153875f21a6116c2d7869f066a1b8428580ad1d26020c1508251278209cc18490db04060a8c7fd9113074217b40578c871b8e340457986950d9a201c3a891c5188e25c2150c5af0dfa0a9c8698c7d003a1a7c74980831a020de2057ce1b03023512041c6f1039e0ddc04180aa815b007437786f118fa1bf4153875f21a616bc680869f0a1609a41308e551cee18c41bb828f05260adc44e9333013600dc68d89e70153282457989c3193a276c45789d8806f1a5c2ff8e4a803b31f437e82a70ebe434c22d85af1a021a7c389809b015a132c09e81030ff2039c2e5843b003a0744376879701524f0408c8ca7006e282446040ad8dfa1c4c04d8c7d054e1d7c8698d010d3e3a2c74981d113c602bc13282a1015a046457983db0be6276c2a289d087b737941c38e4a815f074438986fd08b640ac9d18273086e0944057811906120f6c4604e93826e14e493088f69d171bf4389809b18fa0a9c3af90d30d3e142c9988e5503a239dc32a93c10df6436c30d8119194e0ea47258a091d3539de38f91f70a71395609b8539080647dc08f861b276531f622d8cc124aa31f2660c5af1a021a7c9e84c7d8dfa38f4153875f21a634042858713013631f466082651d160a8638986550541330613982511d1531f6389845b1a021a7c998815d0e2650049f590092766136435383a919823954504820b0fe6306c6358c7d0ad6244272ac1e5178d33061848e551de9046e15381370a7239dc201861b1aee1bec0e986271982046a747c07923ae05740b080e501d616bc9f58655276645ec30d4e8ba7d60572725cd4f02de3a7a6cac079201117960b68e9e8bc7099c8bd8e8a87434e4c2f283a10bc51b2e1c38f7c8ccf1b2c33386cc929705dc0bd8d2887b74d944a583da9a7f197c69f4d819d1e36546c08e4b02ca3ae26cad36502ee3652747ce911c7e197c9b24dc59b8a05dc34b4e89a5460752731cd4f0302382a124c8771c9e3bd471f865f049138fe72781811a9d38d644f8971069e260243bc1771c69004e0098f548b9b1a8c2e642a38caa0a8a262c8770ed10ef6262802707791c1e1578706874f00a425583a69c7b04dc9514e359d26385a6d9cf251b66111478d44218c6245ec2104dd9881641a26bcd0ef081639726b5c6a32672082426c83030955346e5e381e10bfd010e0218d7899c738d46fe4cd59332267a653c1cf023217fa4f4c5b913d12d3e0178031005a346a2f7c5ef0bf62d3a504c5990b1a3f224f3c9e70312063c74749e79cc6065476749e5907a28246b5865f19a90f7e22f83fd07bd230646085ff1e4d278e6ec87878f0e278c32f81771c79278e0bb8e3e8f0f3c3432f8f088bff279c4f285f313c517f61f387868beb17f42ff85f5194d0466671811893cf17ec4f348298cfe20a273bc40701a239dc24840378416267c4c68951135a00dc4ec4e558c0a3be477d858b178d2306031892713323954105899f006e26b207ac0f51181009e2dd80269ad735ac6d34d77818a01dc6bb91ce99ab33540c4818f1d113b1e0628077239e02ac1bb92f692970abc4a5846d12913aae0cc8d8c9d533dd41c48f569cbb182c302823f0ba50f7e329846308be10741ef4cd59d8e065472e4041807e010264cc0bf1931046608c8cd51b3606a47294e4f9c9e381205bc0b719313a6e10589c30d5a082c3f989d8832706240c981951d853a4e1c38e249bbf4aac35f87131d2504ae0958dde9d270be42844e919c0a05b474d4e8b8b5e09bc13385cd251e18c2743c22f1da902de06180b69cef4aac29c4e75846608bc79c8e5fa4ca08aa72ac9a108ea2762727cdfb0cbe382a725ce170cbe38c21edce2b02e635921d0c3a107b5391e668839b1389010602180411ced00f601f803c9b1f012411b8070807b00f46c74bc5978a2f1e5e3820a9c6b04ac0928e689c3f01240384ce399aa338c0cb81931b190d7e1af8a0a933311d423889989b733a846dc819d1ce9386e7028d7f1c12160c6f34dc5907a37126e9cdd303223a2a6efc1271bbd36fe02280c500e1282641e8a0899333b9c8da8dbe978f17cc64c4bc5978e17ec5e24de59dd6387c0b28eaa9bb7102c29c4dd99c3605dc7714dd786a20d2c5854dd582da3ab2008c011092537467bd83891df9239e326808511cd37166be8de70322376a493d257124e28aa05bc0b71b65370e305830300e136b602583f900e132fe06f81a1197d368e9f486250df5367e08e86ef01d9365632f8d8982f634926c0c1771c8d35e601e8d94874744541ed83a309b135de9d980aa9adf3a440c88dd89ad706640c88e8e9ab709f41408d809aa303442494d4987fa13dc09b85389a8705046a0c0c703e930662ae8c188e534d6c60b422d88824a1c39483e4845708b4119822b1e8d08b679f822d1eb534c635d8c3b0aea26da166c69d269243ba0efc2cd03bd34b635d8c4a978f014c23a8471178d348e2f988ba9a2b) (ReplayFast.packedGroup 6 0x5bc49140f5803a03d409b911d023a08fc40a8653082e050c17490a70a7108fe1f5801d01ea08fc23088a3169d118682891251c7a4fda11fc23f01ea0fac23080cf026e332a230c01d1a961bda08ec3eb047e033c08e80f4847f03d409b801d047e4074979423f88c2007488e823f01ea38f46a7446181ea04dc1f5801d08c2101c9798755102a1d0495d861a88c3007488e846101ea0fac066811d826e30cc08e43af8816206207ac01d075e03d45a78ca102b911862d4809b13590ebe1f580cd028203d40f642df989a148423041439016186c92e40f5803a43940a180f51cee486c1474143828600741f585ef1aae2f148728309061e1a8416f90650b5211f42198ced09b236540e740f5803a17bc53b83eb178a03d403c801d0bde447411f90e5203a14c416f921f0b52088c1378433075e38ca6abd0e506ea355c15040f58bde2f1400e90e507d6073c0228ced00ee03d4667c653082e2fb2660ccc1199e3832660c17719810ebe0bb83af09823c622f7c01d07d603340a08bc521ca447468d82df0bde4a5c29b82bb08064ddc37c81bd1a9d326605c80c31b812f161f592a11ad62f141f58c99039d35ae1f5801d019a2f14872911d0bde4a5c14791d71a9d2f161f592a1003a0fac5e28d6b23ae073a6b5c2a701a216a26abd29919d92f1690d8bc49a9f279c0b68922978b47fc1f5494b9296398a579c40725ad204e579905110250a4e73b90510526172e2e58bc493cb16a429692d687d70fac4f24d4b8cf21b5a6a3d139169d34e690f81ec9a2b345437b43eba52e05041f5801d223a07b49a8884b190d0fae00e86b91a360074872828f223a17bc94b8c8687670fac7398f1f1c160ecc6db4d218196123268dc01d2039321e6438a6e9a2f0dd45da8d158df21a148bf4ce39e223ba47728dab1bf60ecc7334cd5a33e3c1a4d6c9ad02ee279a64cd21f23ad2f1666a8ce30bfe2f1464c4ce39ade1e1c7e64cd59e662f147944ccf82fa38ea660c1831e0d048e3148273024607ea0abc157194f0b2c0144063924e018c1578d571dc605cc70b406380c60d2c4934c9d8b5e479264ccdd31e510ebe7998ed71e320ebc76e4c878302279a63ecec91b4e11047624c479da605a4799423f881617bc305823f25952e060c1899902da3a5a5a7cb81169e05a46fb4c09811a03d45f6c2670c612f1e49d84cb08752eae0bb816902f6345a5c0c177169f2eac75040b7993202da595cea502da3852579c293102529de6e88f5c87470e8c5f58f0694e313340414a6f9aba35ec32f8d7493cf279c7104a09924605a44d649e79ca2197c72449e5803a1ae24f0ce2109823d924e8c9d11d2106466dc89e11b52064473249e3880e124a4f0c18b031236624e8c17702d237c24d6d0011dd926660bb817d02d237b247bc65303920dd4231841f02c1228e0e392808f931f2445146cb9dea1b2c7ab40898836022245ccdd925950e8e0be83a28be317c40bd81771a39228e315843482374d9432f811a874f230c60483a6804716bc01147ffa3ea10d207ac6890d0e03d23f9c6ad0d5e1aac59547879332335423689ac8d0704f48ee4043807e010a16fc06f05bd17d632a86f10ca64faa163c2c705e917be205860b05bf01ac29b401d8dfa0072147d1f70e3e14da00ec01d0a61092673a8f3504623d6a091c6290c4a0b7c13940838106131a054c5b90d7a0c1c041c2e1015d007637e801c8083385c1c48e22803b007432982a7008216bc04840418c0e00743298041027a14e4174862b0c5e24ec88984cb1bb6172c42184cd0f0e0cd422d900d015e1bbc0e8905f0106346c4f38a0915e627644c68921110625e2041ce4b0bfe2f1c0418f0b1d32158c68a408386a60d342f78b04808300743c386530a1616bc1538249082e1e1417484390c6214e426483b90762095c129806b00ae048c0a181370c1a00a49229393101610543ff81870c0e4e4c40580410752194c0418261045602a435386ef10ee4e4c2f8828f0fe60abc53785f31df50a3e1578a7114ee228c77d40a9969e036c8f2891126ca02a45e385f5056607943828ddd0e5e04442748ef28493181c45c801d0f0e116c14786790d061bbc35e861b11ee026c184880b17024a3c9988248913b393c71f85f10cbe0f7e0c08d4a851f116c00e878724f222bc660828f0816376c035860d113a0f7c73b83771a021d640bb81e5124237aa1efcd01115e4e8ca0293650eb205dc0f282af142e296c0a78dea851f007493c8cc108b622e43c389d11cee0a3c149928d07bd27464578d809183194c7468b8081231a7c36f807b04ce403c04848af8286333c29c489d8d3e1b7c2d7865323c2020c20f8d6a8f2f105c21c47878b3e485a366cea91de9179611b89e0873b47b4947839d23c6106c16445b7a3ca0c8c9d442e38d4616dc26585d3027a039c17184c687b701e40728160874705ec0b48d38803b007430343a1886a02421bcc37902fa05dc71c43799e0a060c70542a386f20a8c0c181851a310de60be817702f63482151cd47030237fa150c37503a904ae2fd85f317d9046e08d817702d237d208dc5e51c9d02b60958ce28153252c7058d4f02d63a7a041c2650c61008e8f6843a803b1a7c2d7845b0dfa0a9c869801d04da09bc04184cb027a040c3fc85d30a72403401180e700de444c37686ef0442074476380a88107))))) (q (q (q (ReplayFast.packedGroup 6 0x101c04492dd13c6015406581cf09f2038c4638a7119e5022601b8089099603643cb872281b30224008803709962d1463b84cd039e13e40414089806e101c96f403781e600dc1b580110112149496e852703ea019c7ef80d8811303cc01b836b0952004437b808921a6019c06cd177023902265a280f2806f0dac0088037011203cc869932107b20362123c45f09ee073a044c01101e6434c37f80890e260366425846081130dac07986ff0d7e4ecc25486d509b2434c06381d90112004401b852503820dd493f839b07ba11842f0893101b2091c22d846a848f2cac629827f1c3a06046ac40d981b228ac2a58a5a81b315442a28a28811300441b580370b5e1494254843b0e3a1bdc04490d30dfe019c02a86bf086e0e74139408986d6004401b843b0762132425486f70e3a16bc04480450dfe1afc9d993e9086e106c05582c900ce478c9d140898a4a149c25481d30112036437f86bf039e0dd49f4821309ee045c16481ff03f601c49738246806f16bc29284a904f21d7c01b849300ce015406581cf03a613dc08b86d50dfe13641ba88c127d2237494781fb14d64cca3afc47f21a6142628484550dfe1afc93c81cb24fd14260e784f7082a1bfa13cc279047d0dae9e580f2867f447c8ec850884f3101c06a849081e708fc008c01101e606ec0e481c500fe0cfc1b5813d01ca4034893827886d74a84133826f0ebe14942d78fe306d64044228860513590dae391836b13591d7e3af86d70b5e19e433e82970a111d7e391875e867f03cc03f8881027a0cfa440c0f303762202455c3d910950cfe072833f201903ce079869f00221b5a440c0110d711d7e7ef8683a68226b2079c683002218543af91d704ce3f7c3b285af0dae4d0408b80f321a619e44d6876123e2114c284475f8c2a1d7c44081410a76016c03788ee9103004434186b88ebf00447ef93410d061d84643462b841622ac3a54287850e3d72008c011037607240e2807f0c56149437f86bf24f24ecc38986fb1aee49fc39180ab0c4a0f744258311064a131c0c8472381961d7a315c01100fe072437f86bf24f24ecc30a80aa8b830d0c3914011802206f40a086d50b824c1480684a905c21bfc35f8da28b83004436a81bd0372170425484d91bbe1bfa2e0d3cb0021099622f862b09e1050e2a285510a9e2f2a008c011027a116c806406382ee38aa008c0110b5e048c857845f0daa09942d781230b8212a426c806323d247b2031c265095216bc09185c122c2004406c86ff27661bec44080630285099613288f78d7e1bfa132c2650daa0044493862b23ca23dc37f462b8c561894231492784ca071c19186ff0de20c442db85b90d0e14241fe83dc8e4732740b042499cbe0922132c2650b8313e40ea42658daa00440ea8047022a03ac279886325ea058403c8190802316bc091801125561bfa091c6ff0d7e1bc436a85b680231b540ea84f901d60044254840719b616bc8b086ff0df6048c9f44011880e1d8429d86150dfe01ac47c86bf0daa10541ea91d304ca206400842658ca61c8c13285c090c70c94431868c914722742a2854f1489227652d8549148d210e13f8d52903316bc409d1e50ecb01e41a181608eab302411f433f867e0582344c68901050e9e12983a688d7162c55789270e0e11aa39fc43f0886361a37bc6a31f8118be78181831c11186e7438ede86d71834302806704721d1c055435d86d6186c5de835d16a9186e1b58a7e8bff4a3c6688764870f0d644ff412b9eb23e041c38ef881a704ac06945f1a39e340c95085ef882e50122e5d33d0b9615c42b68c0c8b97305c2bb8c668b534a8421888b904ce2c1c8088cec851f0a3c4088520884b1094214842b1f09121e0b4817b090e34ea290c52102d205ec69e45219d3a05bc6a642b985720adc03844618b3e39045a291ff08c2148469d81811be1148624381811bd2197c6fa44879a7e34d2230c46102de05b4692446182da05bc68e865f1a510fae8ff893087bf0f7c0b8817d1d390f7e78181691d790ba61748b81133205c46f342e9970226646ff429385263a740b68e08852705a40bb8df2851f333466b40238b5e09b48f2934f23ce008a11fcbab047e34cc0c08de6847f05bc0b68d188287050c1ef8e0483ff01240ff83a6832317c44a5865f113a050e0bb8d888237046c4e8403781aa49ea00ec01d006e03d66a5881481a72fc45f74037803a03d401b8531027a502c01b801d05d2034c07a813d1a71034e872828e806f03d401b801d24b60ba40698143047e2bb488e83af203e473c0c8423f806e007407a925b05d2034c0a191cf099644741d78af313ca172a0a1cd5707b61182069c3eb006f034c07a84cb003a447417483af027a210c14989e5262a1bcc37c81431026407c2d48cef006e403489c90bf241a08ec24341438996279498a86f30d0a14b409e85a901ae363c87282bb00b208ec0a1823f01ca073a149c0d301ea132c00e911d05d20ebc49d8bc70526439473b40d381ea0ba409e80d3243607d2174c01d01ea04f468d853105d2502a230d0e527bd0ba600e80f51a360ba497e810885d303d409e8d1b0a620074a0580f5027a346c00e92f3260a0ba20c8cc47032217fa1f5d21b23fd00de39f803685d344747ef8605023908fe21c862f0402230a0a1c0cb028602ac20d84388287101c690411d94de) (q (ReplayFast.packedGroup 6 0xcba450c0a511411d1e10d8746916f0d0c36f48ab869e32f437448a18cae0ae48b54893862a281a1e1c3c31ae5220680f8ba290d709b43034197832e3be20bcc92502f235340ba8d2690b33b040b48f0683a73a240e9448f891e1c6a428c339174d211e6af8e2302d63aba421c91d1f35020e0418f39045e3d6a06cc9e701b229ba41ecc810a962fa20cfce97034239aa0c4c19f03123c2a0cbc1971ef110164048e99035a394a1ffc4051c0108ce1ff91db1255020e1198082902312ac29a4385870a2042409cb850a222dea408cbc90a2e2f6a286c8110a2e143456b48119582144456644059afe068c6f3419f8312067a0cecdcd1d860674742436f880a24aa1b4c36906dd0e26094812d1bc5065e1c48f58831b065c0c68c20832f3b0c0cb8da4831306240c98e610336396a404c1a1034e39b21c2c5110a1a2f521c1c3831ddd06de0db8f61070a3d8a0c4c18d03123a123eccc2f189e15b461d47c99e0605ec6b8479f81ba1e42091c12312290f0e0bd8f0687830f0c1e0806f24e51e5e2608e4c8f0f21f4621419f9d3a067c738476382fa2faa3afc0d123ad1d560348ade86bf0d7c48c472398722cc40068c7a8e3b1a4436346b9972e152c5af46978c764ffc29f4689867a2642341d3c91421182e9e48a148bcf0b0419b93da8b332b449f88c668757261c4c783ab13051656305859487071f641c18ede8b2b16642ca8f2a87c3179c1f0460b8b1216342c58f228b33165c2cc8fc487c30f8479845e78b12163479645e38d2a0b041a793ee8ba32cf40028ba08b9b014c5dd800516a516ee53891a08b530d6486593c884ff15142a88be084fb09fc2d4827d0502343a2d4c8431a2509fe2d4816b04fe09f41408d9c84ff368413f8ea28b53356c709827f1b09159e519893716d1099640482648a4f1aa41a782c120ba3f5a284c0450096117a27bc2150ba11336266855d0ace3052266c9d30ab226ba1dec3751fe50ebe1a78359128d0e060ea8323039d0a2e1aa8b0084d30d14574412385860b04543411b973a0d8459c40118b5e0042011c11b1c650046091801100460e0426686bf14e21a7c25493e9105214941a2834304d217341de4123899a00441d78713002209b41c084cd0d7e29c4928869f0dae048c11f40238702133435f8a710d3e0044928828b004609b411f44cd83c60e060089251070209b41a283432342133435f90770caa1b549b6823e899b1bfc35c44c98ca24db225cc3d50051115e2f388d087031c7c8fb853a852b110c21f8db085170044203926f2312105c14592ab09721bfc20383808517115c14582950c6112e6a02871e88c31a7c29d445786860dec7f386f1218d106e0d28dae8323373c13e82811b7905ce4898f5c823705cc6b6411988361a5c48b81951d5503660b589228123061c0f74083846208ac1778f3480bf0abc02f40118022020c80e92fd23410046041801103de02447ef901d0d0502460088083080e024406c81ef169e3ebc0ae4091880e024406cc13d070102460f78d46810716bc00886ff0d7e115c25480830daa0362041c6ff0022020c22b80910d7e29c429381ef08c2046c11f938910221a8c08c40918d7e29c429381ef02461b5411f84b90be23712041c01108c2064437f845709521afc0f786d50106036426c823f13a217c4264878708be194c4558090899322e4218864d17d9115e37f81910816004497a934100d6015c22b860a88d7082c19089b688af193435f88b70c2a07bc36a846b047e007c042845688d741bc5f6826f0862174a0c8c6ff0d7e0644254801103de118436a808301b2046a0c8c01108c21bfc35f88b703de1b540c888130235046625c811888c300442358460890f216461188a1136511ae25481ef0dfe1b5435f93e9010603644148cc3047d11863b084070a7623e409b813d00ae00440f786d50dfe105c32986bf255616dc3aa4457919a0362210c67f0d11055e0aa8156846f08dc81c441b828a20f21ebc6d1275d0e9649e890c873b0b44494436b817221aa1abc5710f3d0b9e19e918e85c7100446442db8c7e453a13cc3290749091e01f8850823b127c89840f38d820f5a071c067044103668b0815c8153308c4508c1881130d5c656401180220b9c00893cd01b2004404484a90b5e02a400889ad1fbe47ba06cc011011212a406c8cc31946136206cc011011212a42d786b901531b5437f93e905b60c22044c893002100de0ea934b01d600a2008c011006e4072008c0a90c2a434c01b8011169d00de01b80110daa022406c86ff0d7e038c2d7808281c71bfc35f852509521b5426c85af01c635dc2d486530bc5038e2d786ff0d7e12a426c91ff03a6091c378837500f6116c1338027084103660548089006e1bfc35f80d9254235dc3e48cce81b3004401b91ff0112073c08a92f50235022601b91ff0022101c66d8d510a12101c9fc80370152004404481ce81530d148d04089880e336c22b80451aa210bc6044037802200dc04480d90152132c26685251a16020c3608e5d023902a626685250952038c86986ff00aa031c35f80a90d12020c13285bb118e0f7442340e38996133429288f705c6020c2dc89e91cba121a06cc08901b200dc008813d25ea047206cc0e31a8600dc09e92f50112004447b80d9116d038e9e5803719e600440e740d9890e1d8a044c0370022) (ReplayFast.packedGroup 6 0x1454289824d0e061804388467391e6152c4fa42f785ee289a338c5cb147e295c5318671063509a61b2824b08b6146c354809b09da053c55c82691559146e1b285cb230e3fb440d814f0ece49dc571431d8a3618d42df846d063916fe96d8abe8a374b6c559431d863a1fb49dc431f8d5223ca17bc51b2066206c822876705a628a42df8aac85730d3c18f421b83d20bdc15c821b281d199e5fa854b192d19761ac88ac8c9b1acc31d902f218a0a2a325c6a90d662e4a305c60b2792284a305c6b3218a182a31cc6a909d918765318b3b0366323a308c3390c1319c49d888aa8bd348c453f45c7955a219c5718fe319720824256451b8d662f047f58a2289df30ac9d08c0489bf053c86644db893e053c2e34473893e053c2b5917c88df06cc59c444d803a169a1ebcb21149606cc62b424f8792190c35b85b3093e15ac20982d30f7e1ef43ca87e10f56113422384730fea13ac277865d08de17dc38a88a707ae1c941278096894b31ec0028b308947000c593431d8e120d2c339864a8603174464b42ff9856001458d42dba18a40cc5b742d38ad60c6a134c6352395078e24f814f0ad6187418d40e18f8e1a542fd86c6806f078c01b837501c2141c34293c681c3078c01b8cfb01c2082c19082691a0200da070c1e3006e0dd4389403783c6038416d820b006e31bc5c58c6d16520ce431c86d30586318c47b821906ee16bc3b482ff09be2b4a01bc1e305b6082c0708037174e199458185f30b662e5c368849f11762a7c169837727a61a0417f42d38be62c0c4648a17023b4554335934c806f0b6c105832101c200dc36982d30b6604745a18c4b19020b0c10c849f0ed2152c439915317d22ba434886070bd2326a08ec1e301c20b6c10582d30b661b4c3f986390be60c041bb93d30d020c7424f814f0c9a128c161834904321dac3b4876d0fc21d743e3870b0239128e0f193d30d020ddc17f8a88863b02943c287bb05fe2f7c1558adb0c6a1a5491643018be616cc19c86d309b6146c24f814f0ed61da43b6864d0fc21d743e3870b063a0b0c1a4811d86020474333431d88b62a22169c339193e31fc169854b0b5e1e145f342ffa80a1e141288345083e4c0c7fd8f1685b7038416d8c6f171631b459486d30c720b0c631814f04160ce410c834911061da438488f718d6137c3b9825115a60e2c1a291be85b7038418e86d1093e0b6c5d38665160616cc10585f31176182216dc0e1063a127c0a7820b0fe60ce417f82db1686307c251821885b716cc0a7849f0da217cc32682db06720c840a78bfb16322aec441854b18363f945e142ff893e307417f84a38ad6104c84542db8ad6104c16d431d8c22082a169ca6712262d0210bc5f30d5616cc36986950582481432687a9100e128c25287670ea20c74169824f049a085a326c695244d18463568c8118fe22bc2f987e1101a481422d8ada8b8f15ac9c742db8a7e42ac3364269985e312c5e68bfb1892291c33685f3204e1fc49b740e181c231bc5c581e306722ca4161871306ee171c52940e183c61af416d871327a6082c1a3832104d22e9c50b8b7f055e1844070838a8c23082c5818777121a182622d8a9e84d3082c19083390a361da438487730c122d0c625890d04d2181a304c20b064218249c08a468c13082c9c08a07121a181c1a289f689b72e5c19c861085b7078c35e864d006e136c1bb820b05b6233419c86110ad6245c51d44db8e26078a16dc32109b6184424f82db16fe182450b42db8a360b6c3b6870b10a118465cb8c811666244c52d44db866a0ce43038b7e85b7053c1a5824b2462136c3b586110826307c15782da8c13127c304876b0ef21efc9188ba716e20abc2098393918e0e4a304c6ad0d721ef43e187c7210248c45d38b710c122d7c38e86068d73127c35689170826224c29f88c7055e053c1c986b90eee181c3e3871d9102481438e8a9f0bd22e8a440c5ed0bf6220248bcb71183e4b6c22d8aba922b0ce4489c2c30b8d23de5c58c6d0076294a1f8c2bf07e1146e47b814f0a35243649683f08b6b17cc92044a18b6a12843fe48f794b6432459948cd919a2e2a108c211153d137e3e386950be6490426f8b2891df0cf434a91c491bb02e497591b683c7078c468c3430b891d2e7d18e8309ca3e920f1c1e30e961aec5bf47d9a49a0054173474b83c61d2c0f186bb185e30ec3ec833914d9182631a86088bcf125c2f348c782d214fa30ec2c10d2a18723a4c14f0e9218b230ec6d30c3922be6318c7f0cda3042428ca5b14a628ec18dc14f15d5084654489f700762b9a04dc365255a0c6a01bc0371a0214c201bc8c7006e485c00e8c6f1902127c5d3814f0da64194105885101360ddc5a191ad0a361da47578cc910e609a204dc01d0a621a7c10581d10e2604dc04d8c9f0a72100c6bc8d091d7e0d144578eb8806f0514463801d0416142c6378ba70d5a00dc1a38377168629a4428912905861da401d875d0f8e084464f4037918e00745d38c6f242e2144232831111a2307c3298713006e327c5a1803b14d12346640849f174e0514209856b0a7e1f0c8408219168523365cb856b16e123265818351142d0bfe18a8b4084230bfc10893930bda199a01bc0a5006e4fec6a4891e918f078c29848c18cae41ba449cba710a2053c125834b09b5146e28d88928bcf1a6c2f348b98686))) (q (ReplayFast.packedGroup 6 0x78e2a48b6a8367017c04b8b8916de15dc819881d16fa2e7c287864517321a7482087a7066a05dc4388b0081ff152c2a48b58812f017c04b8b7517762e4432386b30aee1b8c40d90450c0e0cd45ce8413093e231c4388b08812f017c04b81b303c6181c12680ff177a0d141278b950d5a2aa4104880d2409093e2f685fb203e2ec2104c4130c0e0cd45ca86ad0ad6127c1a28aa905b20aac34a863d0f2a1f84127866d0eee1ef4332853f118e19440b6838d074a0d1c16a916b0eae024c407844b0cbe481207fc6070c7a017c2b8864b0dc620743e380ff172608249028345153508262f685fb203e2e3207fc05f0c9615c431e86e31036411440e84130da200dc24f88c701fe1f1c3038335068a21c4540920501c217b480f8b0481ff192c31e86e3103622a43038345154e0b6c5d78fe3077209bc10488f10872230c25680ff0ded0b6e3fd8b0a849b181c19a8413049a2ef45ca8a210d5a15ac24f82af05b20d1455442d9849e0b5e3bb87bd0725093e3e380e1240a48745d8424d8c0e0cd431e864b0c16207440d88230e1a093450982af06b20e2a126d0450ae2181c19a8413093e231c12687c70c0e0cd41a28bad13de0384902921d143109365d68a1e83c7078c0f8c54b16d1078e209863d0ae2192c371881b208a07c424f81e302e214fa0f8c54b16b5078e32585710c7a1b8c40d90450826127c2a588c710e22be20d9c0970c7a1a7c5d08b89173e0b6c325881f103a1d4c3e381b316ba181c1a28607066a225c54e8695073a481416b85fb173106ce3e788b3173241041a28b01029b0cd483d8a9c82972d9c57c907b1529025e5bc8b6d0d6618ec5bb8b6f05b620742a58b570c0e025c1a28a96812f1f1c0709205243a2dca02fc037012e1bf4872921b00be052c0a685490dfa44745308c6508de32320a6d11d07ae30d20a5c05f180215240a6405f8dfa4474872818700be052c2a481b3001a187463341b396762cdc8838b268297052c97e814f0366078c0f890cd1486212412741f185b2093c61b41e394924b6c56441b394064b6c542414b948a30b458e81b3187d017e37e911d21ca052c97e833903c6003451f805f1849078e50092db1505053660b800d162d052e51a8bf918062c5426f8bfe812f00dc04b845b029605340f193591871078e8d5831d235e0bdc2a486d315ca325c16086ad0cc61d3c38c85b11fbe322a0a6c14d049a078c2a4859883c7191c0f8414d829a0ae42a481e285732ad4561809b8c8e026a0f1cae300062a1a0a6c14b029a152415c86b3069e078c7fa42b9a7e2305a0a6c2c1057231020a5c14d0e460ce40a542f7959e31846228c0505a70cec17b414d8c760bfc0a681f1013616620f8c09b185905360f88549029a000c9f88a86829b053457141f18aee1acc31d831b05a61c2c41081f0863718ec6218ac306720d3c16092330e9e1dcc1cc42ff849a0ce41a5424d97ee152460341f1869e1baa0f1c5e71035053619d834f0fb9025e04b85cd08b6014c3548339029a191c1a7902d103a206c4118753208a1c341cc8ae105a62b520a6cc1518162af41a78748812f025c22d8607066a12940a5c2ff0602052c00286ad03c62a4a0a5c2d30f86420410c8b54812f116c04b409b829e104c2b88610812f00dc04d81870c76181c19a8097029605342df84a2829b319c2e5814f0a29052e6038c0d156e053c18f40978c0e0cd431d834b0aee40cc40e881b10461d4c822870d0636025c00180f987322a1a04bc5772066206c822831b0ece207c3e7881d0d66181c19a863b096a09ec3698ae3121e242c1a782c111e6183c18b814d02961884126809717c603e4644901f1fc60ee42f6826f26a6198207cc90b121e2b8c34c84a10e021f142aa4097a066207c3e787950aee1acc236833101f207c41e382b321e6025a1a5c63b06964d6c1b2c48f21890d2e2e58a6d182d09a62a58bda84971aa435a8b2e813709a404d824b06960d942a48a6086cb28d45228a4305a61c2c4108f211fe9092e04d82690496317c18e92fd0a922b9407d869b1a0d092e04d82690c92092c02986a909da0d942a4847286cb4bb4620431d810e317a04dc269112a026c18e834b94ca1524527431d86722254289409b81360ce418e836506961c3c96d86a109b50d9612586d3180a30e420982d30f7e1f0c311908118aa410419a9230863b311438792db0d422b9204dc33906ca092c8e6831d013605a48ca451b982e4c6c609440f881e152c2a98a44881f28a42a48a2484d309a419c80530a3630a453e8c79192a104c207451b86721aa428d8a3d14c2191c2dfc4130ae2053c304451b8496192427692ed08e7116c570440f869611ca134c2690c0e0cd4207851b1482296453f8a650d5a078c22d89fa8a37181c19a92db0696116c26dc24b0b7e2b9426d8ad8881f181c19a8895081e144e338845b0a25145620986088a270d3c936881d1036208c3a990450e1a0e644f9871b13e90e661a786a905821a541cc88f2881f181c19a8423112a092c1b286e5100a0c74354809b09da47240a7866b0d52116c2e3907915b90c7622d851a84d30ce4134831d1466152c532431d88b60c7217bc6ad03c509a644a82690ce2116c35486d305ee18d4339814f029a052c5288a39109e214c4fa834f0aee40cc236840f05821a5429391cb03e2207425082ad0056) (q (ReplayFast.packedGroup 6 0x37aa0bcce9502da37f20b3cedf02ee385a0a6c75902ee05ec68f406582de3512030cca1068601841b8935521f9018693a814b02aa0d0c12a8061029a181c87b85af00ca1b7c82182a30cfe023c9e3834702ce40ec15582370e3e47dc81182010a6e01645cd85a50c6e10cc816881d10461f1c38681790c5e05f40bb8e3682f30c242e593951c4e2a145658865158d0196789816700ca05e447e835903a5059e11a8309068e07240b3826b032e01740e9d3370ada15c451b4167829a0c2413a82ab040e059c3b9833d102e24d4816414b868606f49ab406186120d0c30380e1029646ac20986d1010e01843cc8acf164a318461c8203067a1abc15f849f2076339c3fe82ab05ad03e622d8037012e03e465041679abe430c777414b992e2cf425b8c4481f30d0c0e980f906e240a42d585e521f903e60e9824b0686181c12a814b01f2096c821816701fe09741a38065117109762a58a31145a3f3c517416784aa0d0c30390f70612057c0a683592792208c386816681f3181c13b827504760aec0f580f882bf0c740438acf18c22c9466e8c5a829709541a1860721ee0c240af814d0c82052c816881d10461f1c38681670549092e1a1906d0dbe49d4405867f0a8e07249e341678686095412592a104b6059c12e42a594be281453089f50b6a298a0b3c2ab019e0e2c1c891d702ce05d46f5425d868640ec7fd805c84b7200c93a415f992e32445728c9514ca31a459e86ad067a057a0e9c255068616bc327863103a6096c1b88cd904ba23620e9c255068640442d7864f0c62107c78b823503a501863688087159e318461c8b25067a23bc24f8ce710f21d3a02ec05d00c201040ba8f52849709d4155820787223d7c1c541f1810e31120e9c64f0b72404c20f841d068649d436f904102aa19e47228029251a17ac1039328823b17cc1a8811c82bf0abc1a8821507164f3c85d414d8d66092a0a5c35906aa281207fc087149d03d60438bd681c3021c60240c98ca20a92032d2a123ae01940e94097806e017c064802b0dfa194c379911d0cca1a9c37c834721ca486c97e809717262bfc5098a9b19ba2e4204bc3090b66025c368849f01c22e0c50e8b0909ee2a92070c01d01c203d42878f9481eb16cc50f8b0b09ee2a9a070c5b3170a2a646918afc812f2e7450a8b9f1602337454e402b8192017c01b802b172a192c5c8809716f6038422d8a9a812f2e4431d860708b60cd454d80f504a22bfc9268355103a1d7404b40f58c76284c3058359055e057a070c7d915fd00ae07a92fd203a03fc0158549170d00ae070802a81ff2a745be8b9f01f61a6c24b850f26c6201c3d284c30aa60ea48368b5c81eb053407a937903e203869bc80ff26f21a7c303845b066a03842a58b6481c3192c31d90c50a9620745b38a9501c2052c5b040f580562ef45dd8a21010e18fc1578b8703e241b482d83a90fde2ec2015c56d0056192c22d854901e900ae325860708b60cd40158053143a2a949e4881d0b521f1c0ec8fd70a96142c9d68b648057181c19a845b0c9616bc31d860b103e207485a87c70a9600ac20b906d270a416c1d48bed0c9e199416c85c30be6481455042d9943e1b9c5d7402b8c7628341c382af005505365d08b9f173a1934580881d06aa1f1c437936317322df434e860708b60532127d1a31fad03d65c18a110d062a641ac82af272e208a064c03700be032437e80f4849b2c745228c3f1886176c62042178a962f72064c24d094a017c0648549049a00dc02f80c9049e116c3568339093e053c16c937920da0ea410b8af5159e27ec82d863f055e1fbc5774217a70a1b4c160821718be29f482d9277098a32a210bc417000a16bc96d81e310ba085c3038a790c9e2fb216cc0050a962c4a127c0c90672127c2d786d318c2181c22d8af70582199c9bc8417270a416c2f48bed19561da43278699268a32ba126c05f0192152401b805f049e03240a7826905b24de422d82db25f6093216dc45b270a105c9bc85af0d5203240a7860706722fb45fe863711e627ca16cc0c904d20014064845b165a1aa40a7863b11e6152c555424f806e093c02f4269867215b4536424f819216bc0a780530c76116c1278417270a0d9461b8ad70c0e23cc5f686b10c9e31d2127c269029e1acc2a588f3156103260648053000a2ce2064c45b019106ce18884b2819303240d9859918d106ce0648497036503e6241921f0b49032606480f918590936560932d11e503e60648c6908b62b4463382c10d5203e2064c0c91886001458e4209988a1acc18d41e3959e4b6c52740c988b606cc33786750192174407cc0050c0e0cd422d863b069e48cc3a7877301f106ce06480050d5a1744543833b0bc5032664b8ae306720d3c31d86b3205a13b440e8a630eba094459d8097a3e621b485d405f806e017c04b86fd21ca447433280c903662dd45c88a1d1612190c1e484130ad61adc24f8215120e1f8c84187ad088e324c27541b3973a032637e911d0cca007490d80c90a922dec5b58b850ad6104c6418792819344743328b6f17122e7c8838b7c812f017c04b80c900be025c0d981e30a922e0a0f1cb8916de2df42bb80530d26143c8a68b088367025c02f81b3019303245c341b380be025c0d981e30a922dea0f1c49f0ada18ec862881b208a078c20985490a7e231c0b8887115f9) (ReplayFast.packedGroup 6 0x9c03086bf09521a7c08987f90a06495405781cf1aee32ca089c69f00c212a401385af020e1afc109817f10c61b7a083c30902f103ee1f9871681e71afc50d8502811743b408391a1022500ee1f9851e804f01849de86bf004e4aac3298507037a070c0e0808b0dfa0d2c01d93cb0a02140c34380f30662113c7df863104a6235a079d0d10286240c562403b8952421c2818607066a00444fc8a8f15e200ec552408b80c2009c95581bd061207040e183470d7e141c9de86fd01164f2c281867d0dbe0cd40d9408b8dfa1afc254869f0a062d1486880ef0dbd009e0458061277a1afc18480fb06ea06f40e181c10de21bf40138cb72796140c343819100f603cc066906f17da10c47138277158903ce35f93cb0a0612c43458cf927c232dc400920703fa4e4c30688df01e63efc19f8e2702862b120c8ccff06722a642a08a9c804f1bf467c806101f607040de837501161afc254869f24fe009c28183dd028216e487d83eb0c0e00445708abd0ab22ba207dc30900c24ef435f87130df61bf4903880119f2088c07d8cb727964f840dc81bf11c2064452a81b081f7018437e880119f21afc37d862509521a7c1c880fb037223840c886070a6a2954077c01101dd03ee35f86fb0c4a1a7c1c884a91bbe1362045c061277a022c1a38375037a0c2437e80fb067a06ce90381d9071a42dc451935d24ee0abc6638ba681f7022c1ba81bd03821bf467c880100c24ef490383090de21afc254869f24fe140c01391ff07ba16e4183839101f6004441481fd08ae47848bb8fe301df09fc41e408b81161bf407781b9117103be030871319f21afc9f081411a0214ea045c30900c21afc37d86250c521c4c9de86fd240e20041118cf901de1b541c8808b0372045c0df88e1032209cc52a81fb0d1a12a40d8cc7104fa103a045c7130d7e4f8404592b481df33e4030880106121afc07781b90ff2064407dc33d108d03be35f871327c2050429d846101171afc37d8625095249fc281817f02820ff4497407b9d5e05b4711406180f6018413081e5011601ec7ee408b80f60184130806100f603ec2c381b1011606cc7cb407b80f6018410480fb03ca0c2477c8221003a06ca03dc2a700c208242c3825b0362485c1a586d501f609dc2d7832f01de0ddc37781c30de2481c1c8807b1f7e134c4988811076a0ec40d98253138a105411e82af18e103be1c580ee854f082407d82da84b7082407d825a83672b842ab8ad4832303346bb81f50266075a07dc06101f606cc184819104c30d9404b419183ca3bf42c390e5223a06f40dd88012532088c9038f971eba064411e41b384c201840d9820903ca161c07d82d70612334c77c82210b160a9c92a8e3d1dea05342fa842f17d909860d9820903ca093619e824b86123bba110cef90b123bda0d9c24b0686018416b80fb0412161c90b824b065e1b540de81bb0b5e1c4c2c38801067a06cc232817f04421bb4126920704c20aa2126c2590a8a153c126432f99ee06f440085352432134c9d986fb0772481c314834308ca36543f2424b8412161c90b81b1067a3de42c48f7681f7018418480fb05b207941258efc85b3345c04b424b80c203ec1848587242e022c80e91851f2903ee18482d7067a0184104858703ca03ec77786d505b21bbc2d781790ff216ec86080e721f6073c2ca8057211a1154228824b074d0b660e887f902f1082603086fd006d03ee18482d700c2161c90b80fb0dde070c37882090b5e1b541c882d9065e03345f681f5082e0e4a16cc5af0722161c7df834b242e01ec40884d31262094c318842d06b1082607d806106ea0ddc2c39217067a181c10482d881f7161c90b830905ae01841c580fb0daa03bc19780cd03ea04cc1c981d7082e194c2de8bec865f161c19743938b0e42340e983598b160d62077c67b243203bc93c86fb03ae189c6bb885e81f7181c2c380fa87171fe409c8d4103ad05ae7198ebb02d635b2126c24d16f90cbe2a2854f0f0e359c75a816b1c5903ee65b81b1242e0cf47578e231eee03ec3c3832f029e204a03dc4d500f60e2a1c8c13921f503be09980ee871712ac12983878cf645ec26942d780c20b5c01b80970dfa0d966a58bb486b33e3c2c48f8c85af0b5c0308309067a15442a2814304fe2f8c588801d0d2a3f6428882bf100e33c467a88890ea2125416a80f70a690826184820903823de41848f7709ca39f2104c3090412155c7bc420986123dc47bb85111bae298a030c209006e0184015434b80aa2d4219dc871150d0c6e35482c1069e48cc90742ff97c609a45b3425b8c0e09da104c2090b0e2342104c1e50412096c56c8b9518d20cf40a7831a84b7082417f825b05ad0bfe2a28c6484b7082412d820903ca161c19e833b22ae0bfa19dc33d0c7608240f282c10e0e0cec20b834b280a29421a5c55b029e22aa19dc1e5069e0cf431d85871162432c374433191f24ba218dc2f716610bfe4388afe8413222c80e85450a9e2df41048c4085ef0d2490942db8aa2151455642d98a8a153c61642d78aa215145ec42a595862a740068a8684ef15142a78ac284bb00dc04b83750dfa4a6212dc54515a1092e0518fbe846f127c34b40f988822372030c0f900c1081e71781811ad1074e717816d1d6d065e75b816f1ad10196032817b02d234da032c0651d2905e60bc817702d2)))) (q (q (ReplayFast.packedGroup 6 0x497c28081b9010605c40c18dea81070c2403d404180620c24009859f008205c40c18deb00c206e4031c6df008719e433e850280830c24030875b0b3e1684013804300f61b7c0a58679082203ca009c0310b3e01840318501004e004c0f585a10612010403482670b5e0d0c14b81d706f6277c46040418612004c0348061006216842cf8013004e1b543ad80630a020c2404181c304da01dc676804104ce0d0c05182f91c4e4c9a051c50100961b043a688d48107018426e85870eb6140418481d704de09b41a1935d06f601bc17c8bf31c22174c71380830146395c7598eb5007e04a406180fa814705b4662931718a238c2037c04b07a6194410d40638612004c031806980d205bc0b68d1e80d334dc0c08dea808710ec1848425008603d2031c02700620184009875b0382010418481bf0daa167c2d0826704de09b41a18113053e032499a860503a64d74031816d0a7a38ac71881f10cbe046a031d33f264d01061849366802700c4013859f00c206e4280806307a20f540dd8041270a45141dd83d9059a012c1e281bd028a0cd40f481d9029622842328113044a004c15580ff071e1dec3bc87750cca1f843b3918b062a057a009c3090025018e01881b900c2135c020859f0a02168436a85af0296018c8ec82f914aa46e2031c0310612009c0a581b900c2135c020859f0b42010c713888e8027004c207404388760c247138207084a2f2c2b88bbe80830184018859f0372009c0ec85a103d606f40dd804123ae09b4672843d084647a42c384dd06121d6c9e381131efa3dfc7128389097a3d540618c5c8083140426b91d723d209b419a86d5278e206418886a70d820be41ee937700de096408980ff0c82432c816403180d2010401880610b36010c17487f90322337c0e881cf0a021b0486f8cb1053a45a2021c0310b36018402080430ff2064466f81d1039e140436080cb07f6115461390df1962123421c829d17d9010e0838041804e1bfc0308043008240349b986de8083010c018859b00c20a8c0318d6300320102031c0610062166c02182a30ebe11f4607842f004e404c03181c706e2196436085030cfa1b7a031c04304aa05540d840438062166c03080430ff232d480680e50322337c28084a900da4dcc360909109a2309c1ee838108a64ea2021c0310b3601840138043038e0c8c2808063089e0772031c0610062166c0218323038e14041fd83110daa009c1ee86c101460dea021c0310b3601849a5804306120534020c3110ebe358c079847d090a0102021c325278d01063608117278900f6696854f0a8a3102018c06900c216942918031061246840a6403389ea13c2018c0610b4a148c8d08031006609b417440338b4a14a429580cf1b1e148c13691d704c609ac36f90410cf219f433f841125b2080401981b11186071c21a925f240500ce2948523004a045c1df80d2806301842d285232342041c18480e10392071c01e8061004e00c482086df2406059c03085a50a46497c8d08209016e02b426e818705de451c1158379006600fc366804107ea43c43ed403181c2072405b80610b4a148c8d081c7015a01e401e852b0a52161c01384dd030e1b541918d6306220dec00c80db04de170413d86c109ea010c01891d707764cec3aa8e110492018c2fe87050e421cbc6188e7f06d63642018c0b70846023c038822702ee00c40ea8e42806338a47158e0f07ce00c43d041d58e7e38aa070c0610b4a148c8d08877007b00f418480610b4a148c8d08178807b00f418480e082cf40ec8fa92e327820dea070c0610b4a148c8d0937e81a741b49bb84350832115a01ec1670392071c03c834700c2169429585290a4646842c380270daa0c8c8f4826504de17040fd86c109ea0c241bd861b04f6034c03391d708463bd418480ad007a02dc07081e31f1611046da40e186121e841f38ef281a7186c05681fb062200f405b85a5059e4ccc306808f077e3be41d98f1119c6078c15a80e1171e034c2a4851a82cf01842d285232342041c0b383090705059e18486d500f201849a585a50a4646842c382230b821d9427a80db0d96061c0ea92a10846018426e82330186059a119c0ad1cd204ac08887350f1e4a447794223822e1d0427988631ac508260be81771bc107f61528ae283f700bc0188df883c70a546d941b3846617844254191a0b2022a0bfc4ef16f1057e5488a8b0fae2a32019c02f0066010470140ff82be03fa079c07901e5044e37f805d0b9a021c0f18b8680770fcc23b9095007503ce23288d5022e0582051c5b90991027e1aa86b5213a33aa034c0270dfd01761a7865c804f018435f80690a0e194c9558027277a1bf404f808b020e071c0e48465221a017436a85af0b6d017623282250d7e022c18482a300f203cc8a5902300ba228a04fc6fd00c21afc0348507004e12a434f809f0b5e05fa04fc69f00c212a435f81070ff249fc28181cf015e215404f80a308b211541d08cb280d3009c03093bd0d7e1bf4089808b032201a41ba86f1038e06cc36a85af26d906ce82082a300f203cc30a876122960aec8eb86df062211948e183bf0ffd01a60c880610d7e044c04586fd004e1bec0348629022e06c436a8309103205320d8c6df054619fc03c832a8323018435f811301160c24013817880d31c4c9de86bf27d601a430a93e08227) (q (ReplayFast.packedGroup 6 0x14b4297850b0846079c30382590526132c0718103271610d401281eb081a059c4d9896f05a63f5c4cb8807101e0ccc822870d068e231c89541678d5a142c07c81d3049e25aa07cc59f0b36161c0b38169261a36d478e8f1101f108ae0cc822a846f152c4d3421782021bf4291858700561bf429189cb1392142c6808989029a116c4b1402b8026492c01541018dfa167c2978523030e01fc0d185750ade079c10b407f830e01fc2f88101045734040ae4101830e08dc149407f830e1484488822b02ba40f485f801f230204041a080290f9201fc0c2817d1a1908ae290900d1221079e291847d0d4a17c41154095812a11f429193ad082e10dc0478199177207b409980b6812b079c04a905b20da0ea412e825f1a022854509856d04b5097e6808a2084bb340450e425b943219a450f41e783ce11f42c38417086e0974681422ba0b611f420b886108c64054314822b26ed025604a819988b6004a04ad3851a06079c189905b20da0ea404a895714ca29cc53e845b14fe27ec04485c30faa18b204ac095129e2974530836710de298a04ac14f012a254c31d845b12aa0c7c4a2418b831638246bf81a51bcd062e0cc8d8b031637ca0ccc199031e35f205cc0b908821e320e8c5730aea30aa0cdc44903362e82053c547014e429a0bbc17703a106260bb89c70af615b44e941778aea15ec632415586be0d8c0aa899682af06240bb8156834715e40d182598af20d5c2b68575135106360c6836717662652124c34f051509061a087ea82270d149be936b048250248eb926b0225090638f82410491094e0ed868884934774446423b8d52310a033c0670476491a0a4c149128501be0a4806e848f05240a78986847b12a49da41a386ae068a11bc131023102ae2d780aa806716bc01942338b5e2fb2116c5af22c108ae2d78e46815f16bc05742258b5e239a111c5af22f5087e2d792ae843b16bc9f4421b8b5e131a042c5af010908462d79060841316bc17542058b5e11420fdc5af051907c62d784fa81db16bc07641eb8b5e27120f4c5af23e1078e2d7827881cf16bc07341dd8b5e18c20ebc1490aea0d6c76141d593aa4fb44da41d380a60db44d741d1992a15bc63c41c9931606c64ea800512ed068e603857b1355067e8d99100833705244a0419392ca44d44e74191833e063c0ca8e5882af06240ab84050326396a0c6c99506c225fa0bfc6a90d6627220bbc19b080905d60ba8177034e066c0d78d9a82ef05d40c68e9d034636d20bac17502ee106c74c4177831e06646d04175831a3c2a090d2a10232047c9a1812082d70cdc18d41678ada08da0afc33705ed02f621480bc82af063c4044155830e0da20a6c3370a4d052e2728246817b02f4185411b8ac2159445f4117897e03f208ac05b00aa124a082c01900ae041207dc9b101f625ca089d1a51119041e11a82c7043d03ee4c280031365038e342842081b725e41a8895081a71d8c1e1406f829e2652013c02713290186008801c804f053c4ea40238d5248a436440138612004a010c053050a2d4a009c01300c200847d78023203a009c65b806f01a606e41888fdf0dae010c1df906d100603fa037c02701a606ec0dc80610026008c80e80211f5e3fcc18886d72406010c1fe8b4507ba01bc06d40d3802640740138cb701a5036e7cb8f831b923e4402e844302fd009e0098021203a338407140238026018408b80db2796009c0dc8022804f0184009811701b64f2c0108027069633e4400811324fa045401140e3820e0a1a013ccf7071500860098027203a00840f490ed037a034e07d8e32804f004c01081c100c2045c9e5802380861b5a010c0131942004c06d901d0b5e01840108fe721f247041bd80270cae094406981070046119410290d920de087407140218026407403080210d7e022c08d8efc8043004c80e85af00c20dec77e8021023705dc71940218ff24684876802701161404036829d0041036e0098ca100c2004c08d86bf277a447408b808b1dfa036c0f2820b064231241088c4b148e337458f411b8026045c847862a822f004c80e4113802605aa083c0db004609b47bd40ff9c6606046b640fb82da3aea07ac0f5030a060c69540f381e605c40c18df681eb35cc0c08e3a81e73b040b68e3a81c310cc8ec402380463bf206dcefd02ea38ca069d0d51df9032e0658f6881a33884067c1771dd9032e7b38dc11eca08b475640c99c4a06046b040c38952176426887370a01020e0418e22816f010c8a140ad8b2e507a055c0d11169008636090dd07ba18c401080250536184c05540a580ba0d7423d8a0b000a2882031c15704bd00c619e8cfe804f1fe465a81ce8027009c030803100261fe405286ff0b3e018a052c0270dfe01840188013196e12a409c87f9004e167c0f581910086140426885af0d820fe46d682f9014a070c680837b110e501412882b7040a173c2ff40a58062004c65b859f0b5e009c3fc80610a02064436084a90086134417c8cf703ae0a5c05283091a02099c9c280ad1d6205bc6b040ad86ba01742e8854b0acd028e28484b908bd01ee2c780fa8083140402588d48027009c37f801300624104030875b03d6167c2d0804100f6497c5b1407b861241b403d8171030a060c6f591d71a3d01ee03d8e2323ae020e0c08d5e808300c41848013208201843ad859f0082) (ReplayFast.packedGroup 6 0x3d8c0dd8dc1005a3dac0a080751cf6026406a84071c3e01c47a0829f05062112016c0751cf6061c00484e5009a3ab40dd81bd1b8200b409c813f1c421f6c01c87351ed21c9c0398d5d0122093c4f040739c423d8c73d8099030e01cc0598891021e09ec7a08107002500b60048cf90696013475680751cf61394094803f0132021406181f524fa4c1449c80b11aba12d47b4802d00f5013603a8e7b030e00240668f69001224e402640cd89ca163c45240c39eba0214285807500120b9479b823104523dbc7a080490fee3da42c7803703661402042c1bd1ec606ec6e080751cf6139428580990012388406e80391ed2035404280711c3e05dc7a0829f0506213205cc18725923d9c21f8f6c813303440048800810b38841f1840708020fec7b58f651ece04b41cb844509c60f2c3c5872b022e0b440094077801207ba03acf5d026600249ea4051a2a20924180404d82da3882004c0091cf6013471092fd0ff101360b68ead019e00240058e7a8057108c21480c2801703ac0dc91368013034400585a300ea388409c80091d5a002c7b485871eda05bc6ae80cd010a3d9c1fe81b500a2013426e802b00ee4a82015cead1b82160c370802b03d901de1fe901700ee0e84265925c80a33da421e84431b824a842f88ced038609443a382f921ba10d2026c1a101be4b243e587cd0e661e3c393811100a2013494284771b82108c95040858342037c1f3843f09d24b243e587cd0e661e3c05c81111b82013495e92a080eb3754004c00b1ed200247b280751b82326404280991c423db42d18c731ece44542918fdf24bd02660048f6500160262042c00b00123d940428e210133477c2d14085887a002c7b48075193200247b2803f0b0e00bc09281811aba033440191fb0846151c6d682270f420fd47b7822b1eb901d60dd80c723a201d47104009875203844f080e11c42002403ac21f010900260058f6901ca01d41f685871b82326423b879d0f361e0439083ad001202640d58f6c81cb10f48598dc108863db2070cf6d260a12d40058f6900ea0fb42c382451b8232640d58443253501d621184270185002e2c380d50b3a3db47b5812909ca01d47b284bb07de05cc65f8e211d5a05f43c8800b0f06108c21580c39006357203ac0751c4205b4756824f010b06046ae4075849a0e6c2ce8f6b1eda03540858587027236b403a8245184e4afc75680e10d8232fc82c83f724be180c7b7407581aa3db40be8139049a0e6c2ce8f6b09ca042c2c38dc1010a3ab406f853d00ea03a4398873903da05c40b780130e761dc47b08d5d0d42054c2bf82e105c60c4c21e80c3012d021612680d5027236b4113839b009616747b58f6d260a039467b84b5049e357401680b302960fdc7b78b0d05120dbc2ef808500520b2410082f1064e0582127c433100509367b6859d1ed6139409480d50b0e3d9c1f481731c4205f41269305048a12d46e087910a3a111400587d30f5d093606a8f6d0b0e16747b58f6707d205cc710817d021614042728ead01be14f407487390ee216044e086e10055091607281bb232505f60c391d082e713940b681731d5a06ac0c08dc1043e3572070c4b51ed612ec7b28cf30b4e168c280930501c23ab40bdc16f1ab905ce25e879e81a33bb403ec1d901a205a4756817d1ec201f40bd8d5d02e60c8c1ed4237897a1c5a048c091026603dc73d850b1eda16242728101016e00dc4e1422b848a22f210ec8751b2d02a60548486842f059c23541e795262b3c25b8af683a7193c3f381dd0f82505a0d4c6550de9064e25e851c83130b64015410f83520bf4087928882ff3f9c226416784160c840b34177808e435a0a6c4a90d3e0872095c3392279040646d812b16fe05346278167136e0dd40098101006d059e0958b7f068609540c3814d189e236c0f781db02ce1a8480d937d25fa1d0c0f1416782562dfc1a1824d158905360a68199136d0536625845b187615d40a68a47158a076c19e8bac829b05340bb8b1f002626dc0ed8167189e0cd4698887082ef053400989b7158a07bc19e81db0495059e0a68013136e07bc0ed812b16fe0dcc0a68b1f06a6460a0a6c12b16fe4c94362412b8256313c58f8c4b249a206c3b38219187504ae58f812b1f0e26da095cb1f189600dc9de8915148d040635f88e881f34d8441140e387e21dda056c0ad071901fe8d18f4a804b1a7c36b8199004a1bf4291807f0a16275c6348c970d5a0c147eb88070ece4c1c6808ba080ff009437e859f0a5e148c28580e300fe15ec0bb8c6706b61aa4936881d0f8e116c7eb8ad081c7148c0718189004a2754285863b08b6259434a93010045038e01289d50a4605fc07c80250dfa167c08089d30a164aa43f4881d0f8e038a080c4cb12220a4c43591d708b634048d8837d025503e601286fd0b3e14bc291850b03ce068c03f89ab13ae27044ea89d306da19140bf881d139e1f1c1dc80e39fae064a012c6fd0b3e148c2c38101042e08ac01580e303ce096414780f913d6116c01240f98a4614b42cd859f0dfa040410b822b0b0e00ac07181e704b20a4c2658435202e1034147842301f2014c01282692496264a071c50b046e15b414983df0996038c92582ed0a964eec4d182ff25522682071cd010a96257417f814d13050096291859f0dfa040410b822b0b0e00ac356849f0b36))) (q (q (ReplayFast.packedGroup 6 0x114025809708be011a024c00d0631006604b804b008a006416f4031a5fa004a00cc04900260114025809708be003405580190b0e017c01880cc80330124055893f001a030c072801900b102ae00680c3015602c40728545121102c600986a1008a012c04b845f001a028a055c0450096025c2bb80130d42117c00680590147161c482805e80b30034061805700b6039429c801a8093025c0f9809700ae01540f685a5001a015c02d80250a6d011e1a581e5020d006e04b804b008a011c23880cf043900662c380450096025c22f800d018603b447d855f11a5005e022804b012e117c4658047043a030c41d800d00920c0c0688933110a3d3417e82151f560ddc42b400d8186003400d80cb106a1524418400d803601140238177014600342cf80e7039d003602a801b02ee028c35f82130d16004c02c8057061e043c00b80cb020a0bd413793bd0576016c6e1809700320ef41e6816101b2014c442800d11c5028e00d817701560f34051859f0096025c022845f05be233c002887a8157006c05180cb020a004c02c82c522820d0417940a3808a006c02381cf0196041402b805500b2016c18782cf0026011402383811119006e1a580970186015c02a804b0032005c022804700b2016c00d83031b86028c0b081cf107620fc41c8835105617cc0a78c7d01b5028e02b805500b2016c00d8dc306060d2c26e8045008e038415080970186012400c8017008a011c41d800f107e20e40ad8825104e17cc10a8f4f1db639e46dd8ea708e2341200dc6ff012e012c00c80170036011405580a302ee004416f88ca8157141436d409780ae015405881f50162025c055850501864d2c0bb883b00221b7a058c09701c6037c04b859d02ed025e02b8055012e07b402b80190162116c08140b18186015c02c805500b602c404b8841106620d42b680170032056c14940978156015c02a8097022207d402b8055008a011c02c805b059e0732088c097002602c436240978026161c92580968163044400980b10b0e1bf41208096822302ac0618019002e056c41f80b10dfa486c4138d151062003441540b180aa016c0588490815702ac85f80ab00ae015402c805b00261a8416783230dbd02ae02b80550096011c05581110b0e16742d08501031207b2088c34b0157116c93a80570032040c00982e9047e099c80580aa81a323d406888ca8187030c02b8055256d030e0c38045008e030a087c21b05e5042e0f28868820f012c0238f1d1ce23cac43490a881db046c07240e780ae015400c8017008a011c02c805b02b60a8416740e5806e003a071c59b02ed037e2d3802501be1b5a070c37301c1037e02b805b01bd038666c821081bf104429b407f8fd21aa403f40db808e0114025845f105a046400c80170626058a068c3c91265033e2738fba819b021c47540cb8a4605da061d0bf023102f60788ca702b102e69f38fa4816715f42ba872881431bf488e40718d5248f49364029817245e420587e704721b0432793a5017a421c09b80710052117c99080a110fd00a605e9087026e45e497a86c10c9e4e9420587e7047201c423f91771d1a1a8c20e841f0bb203b40598029059629aa05ed17909524bd425484b10cfa45e43f386c10c9e4e9405e845d2246185c46281f90ba64d1a05ec67d22f21f9c327934711f2105c23381dd0532074a05cd17908161f9c11c86c10c9e4e9425390a70a5645dc24088ed00e2117c30b80a110fe08d433e85d281671a8416485d8816301140258509082a0452057c635240a48ac9c1409981261b5c34f907281272b8c0499047154d024e5719071159a181c19a809315ee1bf4842409395c61edc009896c8123140402184a90e8a443a042c0850dc206c2042c14f013626c44d786a90c7623cc22d895e80fb187c280407b8c3e02bc281407787f6336a01cc1e5007101d664b89d5182e448440d87670686116c5cf930715c501ce002897c80cb0794007404d8232187c0c5402b88b600aa01cc02b001e059c018c3410c0d00ae00781670c0e0d0c015402da26e466c35f80ec805700c40f7892102ba003c0b3869f203a00b401586f10072142c0268065047e450c13383870241019600781ef02ce1a7c30f80e721fe04642f88064809b3af4174861f032100e60078167203a05740f7802d0d3e057449081ef061205e40578eb4805b003c377802b8612055c30f8178801f277441b800f12f20d0c3a1820b042e1a7c94185c520ae254406d82af023a276c38981e326fa259c0719394801f085c4c689790d3e27741058339139a248410c88830ed2152c4ec899f1fca41ec4b3400980fa3bb403b80d11eda01d473d8099005a3dac0a0802b1d5a00246e08045018e003c0da80711ed23d9c20184e91eca4a7c3be87cb017100260168f6b028201d473d8099001200e426e84e91ece06d406a9201006d00e6049802b005a3dac0c38039080e100c1fe80ca807300ac756802d1ed6026401c92b102f500e60048055241500ae0168f6b028201d473d8099001206ec6e080391ed2110c0268e21260a477c25a802b0b163d9401b83ed09ba149405e877f1aba3d9c025927c809b06ec6e080391ed2110c64c802d1ed6050403a8e7b0132061c004812501ba31cc7b3804b07fa06d49588d5d254a1c943968733022213747ae8533236212d49594039837a) (ReplayFast.packedGroup 6 0x8e433b855b103e01fc3e78a11244212a434f8a0d0bb2491420b9011010207fa026ca15014a12d402685411139013650883470dc2021c7f990892532284c3329107141d0056211801508b60c240098063009a0d0c6508607010e0072031c0150612004c1be83010336057475b8eb102aa38d444f85ef069a15cc57d404d8dfe22640f78efc802b005402686ff25fa4074009862b00d607bc05487de809b005422d801306fa0214303833500c6057403681db03ae02cc026833a80db0df41848e350392329407d404d809201b40264085802a116c0098423003a02143ec80890092152459d408992fe4fc44b8408581321524152400392b6000c4ac4015916e1a841a1860704aa43dc1848423010a026470c8014810b22dc33f93c70d420d1c34e83430c0e09542118fcf003a49b440e8753010a15240248adc810b004c4bd82e712d101d601291a0809b004c0ae804d0afa076c2ba8c17157205ac5b7406d80260cd403a818d03b201b4865918680db074491c404d851e0a4c07b804c80d71bfc80e85ef06fe022410b81ef1e1e078403240638bde0d0c04493850be205741bf8417011e08cc327826d04de11f422d80850daa01b47f1933300d607b4876806302da05a41ff83af1c0101b622d938508fa0d0c13684170466193c0ae808500da02343b7408981120eba046c47d004a1692036c6d5270a099c046808f17522ee40f6806d0266029c3b780b7212207aa042d01d1fbe18146a781091411018e6f78e9880bf269c009895d134a260c31c894880b3095c20f81dc80af4fc45ce401d802a00740098057164a079c4df833d19fa1ddc3a987c718c246a4477931125f2080c1db8c5480af0c240098057020207bc0f28ef900b60cf402c896080b73bbc030822080af1bf4650802d802e05741238eba803b005492592fd003a1bf4447401d8202151400b40158dc2005437f92fd002e1b8437f81010ab6004c0f29052802b005497e801d01323284016401d802a328400a8fdf25fa00b454c8ac7069e21ba00ac01d002a00b402b845b1532016c4f885ef0571016e354863b055e0ce400991fd12c1015e22d8092805b00740168057170a0cdc02d8a4d05f649dc358932d210231648af88231806466400b405b8bde300c04d801680af007401682d124da208c3868013272a44ac15781db130e25342f78084805b0b441a7835b0026261a00ac63b2496410c00a80570d52004c02d8901067a00b202dcac712c20d6c7e34057802a492c31d809300260cf44de835b03b647f41c7877b265a1dcc62c915f102e44846014015a086492c15580570126239481d8203067a2c8c92680152389015e92586a90556004c02b89b9048640ea02bc2af06b6076c93688230e1a44ac4f88ac704a20d0c7e7404986b6076c9368fd5225500b68fe8974803b007440e87c7161e00b45e98bd510ca410c5e7402d961e007440d876716b2086400b401d97a600740248bd6803b00b437e8bd300c6266c587801d06ee0dd4512891516b1007658780631336017c02d8101070a2f4c00e8f7f06a20d24512805716b1018e02f805b02020e145e48bd3003a158c7c9405f80b604041c28bc917a6007458791a500be266c09a8ffd03c239ba02fd1a517a60c2402d8101070a00741a2811310b607945ac83391e0100b688e805f005a016c4cd813517a62f545e48bd10be62c3c0cf90e680bf2f545e990e5144a2c3c88e811d17a100b65e9805b003a266c0168101070a1272016c02d13362f4c02d8bc9003a2c3c0868e812336047c28c85ac805b266c5e9805b1792205433c8b0f02fe00b4875405b80be4ef4512814302022f4c0508bd100b62f5202fc05f087a050c0808bd313361bf483b8017144a15cc551405f828604045df86fd1fcd016e08e8b0e80b3157400b4049a49a2c3a00bc01700920d145614049802e0cd40248b7d05a2004c4da804b869a076c9089306802f01245be9041187a310c00b8c45069e21bc62040178dba310c22d8ac300922df419b9041187a1bf40808c410c6617ec96d8a45002e012c4da81e1069a0e343bc87750f9e1d9c3308619062d01561a682c30255005e9de80168093492c1a18ac3002626d40248c45067a076c12581ef0dfa3282024c23b00922914561833d002626d40ed85a88093012467d8c4480932c74620924d103a208c3e3870d0092083461e88651885005e02c887d00aa015c00b8b7c80b31af49d98054802f310c62093bd003a0ddc61f85f3163a0d2400b4057a64a004a02acc41148a310c02b8b7d06ea2c74389805480af2c7462089151489015608e8c3e809711d42388bcb0bde2fe2024cac300260cf467e89b480530f64014400d801a02f2023c00d0fed011600680628063003493e401b801a078a00cc1e90b29005e7d8819f1efd003602d80570186025c0068019002e1bf429c834b0b2a039200bc0450096025c22f80c3002e00c441640178032003404b80c300ae015400b80e5006220ec00e910a802f006400680470abe005c00e801a808f0034061803110650066061800d00320114025809708be23ec02380ed001a030c07280450096025c22f88bf0696042a023c0c3001a20cc00986a1008a012c04b845f01450066022804b012e117c00680c3003220b446980130d42028c06180450096025c22f800d01da012400680c301ca)) (q (ReplayFast.packedGroup 6 0x34440c08d828097004c9b492c70062001c103801326d24b1c018800719ee065a023c013001e43b4680837c808b02440d1400f802607bc0228587001d011600981ef008a01d40214045802607b406a85a303dd010e0099369258e00c407f80078026001a01dc02d1fbe4f64219815d0a9a12f4695816f1bed00e625e865a805b116c00980390dae19e401d8209005900ee22d8013007205745a79007005900a636b869f005100de00983e1042d00d622d901d21d900be19b804a804f04b40c9400f8dfa00aa005c02700de051c5cf4009829248ec5ce4007a36207b2000c00b0002023478340018016003c02780071f46002474180011c7603740928fa50e964f7407487390f7216240c9400f800238ec007821f02da3b02007c00101e9002e00580071f4616247d2400b800e00243a580071f46002474180011c760374092800f1ef600bc113800b0a3a1e443d8872b01fa0b4401a924f19a900d60c380010be203d2017c00f000e3e8c0048e83000238ec092802f007e08da007c0071f4600041f983f71f423e9c66080471ef5002e0038fa3000212f471d4007800e002c8b78012801705040008fff01e9001e6608001a50600048b78cb680033c1c7d2858d00024a0c09e80811e0d00062d380090e963a0c7838fa5032a003c01b850100863c1c7d180091d060654093803f01a605a4760807900164ae41fc8fa101820fcc48d87af0f6a1c8439780e90002001c835928b044e3dec6e5813b1b7d002e7d18f9d221e12ec0804009801600240288035012e04c42d38036806b00240058e3d10b100260058f071f4a026c0498fa30b221aec7d2800b1e0e024c7d1859101360404004809509a500267d2800b1e0e024c7d18591013613740448009084600ec01a8fa0807704bc0608c5d064200ea004c0091f3e0e6c1fc800b1e0e024c7d1812f1f4a164404d84dd011233441dd86a3096a01ac7d080c107e6317448d87af008a4a842148d7280d700247cf83f907360eec66886a300163c1c0498fa3025e026c24580450f5e0214069404581363e940058f0701263e8c2c880b9001e372c05a80091f3e13f426e80890e421e8c8db809d0b0a3b0413d86e1038e0114421400980163c1c0498fa3025e3e942c8809b09ba02241f4891b0f5e1e241f28f9d00d63e8401a8009041500d621980d2801301ac7d084dd01263e8c1f4808900163c1c097809b1f4a164448d87af0f120f2c1ca83e51f3a0f3c3da8009242a02fc05d80b51ec235cc0478dca8013089c2fc8f7b006a3e9c00485c9045e3cea035c4dd0112024c7d183e900163c1c097809b1f4a164448d87af0f120f3c2ea83e51f3a1ed43c780c100d611e411385f71fb63e9a049c00b1e0e3e942c684f90136002c05180131982024c10d408d817602346b940a380163c1c7d2800f031e4824760409b8016169c00581370a463c1c0408cc08113022404bc00b198102263fc925b1f4a1a840448fa1087e025a044d25b0d42022404bcf9f03e2024e16e8f7a8113002c783861f1f4a11146e581cb038a0e8c04481b680a3002c783858d1f49002e00580931f4a051429e80f30c3e1fe40e08f9b1fe6014204ac7f90d42443a049ca7b24b603ca005c00b1d81023e062826b04c63cec1028ced081209ec1488fa70e7a32ec7a48f9d1f3e07dc97791d50bad023606080bf016a3e847b08dcb01134a842178263040a07ec67640859f463c1c26e8cc10b2e05a46798ec1096a443c03c851d25720fcc7d0408182d24774760407f99e61fe426782e103e2496a01ac40101ae00d203ec19d00fa06940d08d9280fb36840d58e5a80e30664015406d8d521a54160816b11e6059416a406b818210fc90a40678d2a0d3c156406388b600e600e803918be2b2c00989bb2612094c02940398686007400b8ca10dfa2b2c080833d002600e44dd81ef105d017612a8f130e86019c107401d802e152c00e404d802623fa014c5530a96005a012c45b004a2884014921b142100a62a48a14804b28540128a130ada287c4f78695143a4ff45d2881d0bda17ec3e38a1926c6284480f854b1419009650f8025144200a450b921b1422287405086650be616cc50a84990da21bf44fe88bb25fa27ba014c545142900960148025143e287433285f3143e1aa4370845b13de02bc00a8a0c8053009450e8a1f0d8200a450b830d103e285450f8a170f9e126c50c869d0a82150c5088a0d0952181c1dc85d9002229d2014c6c1004a287c50e86a90052207c40e90b50f9e1d4c3e38a150a922844254875b0d3e03dc8ce85d914320af48749041141a0cd41708635270627bc7eb86c305a900a60128a1f0d522edc50a4025943a137450f8a0f00ba0094332939b0d82457c25383d90fce00a45068a1109fe0e7c026823526364eec50c402580ba283c50f8a1d0dc2018c5088025012a283431a806b00da207c052926c80db17cc31d87e10f9e501c33083c508d2117c28081bf0b4901ae0318a110eb6009450a863b143e1aa44a385750dc6207c3f09407078a01f2031ca1f0d2617cc02682ac80bb287c50e8a1700c617cc0358a110d26145c02e807080d7285c50f806b103e19dc50a406b8d3e12a425a8a1f0be6285c26e90b50fc21f3ca0392210efe28342e186071432004487a4063942e283c50f8a1d09ba19949cd86c10c9e0f643f385ed142a) (ReplayFast.packedGroup 6 0x7000600241a28343002607bc002815d000200241a1834500260574002800303de001c4908071009a3a72000c0130a8a000454e8ad112ca051c2b18e9c8013002c22d8013000a000c0f780070c0e085c298850d06123bda003c45b0026002434586850cfe003c0ae903d003e03c4194822d04aa003403c8275000e415c11292ab23ee0f740ef4007801219fc007800702b9003e00793550011003e004867f0dae005c22d800303de002434586850cfe01c403d823f0526099c008800f002a013c80c85950032114c03b4015800600f2007c00300e2136400782230ca61332008c00300e2050c07785dc8013116c001801500e21afc0a6801303de0014045800900360d0c0ae823f052617c4136826726ca050c35f86d50bb212bc0a680110b2a006417186530de200c42668175055e19544a640118006004401984150999006e0048015029a116c35f80030116004c0f7801d22961854174815d003e415c12a912d0576006c8e18270803b002400a814d08b61afc001808b002607bc0388021003a194c02c82e9003e056c07580408043000c0f78594803b000c0f7848905d2057482b8255225a47e437880192811002636e800308b600547f986bf102a053400981ef00e20d0c89c80370ec200440048592802b007422d80030026085c00281ef002a153c031401d88b6004c001800503de340400ac30906fa0054778401780061bfa00ac00b00ca25bc1a68aa8801f12a40a686bf0006181c030823d0a06177403f8a7480170b44009800b000601c42a282d10001002e00282d1000607bc18486ff1df9001e00186ff0db10016001804a8003000c0038001172e2e7c0058ba10026079419e81ef00062e5c0028b9c8017000c5cb8013131615a4129400180161b841a18003067a1bfc000400b8006002c0388c848017004c00183090016275c02581ef067a016c4e9400b83c2000c184833d03de0d0c7774007800e00bc00989d4800f001c001802f0016004c4eb400b82d6004c0254007805e004c19b800303de00ac02589d3000b0c2402d400388b60014007801313a62b84001802f19422e72002c00f000a000c00a801d002e4bf400986d70cf2001c01081a8800f000c7ef8005002a4bf4009815d001e007400b80a1006a18145a780071dc205046a7803b001500860ea812303fa0d1c9af401d8006407200ac0031941003e00280030a92486c016400580060014007869f0089003e00186d6801700e43cb8fb6800b000c650800308b6066480e8005002a00a45f28be3155a01244ce4005802e0084570805700a5000e37e8003001e1734001800f0dfa00540028b690dfa003c001854b1741001637e80030016066422d8005130200bc034400f8686000c043800f1a020072007c0030c0e017a005c003010e1bf4630869f116e000c37e8c9700061bf45de80530332009c0a8845b00d2076c0af8b548007000c22d80530dfa004c00a804308b60c24009818d06fa002c0ae8eb08007116c184802300061b7c33f8607001e410437e8013067a0144196806304aa43dc7b940238006181c22d800f15961524570400f801e1bf400280032082116c1a7804720f217ec7e7806704a227b2007c00320821bf422d86df0c0e008c00a800e8047116c18486df0d1e19fc31d904124ea09549e383471f9e49b4023881d00461d4c285845b0c0e32d482080151e26080c1e088ef1c4e2b1a007c68f0026003c5508049131d003e35490790c6617ec01282511f9e0d6c1d5800e8007116c00986d5066a1bf4037805106120df402a8003007e01244b8403f8d2a18ec35486cf249a0d5415f91f300462074411886f19d20ab404f922f0ffa0acc158907b0e1a00fc09484e1113602b2001ca81000603e4926405580de014419a805d00061edc02a405d869e49b440e87530c7601b2028c05d00a2264c035825280cb0d3c032406f8daa22da035c575173901764b5805d154901961ad895a8063019478a84bd1c05009e03582d1004e27ac01889d4804f009c035c45b0131009e37e89d505a2009a034c0550dfa00542a58ab280ab2a1c009896515c21bf4572924d10361d9c0348055153901a637e8ae100260054021406589761304703402386aa008a02fc6fd063901760c380518dfa01ca01ac0750b4e04e401a404f802214c2025c1db00c9011e5a4804b169a011c59f86fd1696011c59f804b169a44745a386050be6013c1848f98809f1a8402587d11699012e22d8a8b002625ec0248b4a808f151459a40458a9200b2021d2750686410c02e4031802600c42a589a48063014c3708014804f004c2a4901d1379003e83f9108800f001c0078042800f003c0099369258e00c40038cf71d7605bc6b6400f802607b4063804b004e33dc3fc8047001e01f40d681af034e3632007c01303de07b4063800f0b3e012c01387f921da01149b492c700624e1402393511a021eec02f854b0391009e00981ed01aa4da49638031000e009c6b281811c55009e025801303de167c00781ed018e4da49638031000e013c2218027030a060421480691c5a020c831912f0f36032439081af2549009e009800726d24b1c0188d1f00264d440039369258e00c40f680c7001e012c02781ef0b3e161c0c18069010635546b3912f07e6032414081af06d61c943d9802709ba13948c08d2e809f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26042 : (runProg 6 (evenMask 217) (s26042,get4 s26042 0) p26042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h86 h91 h96 h109 h111 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26042 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5211 u91 91),Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z5713 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z7073,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),(R Z4346 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R Z5313 u91 91),Z1137,Z1137⟩,⟨Z2061,(R (R Z5819 u109 109) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2936 121),(R (R Z7247 u28 28) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z476,(R Z4629 u109 109),Z476,Z476⟩,⟨(R Z1364 u28 28),(R (R Z5423 u91 91) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2237 u111 111),(R (R Z6531 u28 28) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,Z7448,Z3317,Z3317⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4965 u91 91),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5546,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2424,Z6888,Z2424,Z2424⟩,⟨Z3635,(R (R Z7702 u28 28) u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z5234,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1919 u109 109),(R Z5735 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),(R Z7117 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,(R Z4406 u120 120),Z317,Z317⟩,⟨Z1177,Z5334,Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R Z5844 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7306 u64 64),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R Z545 u91 91),Z4670,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1475,(R (R Z5469 u91 91) u120 120),Z1475,Z1475⟩,⟨Z2268,Z6738,Z2268,Z2268⟩,⟨Z3382,(R Z7473 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z718,Z4996,Z718,Z718⟩,⟨(R u65 Z1698 65),(R Z5565 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,Z6923,Z2500,Z2500⟩,⟨Z3696,(R Z7758 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4118,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z5267,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z5764 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z7151 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4522 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5373,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),Z6150,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3039 121),(R Z7361 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4725 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u126 Z1533 126),(R Z5489 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u46 Z2349 46),(R Z6778 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3488,(R Z7577 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z737,(R Z5021 u109 109),Z737,Z737⟩,⟨Z1763,(R Z5655 u109 109),Z1763,Z1763⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,⟨Z3739,(R Z7826 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4258,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1104 86),(R (R Z5288 u109 109) u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2026,(R Z5787 u124 124),Z2026,Z2026⟩,⟨(R Z2880 u64 64),(R Z7185 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4574 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,(R (R Z5393 u109 109) u120 120),Z1320,Z1320⟩,⟨Z2193,(R Z6449 u28 28),Z2193,Z2193⟩,⟨Z3211,Z7424,Z3211,Z3211⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4942,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1566,Z5526,Z1566,Z1566⟩,⟨Z2407,(R Z6830 u28 28),Z2407,Z2407⟩,⟨Z3578,(R Z7651 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u32 Z768 32),Z5041,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1816,(R (R Z5683 u109 109) u120 120),Z1816,Z1816⟩,⟨Z2649,Z7043,Z2649,Z2649⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),(R (R Z5219 u91 91) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1863 68),Z5718,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),(R Z7079 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z225,(R Z4366 u91 91),Z225,Z225⟩,⟨Z1154,(R Z5320 u91 91),Z1154,Z1154⟩,⟨(R Z2077 u120 120),(R (R Z5825 u109 109) u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2943 121),(R Z7280 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4636 u109 109) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5427 u91 91) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z6666,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩,⟨⟨Z706,Z4970,Z706,Z706⟩,⟨(R u32 Z1620 32),(R Z5551 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2455 46),Z6895,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3642,(R Z7710 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4066,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z5250 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1939 46),(R Z5749 u120 120),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2745 117),(R Z7121 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z329,(R Z4412 u124 124),Z329,Z329⟩,⟨Z1181,Z5339,Z1181,Z1181⟩,⟨(R u121 Z2112 121),(R Z5859 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3000 57),(R Z7332 u28 28),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4682 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R Z5474 u91 91),Z1485,Z1485⟩,⟨Z2273,Z6746,Z2273,Z2273⟩,⟨Z3390,(R Z7478 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z722,Z5003,Z722,Z722⟩,⟨Z1712,(R Z5569 u124 124),Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6931 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3716,Z7770,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4213,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨Z2000,Z5769,Z2000,Z2000⟩,⟨(R u53 Z2821 53),(R Z7162 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4533,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5377,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,(R Z6249 u28 28),Z2176,Z2176⟩,⟨(R (R Z3075 u28 28) u64 64),Z7386,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4925,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u32 Z1554 32),(R (R Z5495 u91 91) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6784,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3505,(R Z7596 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z745,(R Z5026 u124 124),Z745,Z745⟩,⟨Z1782,Z5663,Z1782,Z1782⟩,⟨Z2602,(R (R Z6991 u28 28) u64 64),Z2602,Z2602⟩,⟨Z3752,(R Z7840 u111 111),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4290,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1113 86),(R Z5294 u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2030,(R Z5795 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7191 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5399 u120 120),Z1328,Z1328⟩,⟨Z2207,(R Z6497 u28 28),Z2207,Z2207⟩,⟨(R Z3235 u64 64),(R Z7431 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4946,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1570,Z5531,Z1570,Z1570⟩,⟨Z2411,(R (R Z6836 u28 28) u111 111),Z2411,Z2411⟩,⟨Z3593,(R Z7677 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z791,(R (R Z5051 u120 120) u124 124),Z791,Z791⟩,⟨(R u4 Z1827 4),(R Z5689 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,Z7056,Z2662,Z2662⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5225,Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z5725 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7087,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4386,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1161,(R (R Z5324 u91 91) u124 124),Z1161,Z1161⟩,⟨(R Z2081 u120 120),(R Z5831 u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2948 57),(R Z7292 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,(R Z4645 u109 109),Z515,Z515⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5446 u91 91) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2248,(R Z6720 u28 28),Z2248,Z2248⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z710,Z4974,Z710,Z710⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5555 u120 120),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2461,(R Z6906 u28 28),Z2461,Z2461⟩,⟨Z3651,(R (R Z7722 u28 28) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4084,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5255 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,Z5755,Z1957,Z1957⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),(R Z7126 u28 28),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4482 u109 109),Z334,Z334⟩,⟨(R u32 Z1200 32),(R Z5360 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),(R (R Z5870 u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R Z7344 u28 28),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4694 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1498 u125 125),(R Z5480 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2289 u124 124),Z6759,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3424,(R (R Z7487 u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z728,(R Z5009 u124 124),Z728,Z728⟩,⟨Z1743,Z5576,Z1743,Z1743⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6939,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3726,Z7789,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4222 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5277 u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2007,Z5774,Z2007,Z2007⟩,⟨(R u117 Z2845 117),(R Z7172 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4550,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5382 u109 109),Z1288,Z1288⟩,⟨(R Z2183 u110 110),Z6302,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7396 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,Z4930,Z615,Z615⟩,⟨(R u32 Z1558 32),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z6792 u64 64),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3564,(R Z7626 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z754 u111 111),(R Z5031 u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1796,Z5667,Z1796,Z1796⟩,⟨Z2610,(R Z7021 u64 64),Z2610,Z2610⟩,⟨Z3757,(R Z7848 u64 64),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4301 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5300 u124 124),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2038,(R Z5799 u124 124),Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R Z7199 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4598,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R Z5408 u120 120),Z1336,Z1336⟩,⟨Z2217,(R Z6513 u28 28),Z2217,Z2217⟩,⟨Z3246,(R Z7435 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4952 u91 91),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1593,Z5535,Z1593,Z1593⟩,⟨Z2415,(R Z6845 u111 111),Z2415,Z2415⟩,⟨Z3613,(R Z7688 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5198,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u4 Z1834 4),(R Z5699 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z7062,Z2668,Z2668⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5229,Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z5731 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z7108,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z4396,Z303,Z303⟩,⟨Z1167,Z5330,Z1167,Z1167⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z7298,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4653,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1470,(R Z5457 u91 91),Z1470,Z1470⟩,⟨Z2256,Z6733,Z2256,Z2256⟩,⟨Z3357,(R Z7467 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z714,Z4991,Z714,Z714⟩,⟨(R u1 Z1668 1),(R Z5560 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 Z2469 46),(R Z6916 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3688,(R (R Z7732 u28 28) u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4104,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5260 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5760,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u53 Z2807 53),Z7135,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4502 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1211 86),(R Z5365 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2140,(R Z5986 u28 28),Z2140,Z2140⟩,⟨(R u57 Z3014 57),(R Z7351 u28 28),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4709 u120 120) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z2293 u124 124),Z6769,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3430,(R Z7520 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z732,Z5015,Z732,Z732⟩,⟨Z1755,(R (R Z5581 u120 120) u124 124),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3732,(R (R Z7816 u64 64) u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4242 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),Z5284,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2016,(R Z5780 u124 124),Z2016,Z2016⟩,⟨(R Z2857 u120 120),Z7178,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z384,Z4562,Z384,Z384⟩,⟨(R Z1314 u28 28),Z5389,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2187 u110 110),Z6342,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R (R Z3206 u118 118) u125 125) 126),(R Z7412 u28 28),(R u126 (R (R Z3206 u118 118) u125 125) 126),(R u126 (R (R Z3206 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4937 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1562 32),Z5522,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,⟨Z3572,(R (R Z7640 u28 28) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z758,Z5036,Z758,Z758⟩,⟨Z1808,(R Z5672 u109 109),Z1808,Z1808⟩,⟨Z2634,(R Z7036 u64 64),Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4322 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5306,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z2055,(R Z5813 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2930 121),Z7225,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z456,Z4618,Z456,Z456⟩,⟨Z1340,(R Z5419 u91 91),Z1340,Z1340⟩,⟨Z2225,(R (R Z6522 u28 28) u111 111),Z2225,Z2225⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7441 u28 28) u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4959 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5541,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2419,(R (R Z6882 u64 64) u111 111),Z2419,Z2419⟩,⟨Z3617,(R (R Z7694 u28 28) u111 111),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z5204 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z5709 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,Z7068,Z2675,Z2675⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5212 u91 91),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z5714 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,Z7074,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4354 u91 91) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R Z5316 u91 91),Z1146,Z1146⟩,⟨Z2065,(R (R Z5820 u109 109) u124 124),Z2065,Z2065⟩,⟨(R u121 Z2937 121),(R Z7256 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4633 u109 109) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1366 u28 28),(R Z5424 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2238 u111 111),Z6594,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3319,(R Z7450 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4967,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u32 Z1608 32),(R Z5547 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2425,(R Z6890 u28 28),Z2425,Z2425⟩,⟨Z3637,(R (R Z7704 u28 28) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u91 91),Z5247,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z7118 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,(R Z4408 u120 120),Z322,Z322⟩,⟨Z1178,Z5335,Z1178,Z1178⟩,⟨(R u57 Z2100 57),(R (R Z5847 u120 120) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2980 121),Z7323,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z546,Z4672,Z546,Z546⟩,⟨Z1476,(R (R Z5470 u91 91) u124 124),Z1476,Z1476⟩,⟨Z2269,Z6739,Z2269,Z2269⟩,⟨Z3384,Z7474,Z3384,Z3384⟩⟩,⟨⟨Z719,(R Z4998 u120 120),Z719,Z719⟩,⟨(R u65 Z1700 65),Z5566,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6926,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3697,(R Z7762 u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4120,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z5268,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,(R (R Z5765 u109 109) u124 124),Z1986,Z1986⟩,⟨(R u53 Z2818 53),(R Z7155 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4524 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R Z5374 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z6162,Z2160,Z2160⟩,⟨Z3066,(R Z7367 u111 111),Z3066,Z3066⟩⟩,⟨⟨(R u68 Z592 68),(R Z4726 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5490 u91 91) u120 120),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u46 Z2350 46),Z6781,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z739,Z5022,Z739,Z739⟩,⟨Z1764,Z5656,Z1764,Z1764⟩,⟨Z2581,(R Z6982 u28 28),Z2581,Z2581⟩,⟨Z3741,(R (R Z7831 u64 64) u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4260,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1105 86),(R (R Z5289 u109 109) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2027 u111 111),(R Z5789 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u64 64),Z7186,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4576 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5394 u109 109) u124 124),Z1322,Z1322⟩,⟨Z2194,(R Z6450 u28 28),Z2194,Z2194⟩,⟨(R Z3232 u64 64),Z7425,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4943,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1567,Z5527,Z1567,Z1567⟩,⟨Z2408,(R Z6831 u28 28),Z2408,Z2408⟩,⟨Z3579,(R Z7659 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5042,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1818,(R (R Z5684 u109 109) u124 124),Z1818,Z1818⟩,⟨Z2658,Z7044,Z2658,Z2658⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z903 86),(R Z5221 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1864 68),(R Z5721 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7080,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z251 u22 22),Z4380,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1157,(R Z5321 u91 91),Z1157,Z1157⟩,⟨Z2078,(R Z5827 u109 109),Z2078,Z2078⟩,⟨(R u121 Z2944 121),(R Z7282 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R (R Z4637 u109 109) u124 124),Z493,Z493⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5428 u91 91) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨Z3337,(R Z7458 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z707,(R Z4971 u109 109),Z707,Z707⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5552,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u46 Z2456 46),(R Z6898 u111 111),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3644,(R (R Z7715 u28 28) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4068,Z35,Z35⟩,⟨(R u4 Z976 4),Z5251,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1942 46),(R Z5751 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2747 117),(R Z7122 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,Z4418,Z330,Z330⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5861 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3001 57),Z7341,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4690,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u125 125),(R Z5476 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2275,(R Z6747 u64 64),Z2275,Z2275⟩,⟨Z3413,(R Z7480 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z723,(R Z5004 u109 109),Z723,Z723⟩,⟨Z1729,Z5571,Z1729,Z1729⟩,⟨(R Z2505 u111 111),Z6934,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3719,(R Z7779 u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4214,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5273 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,(R Z5770 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z7165,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4540 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5378 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z6250 u28 28),Z2177,Z2177⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7387 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4926,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 Z1555 32),(R (R Z5496 u91 91) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6787,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3540,(R Z7604 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z748,Z5028,Z748,Z748⟩,⟨Z1787,(R Z5664 u109 109),Z1787,Z1787⟩,⟨(R Z2607 u118 118),(R Z7000 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3753,(R (R Z7841 u64 64) u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4293,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1114 86),(R Z5295 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z7192,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4588,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,(R Z5400 u124 124),Z1330,Z1330⟩,⟨Z2210,(R Z6502 u28 28),Z2210,Z2210⟩,⟨Z3237,Z7432,Z3237,Z3237⟩⟩,⟨⟨(R u14 Z657 14),(R Z4948 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,Z5532,Z1571,Z1571⟩,⟨Z2412,(R Z6837 u28 28),Z2412,Z2412⟩,⟨Z3594,(R Z7681 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z793,(R Z5055 u124 124),Z793,Z793⟩,⟨(R u4 Z1828 4),(R Z5690 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z7057 u28 28),Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5226,Z922,Z922⟩,⟨(R u53 Z1885 53),(R Z5726 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z7098,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨Z1163,(R Z5326 u91 91),Z1163,Z1163⟩,⟨(R Z2082 u120 120),(R (R (R Z5832 u109 109) u120 120) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2949 57),Z7295,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z523,(R Z4647 u109 109),Z523,Z523⟩,⟨Z1447,(R Z5453 u91 91),Z1447,Z1447⟩,⟨Z2250,Z6722,Z2250,Z2250⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩,⟨⟨Z711,(R Z4975 u120 120),Z711,Z711⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2463,Z6908,Z2463,Z2463⟩,⟨Z3683,(R (R Z7724 u28 28) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4088,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z5257,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4490,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z5362,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2131 u109 109),Z5958,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3011 57),(R Z7347 u28 28),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4696 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1499 u125 125),(R (R Z5481 u91 91) u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2290,Z6764,Z2290,Z2290⟩,⟨Z3425,(R Z7488 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z729,Z5011,Z729,Z729⟩,⟨Z1746,(R Z5577 u120 120),Z1746,Z1746⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3727,Z7801,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4223 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5278,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2009,(R Z5776 u124 124),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z7173,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4552,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u28 28),Z5383,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2184 u110 110),(R Z6306 u28 28),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z625,(R Z4933 u120 120),Z625,Z625⟩,⟨(R u32 Z1559 32),(R (R Z5505 u91 91) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6809,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3566,(R Z7633 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5032 u109 109) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1799,(R Z5668 u120 120),Z1799,Z1799⟩,⟨(R Z2611 u118 118),(R Z7026 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3763,(R (R Z7852 u64 64) u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4302 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5302,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2040,Z5801,Z2040,Z2040⟩,⟨(R u57 Z2927 57),Z7200,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4601,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5412 u120 120) u124 124),Z1337,Z1337⟩,⟨Z2219,(R Z6514 u28 28),Z2219,Z2219⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7437 u28 28),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4955 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1594,Z5536,Z1594,Z1594⟩,⟨Z2416,(R Z6847 u64 64),Z2416,Z2416⟩,⟨Z3614,(R Z7689 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z809 u96 96),Z5199,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u4 Z1836 4),(R (R Z5702 u120 120) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,(R Z7065 u111 111),Z2671,Z2671⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z5230,Z950,Z950⟩,⟨(R u117 Z1907 117),Z5732,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),Z7109,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z4397,Z304,Z304⟩,⟨Z1169,Z5331,Z1169,Z1169⟩,⟨(R u57 Z2091 57),(R Z5839 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),Z7301,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z541,(R Z4658 u120 120),Z541,Z541⟩,⟨Z1471,(R Z5463 u91 91),Z1471,Z1471⟩,⟨Z2258,Z6734,Z2258,Z2258⟩,⟨Z3359,Z7468,Z3359,Z3359⟩⟩,⟨⟨Z715,Z4992,Z715,Z715⟩,⟨(R u65 Z1689 65),(R Z5561 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,Z6917,Z2497,Z2497⟩,⟨Z3689,(R Z7740 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4108 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z5261,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5761 u109 109),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u53 Z2808 53),(R Z7136 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4510,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5366,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u46 Z2147 46),Z6022,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3015 57),(R (R Z7352 u28 28) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4711 u120 120) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1506 14),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2294 u124 124),Z6773,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3443,(R Z7530 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z733,(R Z5017 u120 120),Z733,Z733⟩,⟨Z1760,(R Z5583 u120 120),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6969,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3735,(R Z7820 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4244 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R Z5285 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2022,Z5782,Z2022,Z2022⟩,⟨Z2866,Z7179,Z2866,Z2866⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨Z1315,(R Z5390 u109 109),Z1315,Z1315⟩,⟨(R Z2188 u110 110),(R Z6346 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7421,(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4938,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1563 32),Z5523,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2404,Z6827,Z2404,Z2404⟩,⟨Z3574,(R Z7641 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z5037,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨Z1813,(R Z5677 u124 124),Z1813,Z1813⟩,⟨Z2635,Z7037,Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4328 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z5307 u120 120) u124 124),Z1129,Z1129⟩,⟨Z2057,(R Z5815 u124 124),Z2057,Z2057⟩,⟨(R u121 Z2932 121),(R Z7237 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4620,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1353,(R Z5420 u91 91),Z1353,Z1353⟩,⟨Z2230,(R Z6526 u28 28),Z2230,Z2230⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7442 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4960 u91 91),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5542,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2420,(R Z6883 u64 64),Z2420,Z2420⟩,⟨Z3619,(R (R Z7696 u28 28) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),Z5207,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5710,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,Z7070,Z2677,Z2677⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),(R (R Z5214 u91 91) u109 109),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1860 68),Z5716,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7076,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4356 u91 91) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1150,(R Z5317 u91 91),Z1150,Z1150⟩,⟨Z2067,(R Z5822 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2938 121),(R Z7262 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4634 u109 109) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1367,(R Z5425 u91 91),Z1367,Z1367⟩,⟨Z2239,Z6610,Z2239,Z2239⟩,⟨Z3323,Z7451,Z3323,Z3323⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4968,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u32 Z1609 32),(R Z5548 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2426,Z6892,Z2426,Z2426⟩,⟨Z3639,(R Z7706 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),Z5248,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u46 Z1935 46),(R Z5744 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2742 117),(R Z7119 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z327,(R Z4409 u124 124),Z327,Z327⟩,⟨Z1179,(R Z5336 u120 120),Z1179,Z1179⟩,⟨(R u57 Z2102 57),(R Z5851 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),Z7326,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4673,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,(R Z5472 u91 91),Z1479,Z1479⟩,⟨Z2270,Z6742,Z2270,Z2270⟩,⟨Z3385,(R Z7476 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z720,(R Z4999 u124 124),Z720,Z720⟩,⟨(R u65 Z1703 65),Z5567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6929 u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3708,(R (R Z7767 u64 64) u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5269 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,(R Z5767 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2819 53),(R Z7160 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4528,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z6190 u28 28),Z2164,Z2164⟩,⟨(R Z3073 u64 64),Z7381,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨(R u126 (R u86 Z1544 86) 126),(R (R Z5491 u91 91) u124 124),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z6782 u28 28),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3495,(R Z7579 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z742,Z5024,Z742,Z742⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨Z2582,(R Z6983 u28 28),Z2582,Z2582⟩,⟨Z3742,(R Z7834 u111 111),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4274,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1107 86),(R Z5291 u109 109),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2028 u111 111),(R (R Z5792 u109 109) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2883 u64 64),(R Z7187 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4577 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5396 u109 109),Z1325,Z1325⟩,⟨Z2196,(R Z6451 u28 28),Z2196,Z2196⟩,⟨(R Z3233 u64 64),Z7427,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4944 u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1568,(R Z5528 u120 120),Z1568,Z1568⟩,⟨Z2409,(R Z6833 u28 28),Z2409,Z2409⟩,⟨Z3589,(R Z7666 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z5044 u124 124),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u4 Z1822 4),(R Z5686 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z7048,Z2660,Z2660⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z908 86),Z5223,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,(R Z5722 u124 124),Z1871,Z1871⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7081 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u86 Z264 86),Z4382,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1158,(R Z5322 u91 91),Z1158,Z1158⟩,⟨(R Z2079 u120 120),(R (R Z5828 u109 109) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7286 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z512,(R (R Z4638 u109 109) u124 124),Z512,Z512⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5430 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨Z3339,Z7459,Z3339,Z3339⟩⟩,⟨⟨Z708,Z4972,Z708,Z708⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5553,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u46 Z2458 46),Z6901,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3645,(R Z7718 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4080,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z5252,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,(R Z5753 u109 109),Z1951,Z1951⟩,⟨(R u117 Z2748 117),(R Z7123 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z332,Z4420,Z332,Z332⟩,⟨(R u32 Z1187 32),(R Z5355 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2119 121),(R (R Z5863 u120 120) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3002 57),(R Z7342 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u125 125),(R (R Z5477 u91 91) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2279,Z6749,Z2279,Z2279⟩,⟨Z3415,(R Z7482 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨Z1734,Z5572,Z1734,Z1734⟩,⟨(R Z2506 u110 110),(R Z6935 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3722,Z7782,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4220,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R Z5274 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,(R Z5771 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2843 117),(R Z7166 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4542 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5379 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z6282 u111 111),Z2178,Z2178⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7391 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z607 14),Z4927,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u32 Z1556 32),(R Z5498 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2359 46),(R Z6790 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3550,(R Z7615 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z752,(R Z5029 u109 109),Z752,Z752⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨(R Z2608 u118 118),(R Z7006 u111 111),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3754,(R Z7842 u64 64),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4297 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1116 86),Z5297,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2033,Z5797,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z7193,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R Z5405 u124 124),Z1331,Z1331⟩,⟨Z2212,(R Z6506 u28 28),Z2212,Z2212⟩,⟨Z3242,(R Z7433 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4949 u124 124),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1572,Z5533,Z1572,Z1572⟩,⟨Z2413,(R (R Z6838 u28 28) u64 64),Z2413,Z2413⟩,⟨Z3595,(R (R Z7686 u64 64) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5193 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1831 4),Z5693,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z7058,Z2666,Z2666⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5227 u109 109),Z935,Z935⟩,⟨(R u53 Z1888 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z7101,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z301,(R Z4390 u109 109),Z301,Z301⟩,⟨Z1164,Z5328,Z1164,Z1164⟩,⟨Z2083,(R (R Z5834 u109 109) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R Z7296 u28 28),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z526,(R Z4648 u109 109),Z526,Z526⟩,⟨Z1464,(R Z5454 u91 91),Z1464,Z1464⟩,⟨Z2252,Z6725,Z2252,Z2252⟩,⟨Z3353,Z7463,Z3353,Z3353⟩⟩,⟨⟨Z712,(R Z4976 u124 124),Z712,Z712⟩,⟨Z1659,Z5558,Z1659,Z1659⟩,⟨(R u46 Z2465 46),Z6910,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3684,(R (R Z7726 u28 28) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4092 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z5258,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5757 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u53 Z2756 53),Z7128,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4493,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1205 u22 22),Z5363,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2136,Z5966,Z2136,Z2136⟩,⟨(R u57 Z3012 57),(R Z7348 u28 28),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4697 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R (R Z5482 u91 91) u109 109),Z1500,Z1500⟩,⟨(R Z2291 u124 124),Z6767,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3427,(R Z7501 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z730,(R Z5013 u109 109),Z730,Z730⟩,⟨Z1749,(R Z5578 u124 124),Z1749,Z1749⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6943 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3729,Z7810,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4238 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5280,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2010,Z5778,Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z7176,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4554,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1311 u28 28),(R Z5386 u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2185 u110 110),Z6326,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7400 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z637,(R Z4934 u124 124),Z637,Z637⟩,⟨(R u32 Z1560 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u46 Z2369 46) u62 62),(R Z6818 u28 28),(R (R u46 Z2369 46) u62 62),(R (R u46 Z2369 46) u62 62)⟩,⟨Z3568,(R Z7634 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5033 u109 109) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1802,(R Z5669 u124 124),Z1802,Z1802⟩,⟨Z2613,(R Z7028 u111 111),Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4310,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5303 u120 120),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z2044,(R Z5808 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2928 57),(R Z7201 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R Z4608 u120 120),Z436,Z436⟩,⟨Z1338,(R Z5414 u120 120),Z1338,Z1338⟩,⟨Z2223,(R Z6515 u28 28),Z2223,Z2223⟩,⟨(R Z3259 u125 125),(R Z7438 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4956 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1595,(R Z5538 u120 120),Z1595,Z1595⟩,⟨Z2417,(R Z6873 u64 64),Z2417,Z2417⟩,⟨Z3615,(R Z7691 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5200 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),(R Z5706 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z7066,Z2672,Z2672⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R Z5231 u120 120),Z956,Z956⟩,⟨(R u117 Z1909 117),Z5733,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z7112,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z306,Z4398,Z306,Z306⟩,⟨Z1175,(R Z5332 u109 109),Z1175,Z1175⟩,⟨(R u57 Z2093 57),(R Z5840 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z7304 u111 111),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4662 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R (R Z5465 u91 91) u109 109),Z1472,Z1472⟩,⟨Z2264,Z6736,Z2264,Z2264⟩,⟨Z3372,(R Z7471 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z716,(R Z4994 u109 109),Z716,Z716⟩,⟨(R u65 Z1692 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6919,Z2498,Z2498⟩,⟨Z3691,(R Z7747 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4110 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5264 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R Z5762 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z7139,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4518,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R Z5369 u120 120),Z1235,Z1235⟩,⟨(R u46 Z2149 46),Z6110,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3036 121),(R Z7359 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4718 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5487 u91 91) u109 109),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 Z2299 46),(R Z6776 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3465,(R (R Z7565 u64 64) u111 111),Z3465,Z3465⟩⟩,⟨⟨Z734,(R Z5018 u124 124),Z734,Z734⟩,⟨Z1761,(R Z5585 u124 124),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3737,(R Z7822 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4249,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5286 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),(R (R Z5783 u120 120) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2871,Z7182,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z389 1),Z4566,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z5391 u109 109),Z1317,Z1317⟩,⟨Z2189,(R Z6358 u28 28),Z2189,Z2189⟩,⟨(R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126),(R Z7422 u64 64),(R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3208 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4940,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1564,(R Z5524 u109 109),Z1564,Z1564⟩,⟨Z2405,(R Z6828 u64 64),Z2405,Z2405⟩,⟨Z3575,(R (R Z7642 u28 28) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z764 32),(R Z5038 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨Z2639,Z7038,Z2639,Z2639⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4330 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R Z5309 u120 120),Z1134,Z1134⟩,⟨Z2058,(R Z5817 u109 109),Z2058,Z2058⟩,⟨(R u121 Z2933 121),(R Z7238 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,(R Z4624 u109 109),Z464,Z464⟩,⟨Z1358,(R Z5421 u91 91),Z1358,Z1358⟩,⟨Z2235,(R (R Z6529 u28 28) u64 64),Z2235,Z2235⟩,⟨(R u126 Z3293 126),(R (R Z7443 u28 28) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z4962 u91 91) u120 120),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5543 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2421,Z6885,Z2421,Z2421⟩,⟨Z3620,(R Z7699 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z5208 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5711,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,(R Z7071 u28 28),Z2678,Z2678⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z891 86),(R Z5215 u91 91),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1862 68),(R Z5717 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7077,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4358 u91 91) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z5319 u91 91) u109 109),Z1151,Z1151⟩,⟨Z2071,(R (R Z5824 u109 109) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2942 121),(R Z7275 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4635 u109 109) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5426 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2240 u111 111),Z6654,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3325,(R Z7452 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z705,Z4969,Z705,Z705⟩,⟨(R u32 Z1614 32),Z5550,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2454,Z6894,Z2454,Z2454⟩,⟨Z3641,(R Z7707 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4064 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z5249,Z970,Z970⟩,⟨Z1937,(R (R Z5747 u120 120) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z7120 u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z328,(R Z4410 u124 124),Z328,Z328⟩,⟨Z1180,(R Z5337 u124 124),Z1180,Z1180⟩,⟨Z2105,(R Z5854 u124 124),Z2105,Z2105⟩,⟨Z2999,Z7330,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R Z4678 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,(R (R Z5473 u91 91) u109 109),Z1481,Z1481⟩,⟨Z2272,(R Z6745 u111 111),Z2272,Z2272⟩,⟨Z3386,Z7477,Z3386,Z3386⟩⟩,⟨⟨Z721,Z5001,Z721,Z721⟩,⟨Z1706,(R Z5568 u120 120),Z1706,Z1706⟩,⟨(R (R Z2503 u110 110) u111 111),Z6930,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3710,(R Z7768 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z5270,Z1018,Z1018⟩,⟨Z1998,Z5768,Z1998,Z1998⟩,⟨(R u53 Z2820 53),Z7161,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4530,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5376,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,Z6234,Z2166,Z2166⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7385 u111 111),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z602 14),Z4923,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,(R Z5494 u91 91),Z1553,Z1553⟩,⟨(R u46 Z2353 46),Z6783,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3498,(R Z7586 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z743,(R Z5025 u120 120),Z743,Z743⟩,⟨Z1776,(R Z5660 u124 124),Z1776,Z1776⟩,⟨Z2585,(R (R Z6989 u28 28) u111 111),Z2585,Z2585⟩,⟨Z3750,(R Z7836 u64 64),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4284 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1110 86),Z5293,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2029 u111 111),(R (R Z5793 u109 109) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2914 57),Z7190,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4578 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z5398,Z1326,Z1326⟩,⟨Z2198,(R Z6493 u28 28),Z2198,Z2198⟩,⟨(R Z3234 u64 64),Z7428,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z655 14),Z4945,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1569,(R Z5529 u124 124),Z1569,Z1569⟩,⟨Z2410,(R Z6834 u28 28),Z2410,Z2410⟩,⟨Z3591,(R Z7672 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z778 32),(R Z5048 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1825 4),Z5688,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,Z7053,Z2661,Z2661⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,Z5224,Z914,Z914⟩,⟨(R u53 Z1874 53),Z5724,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z7084 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u86 Z270 86),Z4384,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1160,(R (R Z5323 u91 91) u120 120),Z1160,Z1160⟩,⟨(R Z2080 u120 120),(R (R Z5829 u109 109) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2946,(R Z7290 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z514,(R (R Z4639 u109 109) u124 124),Z514,Z514⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5444 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2245,Z6718,Z2245,Z2245⟩,⟨Z3341,(R Z7460 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z709,Z4973,Z709,Z709⟩,⟨(R (R u32 Z1630 32) u64 64),Z5554,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2459,Z6902,Z2459,Z2459⟩,⟨Z3647,(R (R Z7720 u28 28) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4082,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5254 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z5754,Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R (R Z7125 u28 28) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z333,Z4478,Z333,Z333⟩,⟨(R u32 Z1191 32),Z5356,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2123 121),(R Z5867 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),(R Z7343 u28 28),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4693 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u125 125),(R (R Z5478 u91 91) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2281,(R Z6753 u28 28),Z2281,Z2281⟩,⟨Z3422,(R Z7486 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z725,(R Z5008 u120 120),Z725,Z725⟩,⟨Z1738,(R Z5574 u124 124),Z1738,Z1738⟩,⟨Z2507,Z6937,Z2507,Z2507⟩,⟨Z3725,(R Z7784 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4221 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z5276,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,Z5773,Z2004,Z2004⟩,⟨(R u117 Z2844 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4544 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5381,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2182,Z6286,Z2182,Z2182⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7395 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4929 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 Z1557 32),(R (R Z5500 u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6791,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3563,Z7621,Z3563,Z3563⟩⟩,⟨⟨(R Z753 u111 111),(R Z5030 u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1790,Z5666,Z1790,Z1790⟩,⟨(R Z2609 u118 118),(R Z7008 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3756,(R (R Z7847 u64 64) u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4298 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1119 86),Z5298,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2036,(R Z5798 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z7197,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4596,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,Z5407,Z1335,Z1335⟩,⟨Z2215,(R Z6510 u28 28),Z2215,Z2215⟩,⟨Z3244,(R Z7434 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4951,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1573,(R Z5534 u109 109),Z1573,Z1573⟩,⟨Z2414,Z6839,Z2414,Z2414⟩,⟨Z3596,(R Z7687 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5194,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),(R Z5695 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z7059,Z2667,Z2667⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,Z5228,Z938,Z938⟩,⟨(R u117 Z1900 117),(R (R Z5729 u109 109) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),(R Z7107 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,(R Z4392 u109 109),Z302,Z302⟩,⟨Z1165,Z5329,Z1165,Z1165⟩,⟨(R u57 Z2086 57),(R (R Z5836 u109 109) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z7297,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z532,Z4652,Z532,Z532⟩,⟨Z1469,(R (R Z5456 u91 91) u109 109),Z1469,Z1469⟩,⟨Z2254,Z6732,Z2254,Z2254⟩,⟨Z3355,Z7466,Z3355,Z3355⟩⟩,⟨⟨Z713,Z4978,Z713,Z713⟩,⟨(R u1 Z1663 1),(R Z5559 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),(R Z6914 u111 111),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3686,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4096,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z5259,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5758 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2806,(R Z7134 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R Z4498 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1209 86),Z5364,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u46 Z2137 46),Z5970,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3013 57),(R (R Z7350 u28 28) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4705,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),(R (R Z5483 u91 91) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2292 u124 124),(R Z6768 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3428,(R Z7511 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z731,Z5014,Z731,Z731⟩,⟨Z1752,Z5580,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3730,(R Z7811 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4240 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5282 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2013,(R Z5779 u120 120),Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R Z7177 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4558 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R Z5387 u124 124),Z1313,Z1313⟩,⟨Z2186,(R Z6338 u111 111),Z2186,Z2186⟩,⟨(R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126),(R Z7410 u64 64),(R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3205 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z639,Z4936,Z639,Z639⟩,⟨(R u32 Z1561 32),Z5521,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2402,Z6820,Z2402,Z2402⟩,⟨Z3570,(R Z7637 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z757 u111 111),(R Z5035 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1805,Z5671,Z1805,Z1805⟩,⟨Z2623,(R (R Z7035 u64 64) u111 111),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4314 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5304 u124 124),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2052,(R (R Z5811 u120 120) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2929 57),Z7220,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z440,(R Z4610 u124 124),Z440,Z440⟩,⟨Z1339,(R Z5416 u124 124),Z1339,Z1339⟩,⟨Z2224,(R (R Z6521 u28 28) u111 111),Z2224,Z2224⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7439 u28 28),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4958 u91 91) u109 109),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1599,(R Z5539 u124 124),Z1599,Z1599⟩,⟨Z2418,(R Z6877 u64 64),Z2418,Z2418⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),Z5201,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z5708,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R Z7067 u64 64),Z2673,Z2673⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z5232 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R Z5734 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2734 53),Z7116,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z316,Z4400,Z316,Z316⟩,⟨Z1176,Z5333,Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R Z5843 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2978 121) 126),Z7305,(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4664 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1473,(R Z5466 u91 91),Z1473,Z1473⟩,⟨Z2267,(R Z6737 u28 28),Z2267,Z2267⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩,⟨⟨Z717,Z4995,Z717,Z717⟩,⟨(R u65 Z1694 65),(R (R Z5563 u109 109) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2499,Z6920,Z2499,Z2499⟩,⟨Z3692,(R Z7753 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4112 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5265 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R Z5763 u109 109),Z1982,Z1982⟩,⟨(R u53 Z2810 53),Z7143,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4520,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),Z5372,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z6126 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3037 121),Z7360,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4720 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1531 86),(R Z5488 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2321,Z6777,Z2321,Z2321⟩,⟨Z3467,(R Z7567 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z736,Z5020,Z736,Z736⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,⟨Z3738,(R Z7824 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5287 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),(R Z5785 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,Z7183,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4569,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,(R Z5392 u109 109),Z1319,Z1319⟩,⟨Z2191,Z6382,Z2191,Z2191⟩,⟨(R u126 (R (R (R Z3209 u110 110) u118 118) u125 125) 126),(R Z7423 u28 28),(R u126 (R (R (R Z3209 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3209 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4941,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1565,Z5525,Z1565,Z1565⟩,⟨Z2406,(R Z6829 u28 28),Z2406,Z2406⟩,⟨Z3577,Z7647,Z3577,Z3577⟩⟩,⟨⟨(R u32 Z766 32),(R Z5039 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1815,(R Z5680 u109 109),Z1815,Z1815⟩,⟨Z2645,(R Z7042 u28 28),Z2645,Z2645⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4334 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z5311 u124 124),Z1135,Z1135⟩,⟨Z2060,(R Z5818 u109 109),Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R (R Z7245 u28 28) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z470,(R Z4626 u109 109),Z470,Z470⟩,⟨(R Z1363 u28 28),(R Z5422 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2236 u111 111),(R (R Z6530 u28 28) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7444,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4963 u91 91) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1603 u96 96),Z5544,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2423,Z6886,Z2423,Z2423⟩,⟨Z3633,(R Z7700 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R Z5210 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),Z5712,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z7072,Z2683,Z2683⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26042 ok26042)
