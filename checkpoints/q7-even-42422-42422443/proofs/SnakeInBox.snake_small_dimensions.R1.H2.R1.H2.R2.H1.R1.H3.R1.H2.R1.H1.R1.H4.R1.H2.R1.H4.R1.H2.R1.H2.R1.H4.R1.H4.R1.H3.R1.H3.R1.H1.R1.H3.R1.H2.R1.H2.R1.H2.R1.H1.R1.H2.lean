import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 16643981396) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1044959920737026108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454227529)) (node (node (lf 5033385995) (lf 3473791) (lf 5033385995) (lf 5033385995)) (node (lf 105015105904783) (lf 8412643134799017001006) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 7674566188674247294990) (lf 130306960629901) (lf 130306960629901)) (lf 8523735087)) (node (node (lf 12013723795) (lf 1026916381478387758) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8265105227498765598796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 104463671476246) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2089207)) (node (node (lf 794657) (lf 11543642156) (lf 794657) (lf 794657)) (node (lf 139100905971885) (lf 1022398488803180558) (lf 139100905971885) (lf 139100905971885)) (node (lf 2089167) (lf 7010609521500759752752) (lf 2089167) (lf 2089167)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 126459138850916) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 13959651408) (lf 7047094345) (lf 7047094345)) (lf 909421)) (node (node (lf 112709673787531) (lf 13825515598) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 1135002771931398190) (lf 3288702993) (lf 3288702993)) (node (lf 16040730831) (lf 120955809267726) (lf 16040730831) (lf 16040730831)) (lf 958515)) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 16577454231) (lf 1117005965339295822) (lf 16577454231) (lf 16577454231)) (node (lf 48934106603593) (lf 7674701303260138422298) (lf 48934106603593) (lf 48934106603593)) (lf 136904835801273)) (node (node (lf 1351717) (lf 139649654702126) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1022408384944848918) (lf 8523341871) (lf 8523341871)) (node (lf 15101272225) (lf 107764488110136) (lf 15101272225) (lf 15101272225)) (lf 3375405))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 783720898799976492) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175202411205714526218) (lf 7674566187574735667212) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1958059)) (node (node (lf 1187857) (lf 1106032) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 918836586081779770) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 103364025614356) (lf 123709085573325) (lf 123709085573325)) (lf 1728691)) (node (node (lf 5973155865) (lf 1144027563506122759) (lf 5973155865) (lf 5973155865)) (node (lf 16711622809) (lf 138546787516500) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 7674692299359418548256) (lf 136904298930329) (lf 136904298930329)) (lf 139104664395965)) (node (node (lf 8412526040113757855876) (lf 117660227125306) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 1022408385615937568) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280612) (lf 7969930293024530235454) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 9298167914032467279916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 5903633721598635327502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980484325)) (node (node (lf 11879456909) (lf 918828890909671468) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 9150611983537613340730) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 84672461881366) (lf 48933972369477) (lf 48933972369477)) (lf 16980549861)) (node (node (lf 2214813711) (lf 126452763590758) (lf 2214813711) (lf 2214813711)) (node (lf 855786745484361882) (lf 9298185957018279116896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 8560081973902582349860) (lf 68725987057749) (lf 68725987057749)) (lf 3416479)) (node (node (lf 3825541157) (lf 138552156323916) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 1022425978204897318) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 120960238452816) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 3154468899) (lf 125358687682646) (lf 3154468899) (lf 3154468899)) (node (lf 8486466154191170060422) (lf 1022425980218163268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642313)) (node (node (lf 13624254603) (lf 11543814188) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 95665028497454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 91268994875406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 1135002772535476270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 1008918474234003532) (lf 12819308723) (lf 12819308723)) (node (lf 14564384967) (lf 120956346138646) (lf 14564384967) (lf 14564384967)) (lf 2039929)) (node (node (lf 15033704600) (lf 98967723868206) (lf 15033704600) (lf 15033704600)) (node (lf 138551150198956) (lf 1044959917650018318) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555800657) (lf 104465416306736) (lf 53332555800657) (lf 53332555800657)) (lf 3326229))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 139653278580836) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564270279) (lf 15235481688) (lf 14564270279) (lf 14564270279)) (lf 892971)) (node (node (lf 918813498284261508) (lf 1089620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 98963563380788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893197967) (lf 82473304375316) (lf 13893197967) (lf 13893197967)) (lf 811059)) (node (node (lf 14429659287) (lf 1116994971095728186) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270038) (lf 9298122896727891165262) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287332425) (lf 118757591285786) (lf 53332287332425) (lf 53332287332425)) (lf 9187586568371679461560)) (node (node (lf 88255274378863047984037892) (lf 12080283700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 1044959918186889238) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 127555697705016) (lf 123709890896033) (lf 123709890896033)) (lf 3522861))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 8264952087519248678956) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 90169349013516) (lf 13758980235) (lf 13758980235)) (lf 1071986468854513834)) (node (node (lf 5435957263) (lf 16644104312) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 927843785336537146) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 114359142055956) (lf 123709085556881) (lf 123709085556881)) (lf 8121131109)) (node (node (lf 14563877015) (lf 136348368306260) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1008923971792142422) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 8117423164328507850784) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 139104597278908)) (node (node (lf 10847144904496058220550) (lf 12483166266) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441184869865881632) (lf 1044959918857977888) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 134705812644005) (lf 118760007204926) (lf 134705812644005) (lf 134705812644005)) (lf 3440955))) (node (node (node (lf 1253521) (lf 3219847) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 9298194935630231552044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 7010438366023221690382) (lf 114912724082885) (lf 114912724082885)) (lf 16980484269)) (node (node (lf 14027202705) (lf 1008900883457245228) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 927853679062138956) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076869) (lf 7010483406417541988374) (lf 51133264076869) (lf 51133264076869)) (lf 8523817079)) (node (node (lf 4228128783) (lf 138547391594608) (lf 4228128783) (lf 4228128783)) (node (lf 8389107771) (lf 9298276029010826690656) (lf 8389107771) (lf 8389107771)) (node (lf 16980386013) (lf 7969876235535350530084) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 7046897705) (lf 123159127523406) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115943860034904068) (lf 1022420481317765168) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 127558113624156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3211609) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 138552827412566) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 1044959921408114758) (lf 4899528773) (lf 4899528773)) (lf 136904835899593)) (node (node (lf 11476885643) (lf 12080021509) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 963865985285799982) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 101164599672846) (lf 44535523106831) (lf 44535523106831)) (lf 1144045712428351662)) (node (node (lf 10182981044251920580612) (lf 98964972666932) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16577454265) (lf 9150611993433217990732) (lf 16577454265) (lf 16577454265)) (node (lf 14430134423) (lf 7010483408616565243930) (lf 14430134423) (lf 14430134423)) (lf 13872496543863466033208)) (node (node (lf 1335331) (lf 11677630510) (lf 1335331) (lf 1335331)) (node (lf 516155) (lf 1022413882368851988) (lf 516155) (lf 516155)) (node (lf 1585320401323098192) (lf 114361021104176) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178789))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 139653412798566) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 78074720927756) (lf 15638012101) (lf 15638012101)) (lf 614443)) (node (node (lf 1171471) (lf 15033475168) (lf 1171471) (lf 1171471)) (node (lf 97318457409704) (lf 8412724202890844700724) (lf 97318457409704) (lf 97318457409704)) (node (lf 1712209) (lf 6493992585651732906004) (lf 1712209) (lf 1712209)) (lf 2007267)) (node (node (lf 2214797335) (lf 1026932874152804428) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 9150593980134220103758) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 90170691190816) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1040507)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358177) (lf 1022408385213284378) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 104466221613116) (lf 843875) (lf 843875)) (lf 3506479))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 103915460010125) (lf 8265069181109560524844) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 103363488743436) (lf 1679437) (lf 1679437)) (lf 7584194637)) (node (node (lf 3288604689) (lf 16912539772) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8412679170193105797178) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 127553281785876) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8389566549)) (node (node (lf 12416458905) (lf 1135024762768031830) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1035945569556414550) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810635) (lf 7969930276531855818784) (lf 1810635) (lf 1810635)) (lf 1720444884832141422)) (node (node (lf 15503581351) (lf 113263388508236) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 1022421580024102948) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 118760409858116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935))) (node (node (node (lf 1646745) (lf 3441021) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 7896044228741662457902) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849485) (lf 6789095451536813932558) (lf 121509793849485) (lf 121509793849485)) (lf 7584211047)) (node (node (lf 1812111379) (lf 1116987274514333740) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 9298086866831360507980) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045589) (lf 7305658333195195957270) (lf 64327672045589) (lf 64327672045589)) (lf 8523800663)) (node (node (lf 4228046863) (lf 102266124582956) (lf 4228046863) (lf 4228046863)) (node (lf 4094074925) (lf 1022398488668962828) (lf 4094074925) (lf 4094074925)) (node (lf 1843415) (lf 8560081975002093977638) (lf 1843415) (lf 1843415)) (lf 3293449)) (node (node (lf 15637749927) (lf 136353267253326) (lf 15637749927) (lf 15637749927)) (node (lf 1026930679425286276) (lf 15235153968) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1908841) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 15033303136) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 1022438075651555408) (lf 5436416069) (lf 5436416069)) (lf 1049465172316979368)) (node (node (lf 9887652990688889487364) (lf 12483338298) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 9298167915131978907694) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920480632667160590) (lf 107761669537806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 111225344864161882050265136)) (node (node (lf 83572884127876) (lf 98964972896308) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819259559) (lf 1135019264605814860) (lf 12819259559) (lf 12819259559)) (node (lf 135804116066455) (lf 7674638252865355120666) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 11208532131) (lf 126455514972206) (lf 11208532131) (lf 11208532131)) (node (lf 1040447) (lf 1044959918052671508) (lf 1040447) (lf 1040447)) (node (lf 15101305049) (lf 7674692312553558081592) (lf 15101305049) (lf 15101305049)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 138555109113976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443769540) (lf 7674512144379207122956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941707)) (node (node (lf 927820697673220230) (lf 15435874311) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318323159184) (lf 9298185932829023305780) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434513) (lf 8560081965106489327636) (lf 62127843434513) (lf 62127843434513)) (lf 2023635)) (node (node (lf 3825410069) (lf 1135019265209892940) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9371981930616901648462) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 96767761055776) (lf 136904298930391) (lf 136904298930391)) (lf 14020088513050675347516)) (node (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 1022435873004388378) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 118759872987196) (lf 1859747) (lf 1859747)) (lf 3375413))) (node (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 9298122878036193493036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 120955675049996) (lf 44535388872717) (lf 44535388872717)) (lf 7315693613)) (node (node (lf 10805715087) (lf 17046757502) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 1008908578629353530) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761491) (lf 6936669408524805292054) (lf 1761491) (lf 1761491)) (lf 7852433461)) (node (node (lf 12550627475) (lf 1035953267547095140) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1144031961552912470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 120957017227296) (lf 1663131) (lf 1663131)) (lf 14093884496544902529086)) (node (node (lf 3288670247) (lf 125358016593996) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 1022413883576811558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 118760544075846) (lf 1892455) (lf 1892455)) (lf 3473729))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 918829987132964910) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 84671925010446) (lf 121510062301325) (lf 121510062301325)) (lf 8523735143)) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1035940071327039564) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 101165136543766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130775)) (node (node (lf 1288063580033433614) (lf 117659287601196) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 11658900734477227950124) (lf 1022431474018287628) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 17114603735) (lf 127554489745446) (lf 17114603735) (lf 17114603735)) (lf 3244301)) (node (node (lf 12416589993) (lf 15033172052) (lf 12416589993) (lf 12416589993)) (node (lf 47834057990211) (lf 12348842040) (lf 47834057990211) (lf 47834057990211)) (lf 66528037642343) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 3020251171) (lf 16912449620) (lf 3020251171) (lf 3020251171)) (node (lf 127008023109831) (lf 15235252284) (lf 127008023109831) (lf 127008023109831)) (lf 62129454227497)) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 927837188266770478) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 87970459942926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449731119)) (node (node (lf 14161207443) (lf 1035923580733145134) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 9298122895628379537484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 7674737329858134196246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16577781975)) (node (node (lf 6509830169) (lf 136350985551916) (lf 6509830169) (lf 6509830169)) (node (lf 103916332548268) (lf 1022401787338113038) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114521807) (lf 7674692308155511570480) (lf 17114521807) (lf 17114521807)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 15301738596) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 1022438076188426328) (lf 7047159881) (lf 7047159881)) (lf 893027)) (node (node (lf 112711552835723) (lf 13825064967) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 1144009971320356910) (lf 7583703085) (lf 7583703085)) (node (lf 14027448463) (lf 127552879132686) (lf 14027448463) (lf 14027448463)) (lf 974947)) (node (node (lf 5838675991) (lf 1008908580038639674) (lf 5838675991) (lf 5838675991)) (node (lf 16577257623) (lf 8265105228598277226574) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882133) (lf 7969849208440028119066) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521933528)) (node (node (lf 55528894308389) (lf 102266661453876) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 1022425977131155478) (lf 12819325103) (lf 12819325103)) (node (lf 15101206689) (lf 114361557975096) (lf 15101206689) (lf 15101206689)) (lf 3391789))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 7895990184446622285868) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 87970325725196) (lf 13893214411) (lf 13893214411)) (lf 1859787)) (node (node (lf 1140973581) (lf 16643981317) (lf 1140973581) (lf 1140973581)) (node (lf 1482931) (lf 9298077849736501100602) (lf 1482931) (lf 1482931)) (node (lf 123709085573321) (lf 7305766418486741418004) (lf 123709085573321) (lf 123709085573321)) (lf 1108019663920054450)) (node (node (lf 10268893333) (lf 125353251864660) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280873) (lf 1135043453861691476) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570696) (lf 103364830920736) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104127525053)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010400) (lf 1022424878290599968) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076771388835266596) (lf 8117504245614475083838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 6493929531958414721038) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906676941)) (node (node (lf 14026940557) (lf 927836090164428844) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 1135009369001164858) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369429) (lf 6493974572352735019030) (lf 48933972369429) (lf 48933972369429)) (lf 16980549813)) (node (node (lf 4228128795) (lf 1117019160351539302) (lf 4228128795) (lf 4228128795)) (node (lf 1548349) (lf 9371972933313251541088) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 96768029491236) (lf 68725987057741) (lf 68725987057741)) (lf 3514795)) (node (node (lf 7046766629) (lf 139651667968076) (lf 7046766629) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 1044959919260631078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 127557308317776) (lf 131407277777063) (lf 131407277777063)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 126458199326806) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489772093574) (lf 15235317828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66528037642281)) (node (node (lf 10403045515) (lf 11543830572) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1135002771931168814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 7010555459613533536270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415)) (node (node (lf 1220629) (lf 837768495663366196) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 9298167931624653324364) (lf 12416606359) (lf 12416606359)) (node (lf 16577667287) (lf 127553416003606) (lf 16577667287) (lf 16577667287)) (lf 66527500640313)) (node (node (lf 15033704592) (lf 102266258800686) (lf 15033704592) (lf 15033704592)) (node (lf 138551150149804) (lf 15234875406) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555800609) (lf 7674728336952530599984) (lf 53332555800609) (lf 53332555800609)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 15435956326) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 1044959922884509788) (lf 15638012103) (lf 15638012103)) (lf 909411)) (node (node (lf 7527046280383705464964) (lf 688135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 1116991671688134708) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 6493974571253223391252) (lf 13893165199) (lf 13893165199)) (lf 679987)) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986675349635222) (lf 9371909873022863589454) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769429) (lf 120956614574106) (lf 66526963769429) (lf 66526963769429)) (lf 1121531562716496056)) (node (node (lf 88255274414891845003001860) (lf 117659824472116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 15234940950) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709622460577) (lf 7674701321951836094524) (lf 123709622460577) (lf 123709622460577)) (lf 3359023))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 8264979109117012951084) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695947) (lf 7674638245168773726220) (lf 1695947) (lf 1695947)) (lf 1941613)) (node (node (lf 2214731789) (lf 16912449541) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 9150512904345811009594) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 118757188632596) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121131093)) (node (node (lf 10805780629) (lf 136347495596039) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 9298167937122211463254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 104464342564896) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 139104060407996)) (node (node (lf 10847144907794660253702) (lf 136351925076026) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 15235022880) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 120959030493246) (lf 128108474179749) (lf 128108474179749)) (lf 3473723))) (node (node (node (lf 1384593) (lf 3375485) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 1116987273641852972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 82472901722126) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 1026915281966759980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 8265069198701746569292) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076821) (lf 7674566193072293806102) (lf 51133264076821) (lf 51133264076821)) (lf 8121147495)) (node (node (lf 1812127759) (lf 1135043454465704056) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 9372081019704308629600) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 8117450188125295378468) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 11342766245) (lf 125358150811726) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311491) (lf 1022431476434206768) (lf 125907840311491) (lf 125907840311491)) (lf 9076870068535266394278) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 139652339056726) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 15235334214) (lf 5436416071) (lf 5436416071)) (lf 136904835899561)) (node (node (lf 13624369291) (lf 12080685108) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9298122879135705120814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 103363622961166) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 62129454063665)) (node (node (lf 83418980840614172431630340) (lf 98961684070407) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 9150621000632472748108) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 7674566195271317061658) (lf 118211661586583) (lf 118211661586583)) (lf 13872496542763149099064)) (node (node (lf 2617548835) (lf 117659421818926) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 1022425976996937748) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401323098144) (lf 118759067680816) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195173))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 90671650296583557193433100) (lf 16643981424) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335817) (lf 5903624713299868942348) (lf 14564335817) (lf 14564335817)) (lf 109412288176133264657432618)) (node (node (lf 5301985295) (lf 15033491552) (lf 5301985295) (lf 5301985295)) (node (lf 797232803100295312) (lf 1008905280094470196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412365) (lf 7231862348601457147924) (lf 53331750412365) (lf 53331750412365)) (lf 2007251)) (node (node (lf 3825410071) (lf 1035940073407561804) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 9298167932724164952142) (lf 3825639465) (lf 3825639465)) (node (lf 103972048106303450790821912) (lf 91270202834976) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1007675)) (node (node (lf 99517413531813) (lf 12080513076) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228325425) (lf 1022413882771505178) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 107764756545596) (lf 1876195) (lf 1876195)) (lf 3522863))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 130304812884133) (lf 94565516869676) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921869) (lf 104463000387596) (lf 44535388921869) (lf 44535388921869)) (lf 7584194605)) (node (node (lf 5436088337) (lf 17046683653) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 9298122885732774887482) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 5903651740395191353366) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389566517)) (node (node (lf 14563942553) (lf 1144031961552699399) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 9298194958719975735382) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 8117504229121800667168) (lf 1810587) (lf 1810587)) (lf 14093884496544902529086)) (node (node (lf 8486285992611741450374) (lf 13690896460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 1022431475628900388) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 120959433146436) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375425))) (node (node (node (lf 1646761) (lf 3473789) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 8264979110216524578862) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 6936669404126758780942) (lf 121510062301381) (lf 121510062301381)) (lf 8523751535)) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1812127763) (lf 1812127763)) (node (lf 134702859493557) (lf 9371873843126332932172) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 7010555464011580047382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798679)) (node (node (lf 1288063580436119574) (lf 112161729380396) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8389107765) (lf 1022405085738827788) (lf 8389107765) (lf 8389107765)) (node (lf 1843407) (lf 96768163708966) (lf 1843407) (lf 1843407)) (lf 3326217)) (node (node (lf 11879653541) (lf 138552290541646) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878448541828) (lf 11812167728) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454243941) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 136354475212896) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 1044959922079203408) (lf 5973286981) (lf 5973286981)) (lf 9150634525732254580904)) (node (node (lf 9887797105876965343236) (lf 12483354682) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719401) (lf 9371954891426951331886) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 108861181181966) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510795824)) (node (node (lf 810731505810817156) (lf 1116991671687872519) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259543) (lf 1144026463994773580) (lf 12819259543) (lf 12819259543)) (node (lf 9076770979996205891734) (lf 96767358402586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641238745)) (node (node (lf 11476967587) (lf 11677859886) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 15234924564) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 103366441533496) (lf 15101305041) (lf 15101305041)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 139654620758136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 81373255860236) (lf 1663051) (lf 1663051)) (lf 1941675)) (node (node (lf 7600842263877932630150) (lf 15436144742) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1116991671688364084) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 96766955749396) (lf 62128917192781) (lf 62128917192781)) (lf 2023603)) (node (node (lf 5972893717) (lf 1026933973664432206) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1135020364117442638) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 7674674284960909033504) (lf 136903762043081) (lf 136903762043081)) (lf 14020088513050675216444)) (node (node (lf 8412490009117514285188) (lf 112162668904506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107681) (lf 1044959918455324698) (lf 4094107681) (lf 4094107681)) (node (lf 1876069) (lf 120958896275516) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 9371909854331165917228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 127552744914956) (lf 51132727140365) (lf 51132727140365)) (lf 8389501005)) (node (node (lf 11879456911) (lf 783720902088310828) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 9298167921729048674362) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 7010456384819777716246) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 12550627467) (lf 125353251962980) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221098) (lf 9298276023513268551766) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120960373571738) (lf 127554087092256) (lf 120960373571738) (lf 120960373571738)) (lf 17114718399)) (node (node (lf 3825541159) (lf 126457528238156) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 1022418281623388198) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 127556637229126) (lf 57731273252903) (lf 57731273252903)) (lf 3522881))) (node (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 8265060175009817395246) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 6493974567954688507918) (lf 130306155323533) (lf 130306155323533)) (lf 7449927759)) (node (node (lf 12013707411) (lf 927837189676056622) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 112157702914124) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 103364159832086) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1022435872064864268) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603727) (lf 6936804530807277813808) (lf 17114603727) (lf 17114603727)) (lf 3260685)) (node (node (lf 15637815465) (lf 15301640276) (lf 15637815465) (lf 15637815465)) (node (lf 56630151012419) (lf 15235219512) (lf 56630151012419) (lf 56630151012419)) (lf 62129454243913) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 17046683732) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 1044959920871243838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500738633)) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9371873826633658515502) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 6493992582353198022670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439)) (node (node (lf 12013756563) (lf 95666438012974) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8412724216084984234060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 114359276273686) (lf 14564384979) (lf 14564384979)) (lf 2023655)) (node (node (lf 10805772432) (lf 138550008840236) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 1022408384407977998) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139653010866382) (lf 103365904662576) (lf 139653010866382) (lf 139653010866382)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 1044959922616074328) (lf 13490512069) (lf 13490512069)) (lf 1007725)) (node (node (lf 112711552868493) (lf 13825531982) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 8264979113515059462196) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 5903633724897170210836) (lf 131405666967695) (lf 131405666967695)) (lf 974931)) (node (node (lf 10256777027746147745798) (lf 1026922978548154426) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855785096216887446) (lf 8486466157483194499150) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603545) (lf 104463939911706) (lf 48934106603545) (lf 48934106603545)) (lf 1121531563521933496)) (node (node (lf 55528894341157) (lf 112162266251316) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 1022431474689376278) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961617) (lf 118759604551736) (lf 123709890961617) (lf 123709890961617)) (lf 3440941))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 8264925065921484406828) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 6493992581253686394892) (lf 13758980291) (lf 13758980291)) (lf 1859755)) (node (node (lf 2214731791) (lf 16644087928) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 8265069188806141919290) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573265) (lf 104463537258516) (lf 123709085573265) (lf 123709085573265)) (lf 2007157)) (node (node (lf 10805780631) (lf 126452763508820) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280857) (lf 8412724221582542372950) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008925627905540248) (lf 7674701306558673305632) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104597410012)) (node (node (lf 10846892702916925472774) (lf 125356808634426) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1441185969645944864) (lf 1022425977802244128) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 130307766132901) (lf 114361960628286) (lf 130307766132901) (lf 130307766132901)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 1026915280557473836) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 6789077437138304417806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906676909)) (node (node (lf 11879587985) (lf 94566926155820) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 1144016568390123578) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 6789122477532624715798) (lf 51132995625029) (lf 51132995625029)) (lf 16443547829)) (node (node (lf 2214780943) (lf 1135033558861054054) (lf 2214780943) (lf 2214780943)) (node (lf 4094124085) (lf 1135030259722092640) (lf 4094124085) (lf 4094124085)) (node (lf 68725718556749) (lf 101166076067876) (lf 68725718556749) (lf 68725718556749)) (lf 3547567)) (node (node (lf 3825606697) (lf 13825114190) (lf 3825606697) (lf 3825606697)) (node (lf 97926681079912863791333380) (lf 15235072038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 120960775323736) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3473751) (lf 548875) (lf 548875)) (node (lf 3154468875) (lf 14362214486) (lf 3154468875) (lf 3154468875)) (node (lf 8486466157489704943750) (lf 1022431477910601798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 108807751456828358694338600)) (node (node (lf 11476787339) (lf 11678031918) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 8265105211006091182126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 8560081961807954444302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718383)) (node (node (lf 46732801122323) (lf 918833288956182580) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308711) (lf 9371954907919625748556) (lf 12819308711) (lf 12819308711)) (node (lf 14564384919) (lf 6493974574551758274586) (lf 14564384919) (lf 14564384919)) (lf 13872496543863466164312)) (node (node (lf 123156108083344) (lf 112161863598126) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 1022401787740766228) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 107763951239216) (lf 53332555735073) (lf 53332555735073)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 15235514460) (lf 14027399365) (lf 14027399365)) (lf 909355)) (node (node (lf 918828891447050372) (lf 1106004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526737) (lf 1135006070466052148) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 6789122476433113088020) (lf 16040714383) (lf 16040714383)) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 927853682350473292) (lf 1253401) (lf 1253401)) (node (lf 1107989974287171734) (lf 8412724217184495861838) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287332377) (lf 127553684439066) (lf 53332287332377) (lf 53332287332377)) (lf 1121530463204868280)) (node (node (lf 88255274414894044026257412) (lf 123157382692916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228358201) (lf 1022405086678351898) (lf 4228358201) (lf 4228358201)) (node (lf 1013430876934635680) (lf 7969849227131725791292) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408175))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 9150422824656682041388) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 96766418878476) (lf 1663171) (lf 1663171)) (lf 7584194661)) (node (node (lf 3288473613) (lf 16912523388) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 9371873833230728282170) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 8560280123490093989908) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131061)) (node (node (lf 12416393365) (lf 138547391594580) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 9371954913417183887446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 107762877497376) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1139544861982818492)) (node (node (lf 11745419427) (lf 138550948364346) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 1022408385884373028) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 127556100358206) (lf 134705543946405) (lf 134705543946405)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3391869) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 1135001672419770412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849541) (lf 5903651735997144842254) (lf 121509793849541) (lf 121509793849541)) (lf 1135037413527748780)) (node (node (lf 1204243) (lf 1035922481221517356) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 8412643151291691417676) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 7969714098252183502870) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 4228079639) (lf 95669054717996) (lf 4228079639) (lf 4228079639)) (node (lf 68723570860085) (lf 1135033558256975974) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 114360215797796) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 11879653543) (lf 126457662455886) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 1044959919931719728) (lf 918844288368394372) (lf 918844288368394372)) (lf 9076843046387410583718) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 125359358771296) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 1022435876628267088) (lf 5973286983) (lf 5973286983)) (lf 1117020816129425608)) (node (node (lf 7453250302387237781643) (lf 12080021511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 9371909855430677545006) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551566) (lf 7969849201842958352398) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13577312605488510992464)) (node (node (lf 10182981059645284720644) (lf 1026919680013271092) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16577405095) (lf 9298194953222417596492) (lf 16577405095) (lf 16577405095)) (node (lf 14430036119) (lf 7969714100451206758426) (lf 14430036119) (lf 14430036119)) (lf 136905775456473)) (node (node (lf 2885984291) (lf 123156980039726) (lf 2885984291) (lf 2885984291)) (node (lf 516143) (lf 1022431474555158548) (lf 516143) (lf 516143)) (node (lf 1585320401323032608) (lf 120958090969136) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260709))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 16912449648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 6051198665889813790732) (lf 15638077641) (lf 15638077641)) (lf 1958125)) (node (node (lf 113811198697611) (lf 15301910628) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318457409680) (lf 9298167918430513791028) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843434573) (lf 8117306064141126238228) (lf 62127843434573) (lf 62127843434573)) (lf 2007219)) (node (node (lf 5972893719) (lf 112159112429644) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 9371954909019137376334) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584074776) (lf 7010555469509138186272) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072701)) (node (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228325409) (lf 1022425977399590938) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 108864268189756) (lf 1892579) (lf 1892579)) (lf 3244337))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 130304812884109) (lf 8265105209906579554348) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688525) (lf 107761535320076) (lf 51132458688525) (lf 51132458688525)) (lf 8389501029)) (node (node (lf 5436219409) (lf 17046741118) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 8412724206189379584058) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 6493947550754970746902) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852564565)) (node (node (lf 14564139161) (lf 123154228707424) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 9371981935014948159574) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728715) (lf 114359947362336) (lf 1728715) (lf 1728715)) (lf 1720444884832141374)) (node (node (lf 1384489) (lf 117661435084876) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 1044959919126413348) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 127556503011396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408193))) (node (node (node (lf 7379454317793767374980) (lf 3506557) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 9371783754641110941742) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 7010456380421731205134) (lf 114912724033677) (lf 114912724033677)) (lf 7584211023)) (node (node (lf 3422740499) (lf 810743599364210734) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 963882476215369804) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 7674638250666331865110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114800375)) (node (node (lf 1288063580436119566) (lf 113261241024556) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8389107757) (lf 1022407284762116108) (lf 8389107757) (lf 8389107757)) (node (lf 2089185) (lf 101166210285606) (lf 2089185) (lf 2089185)) (lf 3178765)) (node (node (lf 12416524453) (lf 139651802185806) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878649892996) (lf 1022435875017654328) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66527500755045) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 138553498501216) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 13959454800) (lf 7047028805) (lf 7047028805)) (lf 1117020816129196200)) (node (node (lf 81000834017446539126980612) (lf 13691297868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 8486529190285791756334) (lf 3288719377) (lf 3288719377)) (node (lf 14027448519) (lf 114358739402766) (lf 14027448519) (lf 14027448519)) (lf 974965)) (node (node (lf 98966046916740) (lf 1135006071070359604) (lf 98966046916740) (lf 98966046916740)) (node (lf 12013854871) (lf 9372081008709192351820) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 101165404979226) (lf 1777753) (lf 1777753)) (lf 136905641238713)) (node (node (lf 12013838499) (lf 136351119769646) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1022405086409916438) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304993) (lf 7674701319752812838968) (lf 15101304993) (lf 15101304993)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (node (lf 103915728511147) (lf 139654889193596) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 82472767504396) (lf 5302231115) (lf 5302231115)) (lf 1958115)) (node (node (lf 927837190414786694) (lf 917509) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3959857203) (lf 7600977394952135344186) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 101165002326036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859795)) (node (node (lf 3825475609) (lf 113258624057422) (lf 3825475609) (lf 3825475609)) (node (lf 16711622837) (lf 9298276019115222040654) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 101165807632416) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050138345532)) (node (node (lf 8412526037914533249156) (lf 113262180548666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094042145) (lf 15234973722) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 127555966140476) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 8412724198492798189612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 81373390077966) (lf 51132458639373) (lf 51132458639373)) (lf 8389500973)) (node (node (lf 14026940559) (lf 810742499852582956) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 9371954898024021098554) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 7674539171474529533974) (lf 1728707) (lf 1728707)) (lf 16712114405)) (node (node (lf 102264984453258) (lf 1117018059967332359) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295844221082) (lf 8486529217773582450784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 7674593222366639472676) (lf 1810525) (lf 1810525)) (lf 140204243271870)) (node (node (lf 7046766631) (lf 13691125836) (lf 7046766631) (lf 7046766631)) (node (lf 55531042021443) (lf 1022420480646676518) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 8117540284307098763344) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 131404458762415) (lf 9298077843139431333934) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 6789122473134578204686) (lf 130306960629957) (lf 130306960629957)) (lf 7449927727)) (node (node (lf 14161191059) (lf 95666437783598) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1135019264605585484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 7674701301061115166742) (lf 48934106488855) (lf 48934106488855)) (lf 17114783975)) (node (node (lf 270361) (lf 125355869110316) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 1044959917515800588) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761487) (lf 7674674293757002055728) (lf 1761487) (lf 1761487)) (lf 3326221)) (node (node (lf 15637881001) (lf 15435874388) (lf 15637881001) (lf 15637881001)) (node (lf 56630687948871) (lf 1022424880169648188) (lf 56630687948871) (lf 56630687948871)) (lf 66527500754985) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 3020251147) (lf 123159664394326) (lf 3020251147) (lf 3020251147)) (node (lf 8486430125394151096454) (lf 15235268670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500738601)) (node (node (lf 11476770955) (lf 95666437472263) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1008901980485746734) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 90169483231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 14161240211) (lf 1116988374025961518) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 8486511192379956658252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 118757322850326) (lf 119311441748119) (lf 119311441748119)) (lf 2023639)) (node (node (lf 123156108083344) (lf 139649520484396) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 1022431474152505358) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843297) (lf 8560145030894435418160) (lf 1843297) (lf 1843297)) (lf 3293461))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 138553766936676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 14496325720) (lf 14027399367) (lf 14027399367)) (lf 893003)) (node (node (lf 774698310208405636) (lf 688133) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703057) (lf 8412553066105004310580) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 6789077440436839301140) (lf 113813078204559) (lf 113813078204559)) (lf 974899)) (node (node (lf 118207768879251) (lf 102263507779642) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287270054) (lf 9150548944137946316878) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769431) (lf 114359544709146) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521802424)) (node (node (lf 88253503491431971867082756) (lf 113261777895476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 1022435872735952918) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 120958627840056) (lf 123709890961569) (lf 123709890961569)) (lf 3457325))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 9297942734051098345516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 7674584201973245181964) (lf 1679563) (lf 1679563)) (lf 1663147)) (node (node (lf 3288473615) (lf 16643981319) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 8412643141396086767674) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 107762072190996) (lf 123709085556937) (lf 123709085556937)) (lf 8389599349)) (node (node (lf 12416393367) (lf 8926396500) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424494424216) (lf 8486511197877514797142) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454570648) (lf 7969849211738563002400) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 139104597409980)) (node (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969377509408) (lf 1022435873407041568) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134705812644037) (lf 8117540274411494113342) (lf 134705812644037) (lf 134705812644037)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3187075) (lf 1646725) (lf 1646725)) (node (lf 91276186993368266130636814) (lf 1035922479812231212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114897932) (lf 6936651389728249266190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980484301)) (node (node (lf 14027071633) (lf 963864887183458348) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 9372062984415078187066) (lf 103916265447603) (lf 103916265447603)) (node (lf 46734814781461) (lf 6936696430122569564182) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 4228128791) (lf 1144040757645852679) (lf 4228128791) (lf 4228128791)) (node (lf 4094124077) (lf 1144037459111051360) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 103365099356196) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 7046832169) (lf 117661569302606) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115941660810297348) (lf 1022418282294476848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 127557845188696) (lf 135805189808295) (lf 135805189808295)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 136353804124246) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 1022435875957178438) (lf 1646665) (lf 1646665)) (lf 136904835916005)) (node (node (lf 13624270987) (lf 11678048302) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 8412679163596036030510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 96766553096206) (lf 1695823) (lf 1695823)) (lf 16040714415)) (node (node (lf 10182836929063844724740) (lf 927840488210939956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308695) (lf 8486529206778466173004) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 6789122479731647971354) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164280)) (node (node (lf 123156108083344) (lf 113261375242286) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341807) (lf 1022405086275698708) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 108863462883376) (lf 53332287299617) (lf 53332287299617)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 138553901154406) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 15571116136) (lf 14564270277) (lf 14564270277)) (lf 811051)) (node (node (lf 918828891648401540) (lf 14362402902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 8265105214304626065460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781587041621250719886) (lf 87970862596116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023669)) (node (node (lf 1677910037) (lf 1008918475643289676) (lf 1677910037) (lf 1677910037)) (node (lf 1107989973884518550) (lf 1008919573745631310) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865689) (lf 6493992592248802672672) (lf 66526426865689) (lf 66526426865689)) (lf 1024123)) (node (node (lf 88255274414894044227608580) (lf 125356405981236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228358193) (lf 1022407285701640218) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 8117423179721670639676) (lf 827491) (lf 827491)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 101164465455116) (lf 1663115) (lf 1663115)) (lf 8389533805)) (node (node (lf 5435957261) (lf 16912449543) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 8265105217603160948794) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 120956211920916) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389566565)) (node (node (lf 14563877013) (lf 1135024762163740677) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 8486529212276024311894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 108862389141536) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 15503515811) (lf 139650460008506) (lf 15503515811) (lf 15503515811)) (node (lf 5033730115) (lf 1022418281489170468) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 114362363281476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277117))) (node (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 8264952088618760306734) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 6493947546356924235790) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 1543675923) (lf 94566926385196) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 9150512914241415659596) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 87970996813846) (lf 51132995510293) (lf 51132995510293)) (lf 8523800679)) (node (node (lf 4228079631) (lf 98967589650476) (lf 4228079631) (lf 4228079631)) (node (lf 68723570860077) (lf 1135043453861691504) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 127554355527716) (lf 138553499295948) (lf 138553499295948)) (lf 3260681)) (node (node (lf 12416524455) (lf 13825343566) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 11811971120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870067985174806694) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 126458870415456) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 990906273875329104) (lf 7047028807) (lf 7047028807)) (lf 1117020816129425576)) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1008901981559586862) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758518798) (lf 104463134605326) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13577312605488510992432)) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 9371981929517390020684) (lf 16577405079) (lf 16577405079)) (node (lf 16577650839) (lf 87971265249306) (lf 16577650839) (lf 16577650839)) (lf 136905775456441)) (node (node (lf 3422855203) (lf 125356003328046) (lf 3422855203) (lf 3422855203)) (node (lf 8523341871) (lf 1022435872601735188) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401054597152) (lf 127555160834096) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309861))) (node (node (node (lf 565253) (lf 3260777) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 17046683760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 7231790286609372577804) (lf 15638143177) (lf 15638143177)) (lf 1941731)) (node (node (lf 783705509597364358) (lf 15301640199) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318457376912) (lf 9371954894725486215220) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192783) (lf 91269397528596) (lf 62128917192783) (lf 62128917192783)) (lf 2023651)) (node (node (lf 2214797333) (lf 1117004866700378188) (lf 2214797333) (lf 2214797333)) (node (lf 8120639529) (lf 1026933972255146062) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297449857048) (lf 7674638256163890004000) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 14020088513050675347548)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228259873) (lf 1022431474957811738) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 114361826410556) (lf 1859779) (lf 1859779)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 963864885774172204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 114358605185036) (lf 51132727140421) (lf 51132727140421)) (lf 7315693645)) (node (node (lf 9731956877) (lf 17046683655) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 8486511182484352008250) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 6789095455934860443670) (lf 5839167571) (lf 5839167571)) (lf 7852564533)) (node (node (lf 1269787) (lf 1135030260326170720) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1135024762163953750) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728667) (lf 118757993938976) (lf 1728667) (lf 1728667)) (lf 1720444884832075838)) (node (node (lf 2751782949) (lf 123158993305676) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 15235055652) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 114362497499206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440961))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 7600977388355065577518) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 7674539167076483022862) (lf 130306960662733) (lf 130306960662733)) (lf 7584210991)) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1008918473160163404) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 96767089967126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16712130791)) (node (node (lf 1288063580436086798) (lf 11543412780) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 68723570810925) (lf 1022418279878557708) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101255887) (lf 103365233573926) (lf 15101255887) (lf 15101255887)) (lf 3195149)) (node (node (lf 15637749925) (lf 14362001492) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1044959920468590648) (lf 1630279) (lf 1630279)) (lf 57731273498665) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 139653010145376) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 15235416144) (lf 5973352521) (lf 5973352521)) (lf 1117020815994978472)) (node (node (lf 9887797121270329483268) (lf 13825064965) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 1026916380069101614) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 118756785979406) (lf 114912858267791) (lf 114912858267791)) (lf 958547)) (node (node (lf 98966248267908) (lf 918836587491065914) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819161239) (lf 1008919572671791182) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 103364428267546) (lf 53332287348821) (lf 53332287348821)) (lf 136905641107641)) (node (node (lf 8338730055520019054755) (lf 138550143057966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 1022407285433204758) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 104465953177656) (lf 15101272273) (lf 15101272273)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3457387) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 7600842279266732589100) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214667) (lf 6493974566855176880140) (lf 5302214667) (lf 5302214667)) (lf 1958091)) (node (node (lf 927837190347636870) (lf 1089648) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959840803) (lf 8265060181606887161914) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 7969840197942238478356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859763)) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 16711622825) (lf 123152819290196) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 7010609512704666730528) (lf 136904298930377) (lf 136904298930377)) (lf 114852565098911132447113276)) (node (node (lf 8412526040113556504708) (lf 12482936890) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3825606689) (lf 1022407286104293408) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 107764890763326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1008900882047959084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 5682272792713718054926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315497005)) (node (node (lf 10805715085) (lf 837764097616855084) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 1026922977138868282) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 7969687076654419230742) (lf 1728659) (lf 1728659)) (lf 16712114357)) (node (node (lf 2214813719) (lf 1135032459349426276) (lf 2214813719) (lf 2214813719)) (node (lf 846779546229620890) (lf 1026943867859796064) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767885) (lf 6936768495413189017636) (lf 53332555767885) (lf 53332555767885)) (lf 3162371)) (node (node (lf 3288670245) (lf 136353133035596) (lf 3288670245) (lf 3288670245)) (node (lf 55531042054213) (lf 1022421580158320678) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 118761215164496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 8265069182209072152622) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 7010483402019495477262) (lf 121509793800333) (lf 121509793800333)) (lf 8523735119)) (node (node (lf 10403111059) (lf 1008901982968873006) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1144026463994544204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 7969849206241004863510) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114783959)) (node (node (lf 270353) (lf 126455380754476) (lf 270353) (lf 270353)) (node (lf 139100906021037) (lf 15234859020) (lf 139100906021037) (lf 139100906021037)) (node (lf 2089175) (lf 101166881374256) (lf 2089175) (lf 2089175)) (lf 3178773)) (node (node (lf 1400875) (lf 917588) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 1022431477239513148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642341) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p30505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0a39dc72f0e75384e1058e129d1308f432447c58e723a243e247f990961fe27afc397072623da7aec3991d993d6e0c08d429eb321dc7abc7db07813b363978ecd0e713cbe2768f2e9eab070c1454f53834a3d4a73ec2bd05c120ae2d38e7c8f7f0b84415884b0f7d3d4e36b85af0cb20a5c10083710b8208d43d2c82910c61e927a5c6df1e953d463d787ca9e9f0e1c12f4f4d816624fa7a5c03b007a0b0c7a547ab90f61eaa7a5c33d06053d262de8c2e9e8f075c5f14f299e52015a7a2c0571e52027a7a1c06100ca0aba7a0c64104b53cfe71c87d290671be429c87228fef20cc43187f69e7b0b2c1934f3b909620aa79cc6790bb91db642d876d00ad3c3e78780569e2f015c78b81a69e6f20a443188709e6b051c03a4f3384ea074a3c5c8670f153cc62a080749e430544790485390de214c3564f2f9e560444796c8110f0321a43c04f2b883614da794c7770ed53c9e025804d065d215643188550d591eee43787ba9027216c409480d8de613fc40685dc9e4b1ff43bbc8690eed3c8e0a98f2181ca01d278fc38d064d3c7621987229e37039c03a4aa786e60da45534f1980ae06a478bc7930ed53c5629b876f80ae1dbc40a4f1380ae12fc787cf0f0ed93c464098f0f90b61ffa786c0dd00e93c2e6fc83c09e13055403a4f07826605042804f05865e0c9c07f814702553c0e774855b0c92137c26e8217042600b2780c0e7031a01c42694ec78d1a3b1a77fc6fd0d0a1d72752c1810b29202e431880a907718cc34a8ea510753bf641187fa8f9b1f743e64835909620d243cc68301660a5c13547c590f21f143a9c7310ea61a9c1a54efb9c7221aa77cc697052a0a2a77bc0e909aa3bd603982b89de73acc3244ef18ca63a7a777c86f10391fce43d87f29d2b16c474a4edd87323b72776c6ef0cf21d42775c0db01713ba632186bd0ab53b9e1fe85dc9dcb07e41a34ee38a2a0cba75fc3751be70a5c1e24def886201d2169c22106be37cc16882d31d7d20f63b780568443191c10f82211bdd1fd641e886f0fe93b862f2861a9dbf19cc3a8483f907e18ca76ec72f0de21d5276dc4dd00591d863b0886c9db312d434d47578e621d5a76bc22102b60d7a76ac06d00e2061a769c40303153b4633f875690431cbc32e8375052e1cf41e2876390da21bc3ea45478ec620822a1c54300e2151a15ace890f550ac615a806b05613b3e32d87310e6e3b363d98ecb8e621bbc33c87528bc316c42f04ec98b6a1a1c20187030bdd2aae3688aaa9d8f0e9c3ae4ec587521d72761c5b50b72074a3b3c767107618ca760c63310d621ec41d4ebf889e11340164ebd889211140164ebb86fe19a412c4eb985461a5a75bc5f30bbd3ad674c887e9d6716dc2dc802c9d631bc43a84eaf90e61fbe42587ee9d5b15b4333874a9d571a5c754c86d10de2112753cdf710853a9643d88429cd319ac7344ea38ce63a8639887529d3f0a8c34d4e9d8b661b8433085d09d3716cc3328e688f673a2443c47658eca1eca748c7311d213a6643188329d2f080414c82689c07380c3194e9587fa1782406c83510962032749c0e1056d3a461008397052e1d6474182689d1f135c27f47518e621d42746c87910f61fb2745c20b053e09a2744c87b10d53a1e39887591d0609b23d7c84b0f5d3a16398820b073a09bc3ac8e838f5e212c440476f90821dba740c2cf0d86040c1944e7f87a2101a2f1c04d0bc609e40e94307807a07ac0cc81bc85fb0bf435a83069cfb03940c740a78072092c05340fb81fa03ec3614e7b858a0d6a73cc707025539de16183289ceb00ec36f811e83171c140c54e738a0a142c3614e71833206ea737c04f07ae110c2024e6d83da07ac12c4e6b884a109c2414e69842a1922733c68708861922000c00d000213bc1f14e65809a07bc03a411781f2045a731c00b000207840d34e6181f2053408b4e5f842219ac22386489cbb05440c24e5b809e10ac03a4d5b9ab61a4c6aa4e5984960ae272bc2511c99395607c82f5022d394e72680a90cd60962728c35102b9393e06f81849c9b00e4053479390d21e4a725c1510319392600680030002015c1ff87690fd3219c3f44e47898e01d2722c6610dc21d1a721c43500e9390643587670f8a21441a5862f0d5938fe31186290d5a0d2c42a88630f9138f607b811c9c7701a42a24e3990f61f12268ce1f0b21132e265806d09a138de25985949c6b1cc41ce868104161d5c70c834e9c1b16bc36b86591c1938ce16283049c63147c2c84e2f8b66173a716c7070d8538ae223855a9c53199c223874d1c4f1acc2ad4e25910a0f143edc7650fb5388e21787229c430b2c3614e1f9bee206a70ec6d30cba0ddc39c4e1b85960d6a70ac7311c351f1e3988e150ece21ac70487c70ec221f470dc7550eae1a7431087389c130d343508e089c3321f470bc86f0f8d385639887c510f20d3435387549c270af41a54e118596383e10d835a9c1b06942e14e0b89661642704c34f0c521ce2703c4310c3938162f8870e9c0721bc41e4e018a4e1bb46ffc6cd066a1c426fec3d1084a1b741f84dfb852e1a041cb83c10ea637e63e98df790f621e26fac763110537ce2ad86c106bd37c62af84f29bdf156c26e84df0059062e2da868903a217ba0c4c18900d2062a6f6c3d7081937ae21e83fd0925185e034806f0571185630a80730c2d) (ReplayFast.packedGroup 6 0x4056323825ca02701ac0378186a0231abc35a875d0c820d6a779c15b02b20d64779500f80da0fba806c1530a9a402e036818ca01301a426a5007858a0c02129c2530c913ed626b8fb49fe319fc76884b31fe21cb2802c7810ed5400e0db90018cca175a7ffc66307e13ff61b38205069d3fee34786489ff3135c2794ff78de2147c7fac7551c3e164a7f9c21506b53fc60b485949fdf0b143614fed8da2147c7f5c73b1fd321b42c94fe787321d527f2c6550d9e1cda7f1c08d017d3f8610a8e7a9fbf021c7264fdd8da21bc428f8fdb903a164a7ecc3d507d93f5e32e83750e713f563d98750903b207440d87611bee1cdc7e9c6210ea13f460c48d4a9f9f17c41fb85e89f9b1ecc39c4fcb833a06e2404c80910e93f2606e828e9f8f0f442024fc58e723bec1a64fc38ada3e2a7e0c6850dfa10a421b85e89f7f1a1437e8fbd8bde17a40f8861e9f77057c6804fb98da23e0a7dbc3e30fa2015a7dac52309fd3ece33086e10e893ec6214842b0e453ebe0c08d549f5b218c3868823904621726ecc4371bb1173e30885ce9f570cc417f4f8d8cc23e327d4c08b016d3e9e36d8f21086e1c9a7d2c76110bd3e8e0aa85489f4305542a64f9f83fa18627cec6c90bea1c3a7cdc1fd0c393e6604580be9f2f17d4748c6571d213e560db82fe9be30f8428f84d70daa37c27c9c6df06013e46092878b0ed13e3e0c085929f1b1b847174f8b8cce1d127c4c08b1dd53e1e04580b89f0b13cc404882c9f07158c7bfc65b0e6d3dc6333856b0e891fee25987fa9ed7037405e4f458cce1d1a79cc0e7030d38c62b08e309e67320c0b38c6a9e431b6c3924f0583f61862773c6cb0a561c3274bc1fb0dba1862748c3e10b7d3a1e293870c9d0b036c05e4e5987a2102272ac0130ed1394e291870c9c7f1b5c7b54e1380623d12704c0491f0537ee2d98f70901b16c44064deb9e4e3c1243dc6811d0d21be01c8e528c4b189471f48698e5e3822433c7311bf5173e2d985ce90c71bcc77348618d023a4242dc6811d091fee33d8dea89b716c43fd4127824e136a42cc7331c25215e2d88f3890a30134799484b83f23c82424c6771d2d21060a68e54906f0214728483181c239621a7c733069d16fe2d785be821f00cc08745dd8b6217720d6c035035906a601a81a8835700d40d541a7806a069a1f2c03707c90f8e01b83e287cf00dc1f3409d8062027204cc0310131026e018809a813f00c404f412580860492089c0330225071e02281c6839301140e441c5808a071208ac03302290fa601b83e8835f00d40d741cb808a072a088c03302211006023840087ff011c1ff47558e621d522efc5b10bbd1e8e43787a2900b21bc402482790de209a3b9c87b0ee5208e43d88308f1b21ec3c647e590821f923cac8410f291dee420877a9003210441b47e3908220023eec85b0fc51e7642d879c8f07216c3c147c18fba1f023d4c7dd0f51202641188088fe3208c3f8478f90461e3a41fc84b107d20e642588489053218c43047bd90c61ef2403c863100d1f9e43188288fa31f443f348178fa2205a401c7d11005206640c88388f6f20643db479f90321e7a3cbc8190f2d110643484408fc321a43f0401390ce004a3ccc8670f311ab642c86ac8fd7215c356477390a21ab2220c7eb0881015e3b980568ee31dc402b476b8ed6015a3b4c76900ad3ade33885b11d6d3b463988ed086971ccc1a5434d8e660d3239bc72f0e6d1cfe397873e8e7b1cbc39e45c18b5e17022e1c5af0b853dee0248f7a87b316dc1ec4eeb80923baa73cc04b1cf1178e0f685e2814f03840534e7f809e39fa75dc2151d753ac633f8eb09ce307ac7384e618076398208bc03b022d074e02681d28813013c204440d809e1032203c04f080d101602784048817013c2054ded809e37b20ddc03d037538a62b58e28815b00e405640a9807202a20cfc5b9033d047601d811c823300ec08c40bb809202ea05fc049017d17be2da85ee9c7b00ec71e412b809604aa05ec049017902de02480b68173012405c40ab807202aa057c039015d046e01d811a823f00ec08f45d18b6617422eac5b30ba917b62da85ec8bd716d42f545e98b6a17a20dcc03d0371070601e81c0837b00f40de41bf807a06fa1f7c03f07dd0fb601f83ec87e700fc1f943f1807e0fc21fac03f07e938763978e1c8ba716cc2e945d78b66175a761c0491efd37f60268ec28feb00fc6fe46338fea18ca115c22f045631223afc1811a71004e3af80129f0702dc046808f811e1922536cd971b261c2c6bf4a4794da0a7c1518a4694db2a8414b8a6c812b1b0c08480949f03350c6db858f1b71025632280949e5f04ec01b8f2e812b190c04a8eb29beb350c6cd83bf1b091fee33c85de8eb31cc433f84950eb237d43fd4f7f81ba126c7bd4f7d8d621adc3914f7b811e02e27bcc049009a0a327bbc659034a08d27b8c5b90c8a06f412d472d887a12cc24a434186823dc22e7c6dd1c46173a395c72b0d5e1cb27b9c153031d136e26d8f7287b310a421783d89e6314fc7984f758292051c3934f738a7a146a7b8c33f00e93dbe0c08a1c9edb37dc4124eef873a3db2436ceef10d93db634087c58e5e1f127b5c5af104a1ee42e082e10be20cc43924f698d9e195439cc72f0e711e9e42587a69ecf359c66082dd1b353d960c08bca9ec716840c64f619bf2)) (q (ReplayFast.packedGroup 6 0xd24111916513421bd43628383067a412c7d3899b054645ba83bc18120ed45be161858705622fc4739854502a61d7a79fcf3f078145b638090dea2d70a8c1e05165a2ca459e4cb86d5132145968b2915da2ba26228b2d15f133e19848b3916512da0e0472251698ce6194425d8694a2cf457c4cf869d0d8a1d1c1be898b07263a84339899aa2cb21f470b915f133e1a84362874706c60df44c5839322c708141a55161933e457e3688990a2bb1b644c8515b8d9626428acc7050d85455e2958990a2ab19cc37485ff22623a828a9c88110fe3cec41485c10e1e3eae0d08faaa2a31aec17f513fa27e22028a7c2c51c660bfc0a68118904f209c422514da15221fa8a5c5ff228f17048a3870ea29317fc2df5147904e217a8a2c1531e71450e6fb8ea0a28317cc2df513f90721a5a899c64f226544f60908e76a2771bec19e8e76a27337dc3a851378da60db439c51359d4e1d42899d12f132140863329020a2633a9c34a512f8ac244b63688736a25744a40a4812b0a0e0c6c38a51298202040c38ac71b0e2a1b0a893c2dd034d449608181010d85448e04180d71c9a02a486080b72243110c34790faa23f1a24145511d81b2061286cc14921b1446e0778112a04b18d431f8486891b1864812861e8903123431c848488e312042388648a23310441e6811121f20f8a88bc14b0231071e2ed81c6a22b19942e851138ed61e040885111886a1352887c7770fc202741f482230b760702886c2f50235439e33190e6a2171b942eb47b78ee21edc15451099d8a0ada300c045006a064c2fd81c70f321e443b486010351441e1f191058fa21df22a5c0690a95440e07184d2a20301cc0378544a0d701bc83550ff856e07e40fd872aa1fb18d431f8488a1f719ac81b50f98fa21e2287bc1530a9543d62c381889e331f4c1e145fb806a17ec2f98f18a1e701cc03584d2a1e303dc08c4eab8c9e3aaa877c4170ed9395607484d300e60ada136c64f0da60dcc39c420d88421a4c134826d041208340648e54a1630b0c85850ed8e0a1a240e885eaa1d719a4371874ca1d311ac23d8648865b078401a8043026620f2192c32d0d760c92873c1fd086e1c8430f47eb906a1faa872c1050d85438e34387050bd543860778110a1bf0b0c361419d833a06f286ec5c90379436e087800901314366287812aa1af03e408c50d5862e0c2c36150d3863a1b0a868d06f0221433e2e583f0a19b03c408850cb893a145420250c9810a02a2863c7990f211e1e3cb8786a18b0f4472c860f07e1430e1e883eca183020c06b80b88ea737dc71c8752a17f1afc35b832aa17b1ccc35190bb907e1f2c44087528d471a8c35490b99d4242de70c834aa16b07cc0de4eab9d561cda859c1f5037542c637d8326a15f1b442b0873aa15b03947254def807e37ba855c5cb07e942a6414870ea14f292c1ba8adaa0fb41f41e050a59e6e16fa851c6a7069542860198037006a32ca84fc41f183542762758110a13709ec05b50998cba1b4439c48578dde3b2c75a8856a12f082c1355095810602da72cc4251cb1424e414887ea123064c0d3508f848e06ea846c36506e225c2843c03f0072121a83cce1f0b2940b61b9873a9fbb1bec16286df06be19143614a6b94d615a450c90791fba15740c08a37141a27fc1cc8ff69fbb29ac2b4857d143215a42b584cb03123f72716c2cb1c593f760c08fdca017053c08f4fdd93de418c4ee4abb82a6402c2a24a838d6a0d7a535d07914d6159c2b88a37146a15741cc8a0d0de2277481689fe94d7421c51a8a190312153c2a9855d03022f2c7ee836315060b2c834908d10fa1d8439e873b0cba1b1436986c70d861bec55d837b14d54236821908ca0d30b2c834508d9dba2a42541c363179615f416587070d861b1439d886b1bee41a48218a8321170e647684fdd8aa606042ae908b0afa3f72845c1810312350c68b82cb06be0d7476b8215043602fc1588c831a7205ac677830f21130ee469e5087a0f228da7eeca0d1fba27fa842c0df015d420e06c80bca103035c0574c7f82d631fa83fc6e306fa0b143a3863b06bd41f63d187d4a0f70e540598c7e90f30e5443c50798aa6414283bc5470b2541d60f1883ca0a30b2c1d2905120a541ce16583a506b941c628f8592a06b195c81a506f8ef61e12836c2bd06ca0d32835c069056d41a61d1821b06c1419641e9064a0cf1ba43aa5065902a14ca831c4b31aa9418636d8722a0bf19a41bf8746a07b1bec81e505d8cb61cf282dc0ff025541661ca9057840240627c9c33d1f252b2644188750eae1d54310869d0e6d2b0656484b31581415634590538e020e943ae50518c820d82434c36910d1413e371904d8cd21d1a81ec6df2079412e37d903ca0931ba48145047858a042c19883008e071a1c38184030bd1410e1d09042a08b0db442c50438d021d5a7c9c2c31f253b16380868d1d89410636d8726a07f0b340e9503d867a1c9a81dc21104b940e637286c2a06f0844324503587c2170a819c1b7060940c60c08a18a05f0d4c361502d8da240ae32d90289f2b1b947ca50298e6e1ecc3aa4805900a21f2813c7030d85409637b85ee95531b4c3688aa8a047148c28044f38a4613ca810c1b70ba1407e162835ca03b17c42f5501b88fa192280cc0b30d0609aa67fc15f02c633fa80bc77310d51cb605986830e59) (ReplayFast.packedGroup 6 0x1d3228cc6730dd23a82289c6e520410bee02182fb18d5143e3b78530863b199471742fb808a32240238c9b063a0c4c64885130dbe1b942878c9f0a3210ac2128ca305f6326228cc6e50dbe011464480471936245c64c895d19460bee385891b1296321c27682fb18b9143e0a4850f08521522289c04519120c4c648831d008e326c71e8c5d0a32327c0a4850f085215243fa86dd0e36326418385131945146671e8c5d008a32241898c91063a011c64d891309da3264212851892270114644891305ba321c18385c90dba328c385894a8a3338f462e831d008e326c3fa83d1122e171c28c8ca292bb07c4770491b8e1616f44ae491787a20fc22e6c7e51029146618e804519120c4c648870b1296246c27682dd1932321c2e683f08a27321c16e85bd122d0c7628c8c83028a0114644804719362e2c18f8323063a0c4c7408513025514660228c89063e0c4c64b83b51921144e28985190d85179e2f285e70e450d6e73c90d285a306640dc421f85a2087c1ad519d8bae07dc7174a77897612dc53b519b8cd6097a8a4c6c92291466607080e9090d465e06c8fa8a32b03947b9482d87c220b289cd13910b93f5633f8fd4a3271b6c82f51918732419a8c6c6550bea454a8c5c3bb0e21461e37d8328a30b3f343a84863a15e26423f9c5b110c50b964cd82e513420e943f9888d111e08828c0c14502550886360854f0aae08841b04faf8ec209b26a9cfd71d521e8a4ccc7371f4a1c32300c1e30c011fee0c08d528fe71fcc17289a10ff61a144cc86f3105f15fc4c947fb85ca20ba3f9d181230a461c7d787f30c9e19444cf8fc113191fce8c09185230e3ebc4ca82e5134216044c784b70cea264c3f986950d3617c43fd918d10ea151c4c88e312315463e7598e208ff7132c4ca81890302356a3f9c6f52096211442187610fe646344c687fb1f0626644cf85b50db638828c6c991225e462e4cf8fc18db63dc27d7c99505ca26842c0898f096e264c825899d0a4e3eb44cc85b51f5e132c2238e6912da3f048c4c1810b2d43de8b086949f83194c25b8675103e20e474f4faf932a0b944d08581131e12dc4ca8993133a149c6ef8fc121ee3eba8c3c2e5134246048c28581132a263c25b86851326263c4cc83fd132a06240c08d4f1aaa109c2054fad8cea16c42fc8faca30b0b948c1c575134146061729180a2ef21cc41c8694a26706c48a744558df63882172c455132a0b944cf864f0ce6412c899875110fa1d8439b91770e7145fe2ff870ca2ef21f41b99177131144ce22a89950de215c44c944558ce6115437786f11332264c8bf899f226621ac6fb915787321d5a22ac6730ea221f43b09133133e455c4ce86db1106151c44088390f4e11548c1898d0976194434d82a312da19a43a6855d1d49460e339875111021e9c41c887d0ec244cc4cf9157133a1b6c7a2845586c60dfc1be896d13120a8c32987a30d3617c425884b70976263c4c686670886115411c80970ad612228abc6730ea221f43b09133133e22143ed887f1052220441c904b22ae0d8c1bf837d12da26241518653066a0f2434d858f0e21455e72289970bfe1ba417289952096455a8bfc4d90b6a38b48bf91818afe26828bfc2e5132a1b6c4ce89910a561b8c4c4904b0dd20cd47f3c71110ba37dc7f34e678b6a399a8bec1d3064d457e198915ea28f196419a81a5228d45ee2f986710f4545de3b0917720963f5c4b6917b13261bc41628ed7111e22342ae82d302b23acc8bd899310fe20a44408835132215842b28995131a111c734866f22fa453c0db81b1132e00b426e8573131e1b0c37d8705133a26642d885f510c545f682586df0dca26744cb85230e1a17fc4cd517b932215848bcc571132945de825837b1fae25b28b8c2e5133d455e8ab870c9c471de404c47bb8e1a208c2ee42e58f760b942b4874b0cd2266c4b682b105463612172c56905ca1eec37189890e9619a41b8896c8f770b9436d899d06c61b844cb86e3131226443dd898b06fe25b432c8e2313351eee8b8904b0f76266a8bacea10c5a0d2a3ddc2bd0e660cd42d785ff0c9a1c3c432885f1e761eec42985bf09ce0b8a271c7bd1052215417184e30e2145ce38791619052211a75cc2a3046939f619a8e7c8f47194c75c4455834206942e8899685cb266c17285690e910b967e1898d0ca20b941b191650cd219843a1896d132e388c4c58733040a26744cb85ff0b5e25b432882b1054636548b08697108a1e8c7018455046d388e4ce85ff20960df47118989108e06943f385c0a2e31bb437489930af226828b7d0931d41458633989a10cea4582711c2a30d2e19bc339882fa0a62682172c56905c920b62df845f0fe220b23e0c3f50862388a172cfc30e8a1d2432586690cc20d8c4b6899b05ca0ac41518991131a265c1f086fb067a3e9c1fa8d8c85cb26444c6899707c2266c4b6904b131206942e1882f0f821bec172853f07ea0ac41518d8ca2cf07dc0e042e58e460b946b4c43107e90b963918727066207f417281c11ad613ac6b4504ba096459a8afc6fb1e41412e8af899f0cc2412c4ca86c522cb15a43a251618af6263a8aec673072642f28adc3fd1d6222043fc8492a09745842c3904b0cd225b44cd82b1054606243af504b8d8a456c4ce8747209625b41c0915ca097412c4c5837d22b920361fe880ca097))) (q (q (ReplayFast.packedGroup 6 0x4612939c9f90aca275a938c66b1c9a12026afc1a51abd438609790e0a4df145409551b5907a205429a50e5a36a1832083c10721c949b622d926b80f2030c04d52698cc61742933c1930389499638c871f01f5061e2d18186a4c7109c24f8404a4c312ac8604f2d82223cb4299525f8b3a062292ec42902a614242d085449e5301ec0678f292491098624f80b884af095c31d826085a300a41685159891e02e2167c02703a60b3c8ac525b8b9a14c292cc155246d495e21883f0a4ab06e418e81bca4a711fc054525182aa1c8421b8548a49f037c0545039858640e2926c3d1084a0fb2925c42f0a89492606784590135491e03d809aa48b07f403a5243a24a04aa920c31b06421b0a91fc48f097948f62148404a477020c06b80a8a47303dc095430986220c24361523783fa0d1a91ac45d07c6003404d523381f247f2877c04721dd48c600b801f00e948be00a801d00e90be617c811885ef03ec08c42e985ee0ba4361522d801e002422e9107013548ae22e809aa45301a4036854ca44f4494907522587a60fba911c7ff0ffa1e0c3bb810f0012026a73ac11b05f339d407d42eb82360bac17c86c2a44304dc8664e6185e23982043c0870112192290fc50d2431433e21981490a1a1512168c431219d07ae0f582d0a22700cc889521d806604ec20f9112a437093415852198292416a90bc0d71c99129601c80df00e9126e24d84a50c9121661b2838f10b148563638738a4270e4c1028752a1d70e04875427384e609fc324511989de4462908c0f105ba043a11cc06f00e2179430e4233846618a411c45c98b3a061a183c5c9060d483e0a4850d025548360c980450ed61dc43c9879f034e0a5c0e2520b808a105c2ed87710f3e0722904c06d00d60fc4903c02b03794816078813b09d6480e0888f2d0a6148062888103025547fe2548f7aa3fb053c08c51fb8956101271dc06d1c7506ae0eb8193035547e62558f86a3ef10942558fc69c8703a472151f584ee074c01180baa3e700dc20d883ca3e30be486951ef84b2097c07080a8a3db13f45d44e6d9cda214419451eb867a434a8f4c3651375479e0458eb2a3cb0604603cc071429478e5dc858f176d477632291dc90af270c50b8a1f140e27a41c983fd10ad47860628b86a3bf37dc3aa51dd84be42d412e51db867a308a7a3c2db0272043a589c5f316252f365e68f4717a9476609f8137172d425606b9094a3af00f401c825ea3ab032c8e9c07b013142d62d985b9216947460a7854ca39f046418050f1828643c28e6c0df031d004633486b100221d1a8e5c5b30b6e47025e6c1e303ba2f3278bc1931e2d47260a690d6a38f16cc2db83f2a38b032c0698b78a1b71db43b587790f02436a8e1c7810229470623f83f2a37f036c13d82b685eb0bd461151bd9836163c6124be3810602ea5eccbd917da07645f14bd983ce07745ec51a38852468a8dcc0f11e5d46a60358069068d46860388073068d45563269154923716cc2da891a8023004435891658cd2459248dd1a1083a246a850c0f9023939e621691ba984716cc2dc8e788f7338e43dc4bc3804202a25d1c5bd178517ee02380431745004600887090b6a16cc30a8c2f0bf6246e2d985b5116f28ac2fa8a228bf716cc2da841d8bf217fc51043e587ca163c2c68c2287cb30642c58c14867f302c2768c28816b128c8604011a35202d41c086b70b6616e4358866904460cfc036806b00c2030448d91b7037a1c8c80591b9237642845e5818317ae30bc60585b30b6a10742de81e31446288445b80570bf61f4460f801107c946ee2d985b707e146e6030806b01c603a46fd433f8cd20e0405a833f235146de2d985b51f3e3c1464443e589760f9219fc33f1ec946d640c8770a34716d42db850908110cfe8d1833ea367224c44b8074a36322344478074a35f30a460f858f179546b623991ab885a0fba8d4c5b30b6a18548d08c2ea34f07c419351a58cd21d12643c03b190d468e0308063031d46862d985b5233f289451985f31459434e0a6811ea04316cc2da89ff13fa17cc4fd4fb1938e17cc4e2440d90fa385c1a640b5943602d42064f7992ba1ca264dcbf7077e2fb264cc5b30b6e302621783f0980f285c2f98a18816b326c05a8393180d0cfe35b86b118123dcc39340b587021adc32285b30b6a16e43588669016a3de47d88c99037a096c782872511660cfa7bcc74f06fe0eac125863d0c8a3de405a86690702062419f8c88993319143348c99055607d412d4fb18e9e0dfc1d540b58d6219a43a2874f06fe0e0435b805f00ce01c47d38ee11e3a0c3c7d887230a76047c2c2863d0c861af435f84af0aa60eac08480b51d653ec61c080730d6e3e9c18785b30b7206f478e8ee100da1ac433487450e9e0dfc31e86430d7a1914390851b1f6212bc1d5827b016a15ac054825a9f631d3c2c24f1d8d6e1ac421a8f1c9dc31adc3588fb0867f16cc2dc830d067e06f477082ad11620d02770c63d0c8a096c146803901ae0d0273cc1f50379326635886b70e4e32647904c9b86fe270a64cc06b03f63dcc644cbcb17f60efc5f84c099236392a206ca1b143e1adc2d98a150b6a285c2db86b11f8215fc2c089d70f82281c20689e913f20f841fe8c08990f03e40428eb292bb16cc2da894b80e201bc30c491b80d6039406f8dfa922703a4269476f8dc2) (ReplayFast.packedGroup 6 0xcc01b84f8a6f317e4375870ea6ef198c2e95375866a4dce1ca92d4a6e317e493a516b86ea45aa969c21525a54dbe33a8696a6db03ec08e52fb859a4bea9b5c21d043200b29b4c4b525314d9e083815ca6cb0e3c105834ea6c713643614e538d96394a9b0c38d260d17b60e185eca6bf1c142f6535d9f5a28c298ec6cb263913ce26b84f2a6b719d49a553598d1e112c324535787c2452273ec3651cf94d560e88326a6a71c140e8832aa6a30f6c08584f89ca71bb4729534f80de187a8a5c7a7046d1efe32981a50bfe452c2e086a70f7d4d3632685ff0d294d2e25a8694a69319d42ff864d07c212d480ed149104f209c34a4f3f86ce3cfc8b142698f5e20e41348697038640722e8c2c30dca06dc2e8534783860cc419352f5858e4bd2271c6cb09c54bd610992f4a68b18e4323825ea6870a8c1e25341807a00e412b445388a61a6a99fc36713094cf6012802902b94cde801851320720f5499b50238dda408a99dc4c707e14ce68018513266f10c41f650338dca40ca99ac3e1264d4cce42388290e254cc61bd8e1081c301bc03482ae81570384055532fa5ee4322996c215058a0dec1af4fe186f63f8276cc6751db14cae2fc8696a65341ac987514b8c9a452a8f7d1ef010a097a993c64d0bfe45244138696a64b038405753238cee1a5a990c6f70bd538461d18e10a63f015c40184bca63b1bb498dc5230e21439621090e49abf0dc46af531983de074a98bc0e324f14c562588480a627070c14582890d1e3e1a988c617261f03940c2511f83a2447a986c0e90571469e36083530ab53b6e1b086c3020e056c76d4eeb85163bac1494f9b804a02e2411c6eb0ce217e42ef88230e1d381e32982368ba317442eb84311c0e3e6c8d3530b81b60ae27d6c6cb1f5946762eb919d03714c26165906909b2056c26e8deb039a00b28e7c0850159453e3d18767108542ce162914f01f238cc8598300a29f0b148a781bb00de07d48e751518d5e4542970c1d125c20cbc1938029028e04aa983c1d10e0a43b419385f106621c3a982c5f10d2d4c0e10d8e7aa6030a7c89f52ff9f3202fc046835ea5fb17fc93a52fb843207340cf4fc59ed221ac71c8df70d9e19547e2834f0d4e18b475052f98caa1b3c2e04267a12e099c33e81c8a4eb19dc93a41cf839e067a97bc4471cd14bd60d8819e9c8f132472352f38c9a17fc79d88392292115c34a52f1a27e1ba41dc92ef8bfe4bb68a68518a27f19cc32685190bfe44fa3dcc365034a458c3dc8e7ca5d70dc414b92e984023dda973c37112ed4b96829864125a53be634490ed03a217c477c52cf90d618b496752e3842a386a970c18b21da4b7e215840482eb1a0405981751d414b7631a92d18d5e1d728b9d1730d2d1ea61bb8201053238747bb87a910ed3f367e68ea0a55744dc77d9044a2c70af41b59162a4b7106c92d4f2d82763cb2905c1dd24150bae0a682eaa28f1b5c8a34fed8ac23fb294bc36525a1173620a85cca20b10648824ff98da23fe2949c64f252d49d63279292a4270d9c90942cf9bfa0b3a8adc6e924e91a8e33f915a8c5718ac3514dfb8c6e37ea93ec42325553c6e0258f1aa42304e490850398b6640e2226c44d24f947d606d91f4a5b704dc08841c783ba071a893c1e1224d431621890c49f3b1bac7ce4f6b89463daa86ec1f721b948e60a19238a19f167c867509183ae42428a4c64d2291477631b91dca21b053488650b1867a42c23f9c67b0fe5432e21390caa11f07cc84744db8dde136a093c6f9024d21460f68850908300ec420483183f220c24c5c2e51315485e0419216a5b3052c86b42fb80820bea48bc425122d2f8e06b8be2a0071b948014fc7884a3f1a73fc4251cfd39c601e8e70a5af0d9414f92d0a5ab0dcc14f8f5904d94b4e1d28e1aa5430b249504e7d8d9a39f2901c13b24054b461c78f3f10b14b3e71c834aa59b1ebc80c52cb8e021d72964c6210c5242e2963c0b30d060e8475088810f5e1fe4137863109314b1621b854c9dc7062c0e88ee29e1307e478452c387de009405552c183e606e295fc1fb0c3d173609a83cd09fa0f9c2e68532a3e305348f8529f8b124a7a934c3ed24d20fc295ec41f01aa1da295dc0e3015d4416067845907d2441404f51f1a3e20bda95ccf870d1e3ea295bc07300da0ada95ac043026a1db20d4c1dd0b7a064c0d452b38dba1742142c21d050a023a958c0dd09463e1a957c68f095d42ae21890aaa13b03c409d909ca55b05043b652ab82821c2c29b4007806e1f743b6800707c54aa60709278a54f036c7d452a58eee49aa951c0e308f24322721c2810c910f4e1e983ec99cf07ec721409399ce058463340918126024432452a1858e00b2266c4a301ba133278dc1451e354a7e20c84e908ae496e92d83e2a53b0dcc19a8f691f4a3e7294dc0db1c113fe62b28ff8a53310f422f529785463f5c94acea90d354a4e14f8696a5231b6c7e1528f8d661ae4393454b82960612148c06d0a950a26148864105114a3633b826a8edf19843b7528b8ab613642c25271a4e2120a944c0b319154a067ff8488890b12142448663122d05d69408174a28319348a0528781b23e1a942c1452507480482d855aa5031e3c441527f8296046486b80fd0ab549f6012802909ba05742ad527b81be49e60428e4c9f5b1bcc2918faca4ef193c89b52758d8e)) (q (ReplayFast.packedGroup 6 0x1ebc71c87db1a6a29ec1c7914b052e4d9475f834b00f60f0406582bf066e026c3bc81610f3a099a69ac5d10e120ea42bf85431602148c1c88dac99e70e5c7e24867852e219c7d58234991734d467981651915442e8ef897aa0b30a5c82c47918cca442a160c2c1057e004c3c881a6a7870a8c89f5297866a4a5a9b5c5231bc94b369e38a5f214f0a5c54b4ccf999e37942768dd290f321e485351df86ea2872315c7310c5541f637489ad066a41f28a4d1df10b91aa63998e170d513f163408ea09a533ba49b5855a8ba345242e892cd140e1ba41cc93c30ea917469ea85d107324b322e8c5d10e1245242a18fc527ae34a40c48a070a46355c7b78edd278721fc41493c3263934a63848543169a2dac55b8523066a0dcc6e48da51b7246a4725830f06a2341e6ab8d0702be34a29ebcfc50e1245242a192cd0312281c2918d571ede3b7429186cb10fe21f44148761263a3f5c1dd897b06f636e27e2c5d10e1245242a192cd1f8a0eac9e88dc89f8b3f1428c8a189f8b17442c2868f031221fc41493d71cbe16cc35e8fc4a7af1ba438485430d960e249b38523263a355c1dd8db8a6cf2d245a58a550ce63c9a822c68120894526966839909b2111c8a4856b0ab64f5c8508667259a1ba4365875510fe20a49b3874b06a2372c66284eb27861c429efc5b30dc238829b3d2cd26ce4f5e9ea9149a59a45241cc86e90d9628744d68a1906e64dd6339864f1f994d9e4e184e31359452696684d90e0e40e41cc86cb0dd2287450c8a150ce6193c9788fcc9f8b1ba4223839926ce055c4e18fc51439450e2ff914909d21c32816c9952286287481689aca5d7265497591438d02450c43553678ab615743aa887d0ec24bae50e8fe514294b969e989c29f8b0da47e28a14a59b174450f507d85ca25ec3e4c37110cd1ab619a837125d60a5c83e44e387261ba439884e28c5f1f24317462b8c561ab442a87cd0c5f21fc8ba44e3866a0af41b2908709c618ae317862aa10f0e4c43f9066966719cc7e64a99966602cc54c50458cfe29fa818cdb91b6613b46604f278cba0dd47e6409d80f2030c04e4c27885e153243cc36906ce2982411c67f1f9917462e884470e122864411856b0cce15fc2a18ec51ee23ecc3a586b306c6156c0ab8879140e270c29193c1278e2abe1588d9290f31c242a186cb0e662abc1c884d70a461bb443c8c270f9220a442a8e53057a17fc5584b47872a29ca557caaf27722a32048c09126cd208e38086cb0e123b142c0857f0a863c9c8189053074a414416586851bd63e640c481c31046148c64f8dc902d2355a411caaf168e0cd44115031954a2b6c9ba8a729e4f4f5c1b4864f242a21cc438886b10ee1ebc4148e390fb60e44822938d14dd17462e88f27074a270a793c709088e1744818857f0a861c042c08ec505863c9c77f875d0c6a18f484392cd25ca3f8411093c7056240e4710861505e629b2966cacf158a3eb456b50319d8a2b6454b83a520620e547e84e558a4636e22e8d3d514321c24762858127be19ac0c48e550aba15fc2a185d1071a281c2918d571ede0da43279215132a4b344f445d19d8a4f7c38086cb0e123bfc3ae85d10cde265414f8a1d180e3aaa72ac709088e15fc2a18a1927aa3b149ef85810692113472a8a070a46364c14f89949cab19ac72a84830912029415b807303f6144c1f853df86920e249df93c727bb0ac46c253db8d1a397a9ecc33525a94f5e55a8b6527722a62966c873053e082c96653d58dc63dc29e9c365135921e69b2906d14dd0ad652a8879056a3f5a9e8c523140d4e9e9d3836090a71b2c4d68a07066a135c376931d10a6217a591c4d70dda44f243ccb2314aa21e4546435586aa1922429ce170e660d9415e83910d531aa442953cf87220d2a822c335208a4c74546538b94aa4e2c52453cd959e4e2c55253cb8a4636b289ec8291016148c89e53c987220d3a9b5c4dd09be4dac324508780ce01842699086a27b4c74198913d0a0139de0908e76a78f0a8c14f8a44a78b0dfc9714e77866239da9d9c523276547c617f91f106094f0e19a89aca7830b2c1d2837f1fe54efe1b3897aa52f0a5c94b47bf866a1efa9a7d2c5086e4d3a9dec3a71c1d17a634285e8a06f19a40089036a6470a7c99153bb885e0fd29dbc38f108a210c4278e170f561f6c9c65357853e4eda7c2c55f0a561b2c9ab85ff1f0a3cec352886590ca1c329dcc33525ad4ede33b869aa76b00fc01e85d68f7f0dc43df4f858d960f847c293569f4346847d053b387fa13fa811c4d720454ec62238488a75f15944f1514b8cba3f5c14b8201229621ca9a8c70d09d216fa885c1b722164d4481953ad852a09729d5c6b10b6642ca9d4c7830ffd4cee244933b09154e9e10a838aa74b4a8436146a98c5e1aa41a553a38be24e823bac0130ee94e8637d86df067a1ca28cec6dd23394e7e210876ca31f05642ab918ea73b0f8494c539b8dee17a29ccc13909e9482e35a86bb0e5108263188209241612629cbc70d09c245229cac5f121d94e4e0ab8ffca723013402785eea71f4dfc480538d853e19dc9b2909702c20f12995c67126554e2e19a931ca71315c450653878dca3fba9c2c39520313c9679284bca70719c42fc86eb0bbd4e061d28fe0a2d715c44e047639fae1d8c8b5537f8cca174a9bec15702f14dee078810e89f3) (ReplayFast.packedGroup 6 0x10f434a8fcf09252b6e86092b109112a961058aa495af1b2c7cb4ad58dd23b7a567c5b50c2a30ba55bc085249d2ace1ce8681041642e2558c4d91c590b5e2ff864d0dd21b2c440887f15623cec41485c105ae1c3a558c5ff0b5e1ba439886cb110221fc79d8829272e2152557c6af06552a96341843d0ecd2a6e320825c94bf37dc71c9174949f17d426d45e18cf21782524c36f040a197477748538bfe2d72385c6ed0a46135c405882909fe3f3c72945d1873602cc64a431186de426215fc1ed23e90ad606c80b8815b1c2c15a8311015a0dfc33482150ba21b2c1658e1106be47bc0d08853140e1bb472282be90a71c2c15a8311015a0dfc10a85d10cd20b2c1af91ef0342384436584d90e0e4f7c42982bf857e275a429c70b0dd2287a15fca1f132a28546798f6d20690ad63858311057e1744365856f056a287c3748853073240b2429c3a30732372a385c0ad06224f04385431193860c4415f885286230c444e148238aca3dfa188c57f057e26b42718a1e857f02b43ce8a5f015a174415f837b1fc238441c68189143e15bc3748823056a35641dd8da725d60c4499b48238ade06246dd8a491a850afe38485d10ade0afc411854315350afe15f89c2904717442be8aaf14be1b2c41185d1056a15bc527844d07e6374c1f08aa490472c345828b0b157e2bac37486550726208a557c5d10ade02b42269338954b1b2c5b08b630aca196c8244a5f815a1c2c3cec6e30cd20e043a3470b8afe174455242bf86d22872133cdb91b7a1c2c6cd40ad92f60afc05682670f3a0e0c1c58a1f20fa297c10d85b30cc24d642c240ad92f6099c3ce838b070615fc38384d927be297c50f4089815a473c044855a94bf1ba483e89ad142a451c2fa85f114bd2a6637f86c28f3b1744133879d06fa2a64552c7090a8615bc54dca1d140e49cc9b54a998ba21b2c2bf8a1f0dd228744bd92730cba29ce1cc90288f43484c3d04a5fa1da285a3ceca5f04ce0e242e88a730e861e744e1897b0e12150c3a783990312281c54d8523185237246ab858507564d641408161193d1e7626c87070f3a40e42db83f318162a3654689d694e729cc54c4a9b9ffa1f34442906695331c242a1844d04ce0e242e88a070a46275c7d983f31ba22a361f08a1494e7099c1c486e30f3a298e31b874494bf287c4bd82bf8e1215fc2a193d11d8a0afc55747c9866a1ba43e44a5d8cbe297a527c39107322b72433c80710e23dfa356c2ed0d850afe15190a6856b49cc50e426784ce0afc15a86ad12f638443658371140e26b44ca88b11166135c29186ed0dc6219c50f87490d020e5c2ae8ea110fe201c41484f5208e4c72433c2cb1dae41cc380918e8d5b293c4d6837112f50ad64bd8267056a287c1cc826705960afc15a86ad143e1ba47088a5d0cbe41f437189950402219c3aa8df70f41297638485430ba2395458046ad84ce0ad450f839904ce0afc52784d90e0e4f7c15a8e1120fa1ab2527c2cb0f3a16e432293ab06bd1ab62e88a9b154a2d8c3568ab6856b38441d28a7305690afe527910b057d293e1338e110ba21b2c5278a61148a15947bf886b1bee297453186e919e5297636585d1149e29842b28f7f10e220a413383a50e0215fc52a8b2327150afe1338e110d961c2415f86e914ba150c6dc852316962a341cb86811e4d29762be8e1107320b2c97f904519263c9c54c42bf8ba2099c52e82bf1699297670883a514ba29ce1ca899494bb06242b78daf1a7e29269398f6e857f15fc50f426793864efc13384e3057e17443848ab114922d1c52784d90e0e1e7481c85b714e62972558c26709c60e4c15f870918063914558879d0a8636e42918b4927862d123cec4d90e0e1e72558cab327862ac255ac03d00760c1252fc67f087a42f23cec6e321bd0afe43c82bf0ba22afc56d85650f390afe13388790ba21b2c1c984e3159e1ba443c8a5f0e9e36c415f83aa94bf293c5308a5f0cb62cca15fc6e9057e197c55a4acf8e121ba436585431caa4d9a55ac6e909b21c1c56a8673054644fc7938acf20722ad256acb651e4e3b3433f8a2b1da62cba567cb611e4e3b3433f8b5d1da62cb215fcb0b1fae3c9c43586810cf219fc6fb8a7b160e2bac0c584031dba2c02133c2670722270a133c267057e287a552c4d90e0e2c3437182c320721b0c5b185b714e70f841f98bfc857f0afc9df89c294df19dc99342bf8ba23b144eb8709056a29bc5398543057d29ce5258a73052e13641588ad917d219dc5679335154a2b5419a86e1061235ea537c70914de2b5c5a3c5431caa295256bca4509b20ac452f93b9278e29245f48ace94df29bc56b829727b92b5e38485431caa2a32537c4d9056229bc14b8be9159e4a5c4d64a6f85622a5c9e38be9159e29bc19a8f3e959f1b8c8b642b5a59a0ac46c0426784ce0ad41c88b46856b099c15a826710f20eac6d842b590f21c242bf8543056a0afe72a8ace856b1c242a186cb0b0236e42918b4b14aa081415a426784ce1b2c15f8b6b0aca3dfc438882915ae34d42bf839127992b5e56b8d3587222b725a6c7090a8639545a64ad785860e3438085810afe4b841c88ad7159e1bac26b913c96d70e4456d42bf84ce21e415f85650ba21e762b78dba857f1c245b583a90afe150c9e58b4a84cf21e42e886cb157e2c345858a4f040a3f5c439886b10ee)))) (q (q (q (ReplayFast.packedGroup 6 0x28025b7c6df150215d450d4b698caa158425b818127992d6e2f987f2968712dc897886d1c612cf637186df16862dbc54085750b022da459e8181096e15fc5ad85430a3e377c7808d56969f4f2c7bf4b478dbe280259bd2b701d2133a568ceaf26d12a7e36f8a3295031b7c51d485b8be6411a188c6e506221b7c51247c786d24d9477d921486231b9418889fa8c4321c44148873106a1bac36286b50d5e177c9a3870e86234fac5408311015a1f1c8978621215e1ba429586c51fb61d4443f882923151f1e3628a810dd24fac18880ad0a5621c4414871110d637dc3748fdb076a1d52188c31110d637dc3e38a810dd21b94679899686230c4437293eb0d8a2b42188d3eb10461b944ec86e527d62a04374885b1fc20e348a4932d02ae08543e383110d8a19ac2b88e67132e27ac5048a2302ea4c7432783bb0e71216e9f588230dca276433586e527d62a043e3882313b215c43598573138a159c7158447089a4cec042815d01fe1ba435a86af132e27ac50483a10166452442d931d03864fa23e3d3eb06221b9434487c7153e208c36286b115a24bdc4ec4ad19fae25f2563c3a31c220bcc4104a9f8f8e2a0437483110d8a1ad4438882907464c1a3e3c31115021ba436286b50f8e21c443588291bee4d843aa47c795020c4434486e50d5e1f1c2b8857315a22a7c56347c7a7d62a0441186e50d8a1acc1c983690e761f1c2ae81571c56276254fceb10e1621fa540ca81015a15d49f94a818dca4fac5408a9e95bf193c8974a9f8d8a158429589c5153b06041b48fea95034fcc1d2831127e61a1496848218d6a1abc9aa431186221b9454e80ad10421ba4679887f10162a0451048218dca20845144a9d90424fc22f0c047008a1782540c6eb0ae228242b984d70a4613fc1fe89ea93333e944114821a7d60c4437286c50aea02b42b08a8113322082532c1891aad266629585610c9e2664897857f10ea2d3c2a3818120e120861318adf0b022cdc1ca8181016620845a3932d14c92a0629593eb0ac20da483b90ae90d34edc93a431186221b944cb43119d8a4fcc54f80ad15020c449f586e50d660e8c1c689c514423b2c43e8e170ec2208c43489d902ae2a3e2b38e2a86232a049f58a9f015a1b9435a8399062227147f08e0f06c62a744358df7151d2a7684c897c86234fac3728a8f10fa1d8418888230d624ef44ec897d0ae244845048a231f5a27aa547cecb14412a063728a9f015a2a7437286e91dda21fc40585710ae62a3c54084d727652a7e54f93f1a77a4fc49f9c6e514514fc69f5852b0dd615847fa4a9f953e4ef63728a20953f14ac9f585610dca1b144cc93bd153d3fa67f490aea77b14ac9f58561277a41de83b8874a77b4fac37286c50d6a1cec1b18369277a27124ccc6eb0c9e17e44cc53efa106355a9f6c3a30732360273bc6c50d5e202c41485011cee1c429f5c6e30dca289a9f4c33106552d16440887f1e7620a45a253278c9a17fc993514d8dd2453456a4a858cea19dc54253278d2e4c9c42384e9105238b29f3c873107249d29f2c8251bee09229f1c5691f654f8616b8ad4968b1ba45a24ff583020e647fa53df899635527edc5610da214ac3748fda881310a42044219839a086414553dd830238da9ebc29f1db14f4607c808b02b93e0e3b08f82a26319cc8988edea79b1b3c39b886d0b293d861cc8f6120cd4f2e7549356a48b10d492253c7866a1b3438753bf85463b629d5c6f11dbd4e5e37d8728a71712dc327859110da1cda9c3c6e90ea14dae3ed9367853e0f127e1c6e11f854d361cc89ce9e2f075c78b52a984964aa299fc0db056d4ce636d8744a66b1c7c28386c2a603364c65d84ed1b194bfe6a68d5709da32ba975c3b71b3d4af63c2811294b715c452d4ffb84363fea94bc8390f95493e0779112a41b3a740f585ea959f16cc56751f586d24cfa8f7c397260109263788248a3bf16cc9c350358daa40d22f0c6ef0bc1208e36888229d231b5474841cf859a073a106c67704194636367918ca2a71b248a9517f806a48328bac137222543de32b90f68bd31bf42f4516189621222311c623226d452e3718f8aa28f17c482b507380e241ca8a1c6e31f8540e681c8fe4a27b19849da510b8bfe415a87bc3e121ed331e2748cc6a07317d481c50f789664a6285cc83920ad429e326907d8bfe38b48b09056a0e701a4267502d8ce217e481650578cea12dc34a50478ce21a52822c5ff145118ce2d7820b0d06195c396843d0c6540e67d28ee69f1b0f6c2f88f8ca05b43dc773502784160d2a76cc6511db1407633a84b72699405e1b48a3c9f9f0d944d442e186ca0b827d5c365136d3e5e1e883ee9edb12dc34d4f3f8976194434d4f278ce61a52779c5b50d12397a777c65b0caa276240ec81d0b213afe28c887f105245542c48e2c9cab1b8c3a44e2d8d9245fa6d7c8290c5d2bb625b84bb15d936067b78fd09af717e43f94d3586920e0a124c67f1d4108ee11d82490c91325634b8695257a1c325fec56513b92fa614c905687d7198c75e802d07d6120a5b5c66716cb15ac3a54b63a5923f325b0c10b05f92d762ac8ef2969b082c5994b4b8d1e40da580c5b516012d261ed9298968f3e642a98ca0968b1b2c8a14b3386963bec39f4b2f8bfe4072591c64f0e6d2c2e2d790171fc92c1e01f803909152c0626c902695d7) (ReplayFast.packedGroup 6 0xea453e81810afe16042a18af11aae02cc8418c9e8a431b8c07a8afd0d5e2a845618575069e02b436f86b50b0215fc578854325c20e440c0852114f92a860ba86e315422c74569c68520a52a86550817515a603d44e9856115af15d40564ad3a75e2bfa550c17513c6274c07a83110d5e1a142bf8fe510e21c2c4ea4a8ba1da271a404c523101129c61b483931f9920261f0882310123fe23ddc5f50f7529a632a86e90ce617fc52c8fe51ed24c9c1d792f094b319cc374887310e221ac41c88291bee1a5c38783b30a31293e79b8822929f17fc9a5472d90720ee434b463f8c0e078497c43fb8abe27821a7c52b0159083e79d8e9082eb05d410780f50c7e2a2c05683110dc61cb41a78b3d158e0fea1a7c175041e03d431f8a8b015a0c44371834f0e5b2b8c5a385230ae22b4a1a7cb3d07f605d407a83110dc60e8c1a78fe116da0e649e18a6887f71b8c18880f5151618fc056817507f647bc51a43fb90fe20a455085ff1ca638c21fccb4515a905d6545817501ea0c4432a86e90d8a17d4776834f110221fc1c68f3b10524d448144175873203d454581750622195437486c520521d545a28a2a869f3bb41fc887e82eb03d41888655041e2a2c37486c502ea2b1c87685f1069a40a43aa888110fe3cec4149350869b1d3c9a6417581ea0c4454586c5069a05d417286550dd247bc1cb8bfd205105d607a820f0c7e2a2c05686e906221acc2b88a8f0ae6055c1a7817510fe33cc4c54175862203d45458523168e195410786e90d8a1abc4148b690e164c741c6866f230a0eec4c5817513dd0d3e4c591ef14190d3607a820f0c7e2a2c05686e90e9e0eac1a683990eaa21fc5b4857114e10d363a783ab01ea083c31f8a8b015a1ba4679887f16d245aa107c0f50dd20c445b78b2701ea1ba454586b30dc618fc056908710161d3c1a4834f0756083c0c583f71f6a1f9c18890ed0be23a4441483930d8a1ad4833870f10fa0cc470b93530a2a2c0c7798a8f27262962107c72d01ea2a2c31f80ad16de421c41486e9062217d474c8a4f1f3a076c33c85dd1ca61f9c56b85e107261d5443e8e17062203d42fa86e305aa1b1435985711606253c547857302ae2ca49e48ffd069a0fec314820f058217021a7c6e301ea18fc54580ad210e1ba41a78b6907f215c45a943f990523a6407a83110d6a1abc52793471f390d3e07a86e90dc60e4c5f48ea110fa385c359863f151602b45b7908710520c447078b6907f218a432b834f02ae2a3c4f043f981ea1acc37183110c7e2a2c0568b6f072638d42b983f89c6b38d4718c57115250fe60ab89f30b5e2a3c4cf89e104160fe2707c0f50dd21b1435a930697d303d484388290cf203d437486e30d8a1ad45f49307145d2fa6340899e96df03d418886e30d8a0da41c992f114692da607a852309ae39da59dc1c31bd52c9e7b4886b1bee2c9a545c6e314062cf443e876107320c4407a8f690d8a4bc44ff463f81ea1ba41888b3b0c7e0e6475f89fe8c7f18fc2c386e316d24fb437180f516762da4545831123de2d025b4c0f50dd20c44362865514e52cee07a86e90a562cec7fa4b478dd22b548498e2c9677158407a86e906221b8c1cc8ebf146918fe1888b3d0c7e2cec43e87611ed20da44df4b3b8c7e2c563718a028c7f2cf443e876110fe0c442f6863f01ea0c4441486e91dce17d42f886e30e5a43b44cf472d8dc628ba31fc6af0dc603d459e887f062221f43b085ed0dd220a42958e2d1dce17c42fa8ae3073e1b14388833111061e3c44087f90f5e161c3a786b50d02082c59d848f01661cb413781c30c7e17ac58a8ff50656111c5a3463f891e0cc407a85870dd21d3c35a86af0c7e3fd41958b478aba04849be928a96770c4407a8b3d10fe20a43748ee70bea14ac716887d0ec217b43718b4714561a1c59d4b4781ea0c4459e887f10521ba477385f510fa1d842f686e3145e1abc37180f5167a21fc188887d0ec217b437488290a5638b477385f10e1628443818b3a967b464407a4b3186d23da2593c3930ea92b461c98524953f1bc45074a818f661d5a2f6c655225d17462ce855a8b87055c2ad45258eae1d5431690a28a4317448418d4689ff220482143f98e6219fc21e90ba81eb03d45a3420d873e271a07ac6e301ea1b7c51c40f581ea0c4454f864d0dbe08348978a1a841b2a0454f867310d637dc593875681eb2a0454f8b3d01ea1b7c2b88a0e82f319342b283e115a2208a07acb310dbe3ac443e87611046277c36283110c9a19cc378918516623ac443e87611fca13fc1fe85210d5e1b7c35983f907ee011c2ae88830f1e220441c87af10fe16bc39884d710aa38ac0ab88c306ea260c779899d074202cc0ba8179026203d4326927526ae17c430185ed0419148636f8a2c89ff1b7c5988eb110fa1d841888fe510fe202c4408f3b0d8a193437884d709fe13a42df85f3145a0c443268b311d62220479d86c510fa1d847f2887f10161bc426b84ff09d216fc2f885c30a42149428180430ff21ebc36f90ed05aa267401a8673258e0e840598be91e2e12e424b4b3d8dbe1b8c51c4b318ae61b7c4f84b2787322a02590c6730ead2a0636f8a8116d22c84593857516612c9e2c08a8096432da41888b3d0caa2a0436f858103022c842b0912f10ea151c838857f164d2da636f8a3306222cf436f8b6f16d2)) (q (ReplayFast.packedGroup 6 0x3a82270c6f309c1113e0098643089e4e92371c4d70de218aa36fc653229d119e2d786551d823da2230c4670c4e1182355c859252e4c8a353c20506de0e4c31fc7c50c7e1a8485b463f9d421a743e2462d840a0d9c9e745eb8c9e1ce21ebc5ef0bd60f5c96f452f99f6059464945219d8e0ac2270c67b1d2910fe0f8832488070dec99682c5206647247ca43df810a00b2188c39f1d410bce35586a50d3e0da4150c39325922d8c96787388393405c4e74195802600f401d830282eb004c8f840f59df6409a009c2a101ea05d40098575015a065429183110392004c371858113e50a8618880f502ea065417983df054202b21efc52303910bce07a817500262b5c18880f502ea065429186ed0dc6429c51a41a7992233e40b28d3c832b004c07a817515ae069c17980f502ea004c188819516063bfc1ef419582ea004c07a83110dc62d5c2c0819516510f7e0ba801301ea0c445a88581032a2c92179c57f002507262b08a7c834f0c4407a81a702ea17b443a85470ac214ac7c741a780260ea40d3848f01ea05d4295858700261b7c371857f0a862a4c0c080b327de327c8068c82832b14ac2ff8194834f004c37185810afe2ca20bac311162a072459883df10ea151c438882910d60bcc0e480f5162a13841888655002616bc3628403087e05d42908af90afe17d40d38af4887f29e40c0852e88070bcc07a8b1509c2100c00983110d8a1ad435783a90afe4b8421f8af515f2149c112443f8ac64f72179c1c901ea2c54270843f0622195400986c50d660bcc3168a9d0752157454487c71c5518b607a84e10a4e004c310c57f13ed0bce009857f088e138407a89f70a4e07241c886df0542004c2bf854309c22c5436286b50d5e0da40c08a9d1b5a351c2ae82f3250a0ca2297c6550ac612cc9e644e1854227e2220c83925f910fe1ef8b1501ea0a84188865500261b142bf89f90bfe415c4238829034e27da201c58100250f7e009858113c90a862ba8012839307244df42378b5e05d44218196844b1bb41fe867b0f7507264ff80f50d5e1b7c0098ec7062217fc37283a527020ac48088eff05e618546d48d9707663732009c01315e1069e3768e86832f19d44a741758e662a92009c6e302ea004c51e41958c9a415c25b884d0a8e4622009c31100263f9407a8655225e02b42b98f6915860d8c0ba857106d227d433a89cf1c22284c4c586ed053e4c9a009cae302ea03d443888751052151c7298013046e2d9c1a785611f1d004e07a80130d4e188458b831115c61b1443888291ca6065433a86770392065c57f836305e608942be81a6844b19d431683110caa05d43628a8516722b1c4108acd071a2cca0d3c1750dc61ac45958b55152a44845638388832f19d40ba81a6832b03d4439883915c60c4432a819520ae02b479d8b170d8a16fc1ed88711052394c188865515c61a54258817515fa065c3358a5a832f2b8c3d1419581ea004c352862115c621c44148e53100e21cc41c8f3b10d605d418882d50d8a0724112819512a625040cb8577069d065632a86970d2a035497c81df0b7e0f7c01a8a4f0eda1ffc25e852b032a1c4a112c52f27321c4a0e4c17501ea158405681a78ae215cc595419782ea1b9436f86af008e259c4a9894108061c0c3438dd91f79065632a86970d2a035497c81df0b7e0f741ef8035149e1cbc2d787710ed61e5c3d181a71cc60654220876680270c4432a8ae30d8a21cc79d85bf07ba0f7c97c803501ea21c44148e53107221ac527872f02ea16bc16a93510e1a1c3c773834f0a5e138431f8b0b032e0a840e48eab0d2a035421f8013097a08943ff89530ed9004e386852f069e394c39780130ae2254a21fd2f9032e18fc01a80050ee21e5c3d181a6844b15dc3c940138d2a035401a8c950ee2004c3cb843f034e08943b34793897a250478742a181ea21c441486c515c61c341a78e53046d07264398f3b0f4e21dc3ed83110caa2b8c36285bf07be188407a887110521c3c386852f0e5e4d442708b0b0c5a072419884ed069e394c11b867702ea1ad42b88b55152a4d4c0e89239196d08de0ba8b1a83930c4457192f9032e03d431f8331006a195416a86b50d5e01140e181c90f361e643c9876921220dd4150823701963c7c1e2462186222b8c07a88711052394c0ba8b03015a18843388b1a8c431b1418880f510e220a457188731e76195437593510b7e1c342978b03015a0f7c7298839149e05d43108695163715c45ac462181ea1bac5718873106a17741fb85df10e220a4362870d0a3a0c4479d8f9d0c7e4be4435878d02ea0b5435986af1636032406a80d31d562d6428d862102420e340bb4b1b808a00d43b6917f0ffe3aac25f4b178622195457186c510e63cec2df83df25f221c44148839106a293c0ba80f505aa2c6c2908b170dd619c475b870d0d2e1a540eb852f01aa45fa581c6eb0ac240e257fc34f015a1954897856110e621c479d880710524be4773871303421a941988b6109e92bf622385670905293e5278e9095e305d45024ae99b1a16f46b14ae381ea0c442ff8ac382ea28da550c6ed1f6914860ba89e301ea148456b85210aea2bda290caa101ea148418886550afe2bd437685270b022ba483e8afa8f8f055c3e34aa18a42158407a852b062229f683b85ec8a4303d436f86e315fa15d4056834f0a42) (ReplayFast.packedGroup 6 0x1dac02b8777100646ec1f9806d08a2026c93584bd00ee45645c44b6d9816472c05347299816029c2d985b716ea2db439491c116f92dde078911296eb1adc32286bf0b6618dc2da85b903aa2dd40f381e903c607745f38bcf17b606ec5b38e8721e239b25bacbf703ca07845f68bd5177e3a1a5b6c07917ea302c0538e351c961ca403c80cb181616cc2db91bb07e6245c036807308a230440238e131936088c15c4b57972a435c5db47298d6e1ac4394891a87bf154c1ef43e59f1e302a1efc0791816029c71a80cb23c62e7403d80310b6616dc877877916e6026a053cc0b1cf2029a0f7c63d0c8a16d42dc81ef03a6399418680e91f910c165ba82f516ed029e60585b30b6e18dc053864316ad029e03c8c0b0d7e16cc2dc86b1193e0f7c06980d1178e306460a8beb0106423c0538bd317fe0f945ca830509d60b7c4d443e58c861af4726855a87bf01e46058c9f07ca16cc2da8b6d1c962f248e384512376245c02f8bad184a30ac60d8c11173213ac4fe83df17160ff478b84bd17761ffc3c1922087bf13ac901920501da0f7c5dd4bad96da2eb2643c9f713fa0ff44f24bc9990e435c643811f16da2f247888bba97932db45e48f11a742246a5e4cc0b007e16e42db8f11009603dc5e4802d01062e22788ccf900f1321e7c58c0a97fb107c25e8f110a612f86023804517c12fd609f813d17e92f260b08078978f034c8f04b8b984a47b46084b6d96da302a5b9c45107e501e603c8bcb18162e2c7c5911c80f3302c2d985b50b6e01e42478e7f2376495c64c842d16e62eb67be891a965f19345974b7398361244608407980f2302c73c85b30b6e302c92b80b10c7a190c7c784af182216cc2da8b72973b16cc48b8c0c80f302c4605863d0c8616cc2da83f700f22db473c84af18362dce4f68b7313d52e3e073818496b304bc92745d1828a06322e1c5b30b6a3c121f7c415255901e61fb80b10c7a190c25884af00f2302c64c83f70b6616dc2e1925707dd170e5e383f70d6e1af45ce851b09fa279a1f7c5b513da16cc4f586b70d622f245e085f513e20c4c394407980f2302c2e18c2d0c861af42d985b71e3e11fc1f785d11da9170e60584b124be190c31b8489238d01e61fb84131816170c03c855d0c860fdc31e80b1096212bc60585b30c6e16d42db89eb13da2d6424483ef13a210c422d8b7d16e717cc4f74b5989622d642ae8ee896b3190c1fb863d016212bc60586b70d7a49ec78b801113e62ff45b6851b13ca279c2b089e916b213f47be891b184901e6321863d016212c42578bad00f222946438c99171e2f1c27589e480f3157406484b10c8616cc31b85b709122dcc1f7807908b6026c217877d178e200c2c484bc8b87157435e86430b853d6606f8f5896d330bc5b48c1e9f1f16cc48b4f8b80e246ea7acc1530309327e2d985b7085a327a79bc14520b53c7e2d985b7010a11fc80792529e2f012c07f83de96b316748dd805f16b20f7c07f8baa9e1f008488b4e4d80923932786c531069e14d21efc5b90b6e00e41ef4dfd83da09dc6fe4f01891e0ffa767c07901313b0613d8fa89d7f116c04f4e5d81be3972733c0f11ccd3a5602281dd0ed53a1e35f86b116ce0c0485a4e7784960ac2733c137021d299e339867914cd398e2fa85f314652d4e35b85b30b6a1ac45a987249c9b00ec2dc85b7011603e4016482b82a620aa5e2c37313712f065e08bc49c97392c21184211829392e84f8c249c6b16cc2db91ac97832f042ed8bc897cb2f946174e31940a28f42b08a1e97cb2f942ed8c129c1f07e49864e0985e2434a6f2cc2f181616f45eb4ba397462f225decb9b23722ef26ecd22f1c992efe8788bbe867f0cfc5cd4dad82a24c3a6b6c6eb253933e65d4815f177516ae2d59144996f1adc3588726993f11d41f74c959eb23da25dfc6b70d7e16d42dc832910a242fa5d1cba3177d177e37985de992310dc2464bfd9932302a5fdc18d236d2fa65eb8bf1045a2dfa5b7c5b30b6a01b4035861896db16cc2db925696d31a4c5f84b678b6616e412281f303752d866018bfb07762f2a5acc6430b6618dc2db842d16af12241f94b5580124b6a5a9c727086e3c125a8c0ff23cd2cf63938b39886e1862599d229166310cc2694b2b8a724182594ca31147617e451b4b2788663c32592d0a910e12c766988c43045a34e258dc0ad14352c5e32e9214962b35646f2858f1bc12c2e6c88d6d045a315a583d3a706b92c0e1c58e108e7f1b54748873f12712bfe332860f25652be62c6858b1bbd2bd614b82a312092bc61a7871095c70da439e4ad78cb61b1c2fc91771efd2b1e6508d0902ca3562561c05f00b61512351c43d0d452a9633f9386953b195477685f32172220252cc6850dfa4e42396c6db1f150ebe363864f0ce61ba452c872d075a0ebc8b9472d94b21b1c32786730dd21464976872d1101296632786c714b248521ebc68903a20f5c81b4a958db61152549c9470da224d4767896095071b7422a4a7d8da23d72166c2cd0d8529e675980130d861374899802c94b709cc7044967877a0edc6d849538c8e18ec583494f8cd21d324a0c55f21ed20868d48e4a8f8f051c82d47c58d0218fa3ddc66906fe0854541874c8f370df472a4291852202ba3cbcecb1d6a136a3c9c69d1d411d9e3de862e841f083c4404713857a1b4c59946e58de2))) (q (q (ReplayFast.packedGroup 6 0x18c48882d5068e069401e83351ac924464888bb5926e247e3338039007e2ee2488c911156a243448f8e111215247e5c286e907261d5443e8e171ffa055c71449118d922e143748911121a0df448f839305861d540ca887f066220a43878f9d17692446031806100ca019c5e6891123660df45c28bc9168e249a5e7cdf715492446488837d12412f361118d35178f0b0c0ca8331170a0e4c5e34bc9a2860d3a5e3c6c9170a1ba43aa92ef10fe20a43878f9d0be22efe876896097772d8c45a4bb9888e15ac2454bb7956a24325dac5f1176743b449943f987f223325c4c2110cd2096a4a2c92716ea23ba1fcc3f91151243e3648b850dd22dec1c9875510fe20a43878f9d0be225121fccb89121e23145b188b5170a0fe445f4b8980c6019c2b4854d118a0d3c5b1803f116a0f846e8490f918a243c61682c300262e22487cb63170a2ecc108801116a219a49ac837f121e138c44c490f922a24649a4890e9767018c030806500ce46cc01e803f116a0f846b581a511112ec670e873906de242a5d7cc5b1baa11646f14bad9c16387c5524ba9a0d20b2c76981d10e0a37aa4acc5f912b12e9e7768959a1da25625d2d0ed12c92e8614a8b8a973f192c32a864f276a256a5cec64f0e792e666418cef02d6345a5cbc39123ea34fa5cac3691f552e4e6888c7f19d12e460c088b09687193c5a14b8d8dba40025c5c66b04b52e26031803b007e019c6678e730a912e1e031803b007e019c65e8da109de13b46d38da50b3215325c2cec511a92e0e1fe8e8e97030e2455a4b7d924a2d8c4954945a1da25125bdc331066a2444161819496eb0dfc5a8477390ba139c3b94b738d1a414a5b8c03d007e198c9da85d30dba18724ccc9991ca52db6383801305864d8a5b1c6e122792d561cf82bd06da2d8a55ac01305862ad25a8c2110cd2475a58dd26b09223c9224fc0dd093d29d62128f9683db09dc0f6933e893f109c24f84ce8f0f449c3c39210905b0e641c88a7485ef402c00982f68bdb2c6c4fc434d939220b44e18b55139e17b44e586e90ce60d344e385f90ea221fc4148ee7137d0d365a889c1069a26f438185f116aa273c2f689cb0026268c3628335229917b636d89cd105a270c5aa89cf0dba27144df85ed10d637dc5a889c1069a26f45b689c71da6410c4c54b51905a270c5a8851f137d2d465aa89cf0de20d344de86c513924eac43f887d10521d845b889cb168e1c344e285f9138e1a1c5a84b71905a270c36d86dd139a26fc2f689c496a320b44e18b55139e1bc435786e1139a26fc385887110fe3f4c897434d905a270c362834d16e2272c36d89cd137e2d444e44b71869a2d544e7801313461ba4552887f105237fa5b6cb55139e20b44e186db0dba27344df89c51dda1ecc2f6434d905a270c5aa89cf16da272c36d86dd139a26fc4e285ed10d637dc1a68ed096db20b41a789be96ab2d544e44b5783023fb25aac82d13861b143588b5513961b6c36e89cd137e271432785ed10e620e42c089bd096e19d40bc9357252626ec4c593db12e12d565aa858113792d564df801313460cd441689c30d8a0d3c5aa89c50dc22d444e64b558c9a17fc999910a96a315849c5482d96a2245c41689c91396273400989a306e61ba436286b5075e09b4339864f0bf221c47e689c710520e341cb9307131520b65a889cb122e1ba400989a3066a1b1437089c516aa20b43874b5590ba37dc2b9908b13792d464e4801313461b6c4e6826d10d637dc35a86af122e2c8477693ab071a0e5c4e389c11dc6262a48bc575139d20b62ff89c88e53195c41645fb829617222e1c4350b850ffe1e683fe87cb1ddc3c08b5501350f7e8379246814f104c41e4079882e20f203bcc0b1932302c2d985b724ae01dc05381dd0e5201e41ef8077014e078c3948313061a01e41f28bd102ce2e7a1f2d1db12350f7e1ef8bd91742057c5d8816502ce2e141828bde87bf0c4c5ec8313179a2d9c5ee83b1061e2f7a053c07703aa1ca403c86450b6618dc2dc80a7184606ec1778c0116da09741d88c05061e2ea467c816517120c1606d8ec0814f01e45e6830d062630140b38ba880ef1ca403c8077014e053486b8bb902be43c45d340a780ee0f9460787290bf601e460580a71c6a30540698c251c9616cc2db91d9172e00cc877876b0ef21e041f9845108fe2dc45bd4077860a302c03b85b30b6e0fcc60580a71c6a01e42c7813f08fe0f7c5bc46018ed61ddc9234305981616cc2db8b731816029c71a8079122e029c6058e351c961ca403b83e516a217ec03c813f06622dd45be830516fe1dac02b87771006491c3008b9323922ed2300ce3517020bd40a691bb16ae435c0368073097e12445d78b830d262ecc15c8dfd056e088c5d882630c012e062478b95171a12fc248869317023e245c84b7da396302a5bac0a7181638d4725872907ca17ec03c813f0b6616dc019876b0eee1e045b891c116fd2dc63948c0b0d6e1ac404d8009021e0b548dd872323412d462fd8079027e0cc46058e35007e16cc2db91bb07e6017c23f91c5060a1dac02b8777100612f46068b79248e2edc04d926b1c922e1c27e8b5117490c16019803500620c145b845fb97c20c4c2fd491781822f1c8e2808324a501de60585b3122e01e460580a71c6a306c06991bd027e392c2d985b71822011c5b68b7d0062) (ReplayFast.packedGroup 6 0x35bc42282df0ec217aa473c20f11191f1610587c491cb3b7c471c7b3164520964ad89350dba136a386c5e10c1918be71c8df715a1187e44088391e4d0b664798b6311d5083e16c8f4b041d136e01e803f0cc6175a107ca671112187c10784db117e15743178331104a2e1431588e5110221f479d88390ec21c32412cb850ce6084401c803d0cd22dd45a8825b06c60a5441288e19e161d5a412c393113118be5c2862f10861cfe6fb862a8c5f19345c2867305b21bec10888a9007200f431789110cf2243c14a895704b619ac49c8e91104a37dc47886f10ae22542386c64d042222a45c28039007a244433c8ba10e7d18be10882d9170a00e401e866904b63c8414a85f10cf1187e107855d09b63f9430f886b1bee22a45c28eed0c5e258487685f1149e3bcc49a462f970a18ae1cc8b208c3f136c533820f0aba3f944358df7170a018403282b911de3bb459088ed0726246446f420f89b6299c107862f0e1a18ac47785f30c3d18ae26d820f14ce00e401f88e30c562382471c20f09b622a401f83e10aca374a470c62f0e1a24d42f98bb28c5f1c3432a88a90daa2e14527862f06e61ce4439886b107237dc47088e30cd643b4776893291c300e401f88e08e1b195445486d50b762e1401c803f0be2293c31783730e7221cc43588391bee1c34470c8e1090212c479388ee8e1b17c45c2806500ce084430c88e30cd624d4339870c91c708445c28039007a00fc12d82950cf2139449a46798ce61a5a317c039007e2374486862b8cd61396223848a841f299c16c862b09ca136c4548b85041e25a433990ed0be218bc44091568c5f193401c803f1e7620e47488695262a24e2107c2d909ce18bc2f884e514ce22a426d86d505b22e140308065057223bc32689190cf2237c474839325222c8410788e08cf322a45c2891911be0e4c1b282bd16421b8c44088e710723b4c82b88e28c5f43b4272ca6709b616ec16c806500ce186427288ed09ce2592272ca6705b21394315c8dd123a139e334933889cb25142728365113113964a28b850dde22a426d86d5007619e44b4892b0c9a17cc1c982bd0c5618bc3f385bf09ce13946664679970a19e453384db115200e401e803f1dda220479d8839117e19342f98e910d2a1a5c258829509022e24470494584362e1433c86ef09b622a401c803f07463bb44408f3b106a20e44a289690c9a17cc75b86970d2a3a440e18295096224e4812828a928b2e1403280611dda220441a83a320d2086c1a486ef14ce136c5ba894505724c4c75b4a678cda136c48ac1a5122a22fa48cc21b0746447a48ac22300c200f403282a30572358a336c06300c2019403391b289b722a416c8b85007a00fc26d891516c61b742ea894d123a24642f888dd0da219cc6a944db89b622d445486d905b22e1401e803f16c61b742ea85d70c1e253432588ed11e6299c37783732309136e16c8b85007a00fc26d866d108637dc45a8b630dba175430789650dde23c2336c4db0cda22d24b1cd8d08b23132336c2d9170a00f401f8b630dba17544b485f112b1136e16c803d007e38744398835107219b436e85d70cc6136a336ce1d10d637dc4398839170a256c4ac85f1174d136e39a822311520b645c2803d007e19b426d86dd0baa15942f889591269136e31d86350e6a088c16c8b8500c200f401f8065057219b436e85d50c1e17c44ac8a9312c20e347aa84da92b319cc3d1494d807a00fc5c649118be217cc5d2490f807200f434a869709760a545c5893891e32e143a8867312d1239616c8f4b123a0d8c708836512551dce37d90ed0316074439090d906551c36487875687f3010c5ac42d985b2088c5c283f911e21b1c3748061007600fc0328fd710e221ac4148df715aa3bb48338bbf0be21c3c38683b316f6147415c930085b30fe44788b8505b21dcc1d785f10bf2187a3b9c2d911dd187e87688ec85b323941fc88f100ca019c48882d90cd6199449a895b0c3e293c2fa8bbe85b324445c283f90422239447886c70dd21cc4032806723ae0d8c16c895b0c3e3da44358df721da3bb44b042d980c600ec01e803f00ca174c80185f1068e246419a8cbd0e1e2fe46d08d6505b21dca488c211170a0fe447886730c9e24448eb836322b524464728b8507f223c4363806500ce199430f8a69170a0fe44788959075d239647883f9170a00f401f88e5128e0ebc2f885ff26fe250a478ca33170a0fe44a486d1122223c47eb886b1bee19cc6a985f121da3bb44b1491187f225243688039007a0844519864f1222208c39c893706c6466a488c3f91466193c5c28673042221cc43588391bee3bb45908963121f0e3477c43f987f225345da83f9122225344878b7511c2247c4a6490f929a2d8c1fc8911170e2ee444c8b8509c6243c4a14bb996c62e1401c803d122a237448682110cd6096c5ba8919052a2c0c4854b87929a2d8c4888ab506fa0e0446f8bc711d5253648883f9170a00e401e803f12d624e44798211233619ac12d8969052a253448e900306f6257c4958b03872644fa4a6c96b129a018c03282d5066a0d1c5c34911970a24444b5894d04462c0c49584e317022472581cb85122225ac4a6803f1606247416283a3032a0cc45e48bb9073236fa5e4c03b073233125dcc6e90d9613b47f34b039222088c16a8b0292230fe45dd88c500ca)) (q (ReplayFast.packedGroup 6 0x43401d803d053e323465c8d6105ba4b547a641d380320e34107806100ca0adc39b866d021a00e401e8969126a23dc4ad86551ea623bc48e866b04b6249c4a982bd0aba1d7a00dc20f0e6e005c336810d1212241447d88f90da619d46a988db123a0e1c486401985b20054030820f002e02ec336810d0036019c77f84070032242448288fb0da619d465188e90922376a00cc89d0032019410782d91dfe074c2e98061056e005400b80bb11620a7c6468d8704ca35c2458c20f00c2019415b873705b219b401c803d126a256c5198f530dea23bc3ae866b1e81227600c8065041e0b6477f81d30ba600540308017017622c444e8ca2916319b4086820f1212240c6b689008ba700f401f85d525ba174a454c6350eb922766e682651af11d7e369836d16991cde1078061007200fc032875f0e6e0adc4b14737802e1cdc49e820f053e23ea3afc0170e6e24f410788fb053e01841078065056e005c030806708a2133c6c84737913a083c48286750cda043448486d3096a1cdc94988da8e6f083c44e8905096a19d408689090cb610f40308067002e114426782d90cda006401e80650ebe1cdc43987f91072124c34a83f70be222a42f481d31206176c6ae475f807e373a39bc65b0da61ce439b845d0ebd22a6107803d007e17c42de938e913b22fc0308067002e114426784b5041e018403282b7053e36423afc03b007200f461c82df188d1aae14c92e88d171b4c5914017802e0b621eec03d007e2ba200bc8bf07ba005a0c6c16902e2338a00bc0170af60434107806100ca0adc031875f12ad005e336820f003201941b9868b0dea15ec44e864f04da21cc43b88390fb606341e083c50662060447f92ab24ea248c2f886ab002e17a40e9418d8cda227413688770fb615ec1b9820f00c2019415b8063007600f40c688a9030232ac69782dd079122a6107839511fd2276345857b0cda0dcc369820f120a25544548395113922a64aa820f00c2019415b866d00c600ec01e818d030232ac16e8d2e913b0f0464a87d51f062092345c66d041e018403282b700c60d1c345889986ee28ca345c06500c60d1c336820f00c20adc3458377120d1a2e336826d10d638e442c93730d1619b419a905312511d7e0c6875e8eeb0e1c9a0401780c6005c1d282cb24de0ca2355c701074a3cf2202d163034a38e471f410d841e018403282b7041e101457a810d007200f4319cd85189a08c46b14405821a00e401e825711110436086840506fa226230dc20f15ea0a7c46d410d923e043416c440585b218cc35584050c36247c086c5810219186e0338b6300ca186c03183470e6a2df4494890b138e0cd43ba48938e8a19a41c142378c9a08da202c2d90afe0b643198b630036019c2c084051f7d1dd62fa8da88d5701940318633068e0b6410780190e02414c16583a50d0a45f2319c2d90c662b4c31982d9074a0064032820f03a60b6437a86db16c6019c3ae86190c7a1c8c91382cb065d18ce16c8fc10b022264086c733021a2d8c107888d116a22c445086331139136e009916c85b300bc46a410d805e15d446a402f821a2d8c45a88e7117e0a7c107806100ca0adc01e803f1152082c1cb8681005e4d041b187531086193426d402f91ce22a445f829f0eea083c0308065056e00bc01e803f1e96224c16c88dd0c9a2ba435548a98eea3d2c107806100ca0adc086803d11523aec44c48a99112224e0868b631126245445a488795ea2ba23bac8bf11ce23148f78bbb0219136e574932287bb0a7c4734377866a35fa1b7c03d007e4ed42ea864b26090ace15e8ab2840f1b6c3a3410d919a00be10788bf0ce622a4490836f123a23b447e84db11ea083c46d8e1d10e620e43d38f3b06ee221c03080650566193c01d8039005e00f41518d53252625142f88207040623dc48081a51c1a311465883dd249204343ba44db923a083c46d80131e96136c48389010bfe354a476c36f059622fc454892111da2ad40ca8363066217ac43b8397053e3d5a47bc03d007e4dda476c8bf0ce623b414c88a91242410c3278039007e220443e88390ec21a6c59184b10aba1202476c8bf11520dbc48e88dd20863ebc43e436f917e193c1b788ed11ee2262486c66b0c9e00e401e803f04ae4d1414a848b090e15742589295164523b61b788ed0cd923de1b687c486df0dbc4548921117e19cc107803f11ee236c4868901129a400c48388f50dd22d52486c20f11fa22a449088bf121a23d47a58a69120d243610788f7117e49dc4358e39057a0db4454836f11b619ac0308039007a01941cc834b03fe24321b7c8bf0c9e19cc107892b11ee0dbc1028f5f0c7d2516107803d007e1a5c7bb85f126ee2402495c8a9124222fc3278673007a00fc524829911da242c5d887a910e6249441c8663260a174a490c6c50da21b3c26d8942923b083c0308039007a01943358215121b0adc12d48a9923a0e5c4548945121a248445f864f0ce624dc37485191f9a21f41b1892b176d251645f882310d624ce6fb8b2092431b1c3688948921b22fc7a58921121a24ac43e8b2092573ebc45f4921924221f43b088231151248659088be923b22fc10788f911fa2446411890f8e7e21aa478c3690f8923b645f864f0ce6083c7a58ab506c61f1449089290da23d7c3748fcc8f8b0e743e248e98c9e00ec01e869519a2) (q (ReplayFast.packedGroup 6 0x2af601f8ac115b100fe01f8abf096e2af2575cd1b1a4e1a4c6964ae98de240a2569d13b21e242c47388ab295a30b1c0dd4a9989b22a62562c013067a1c921a5c2bd06ca0d2a436c59510da1cf255ac6db1e892ace161833d06052aae3658af09527398c413914088a719cc10282a307260d9c90987a1217a210c2294a858db20af43714a818d12086c1d181d120d223b4775808b052529e637a8eff167a1c92536c071201107f60fb81fd0605197e32f8e9e91c7238c9d54a6987263a8470c906c845b08b48ea4a6783f207d412b4a4981b247e24b5c0cf248d22261b6888892d33a9c0cb4965a5e622022c1c5830255258e9248459220d25862d986dd0d85257e33292b292b70b0c17f49578a1a48e24aac1f305fd254e37b860f0dba1c923d0c2050ce60a8c3d08e0692a3082c1b48677053e193c13487cb10e6409c4a6c6a10bd52526327873d128f21cc43588770f5e38e43ed839a928b00c401a8037006632d461a847f1965250e0188035054608ca49fc08502b924f621684ce91f312d447c493b8a3a40f249cc6fb067a0b0c0db832b21e20c0a49bc7f31d6a3ac249ac5cb1a6107be3c28006802b00540f74931802a2c9a497c01514f1113e00a844e87d700541f5492d802a2d72495c0151a5124a600a918e924f00549844925802a391a491c0151db5248600a8f1a923f0054950491d802a339a110c0150441245600a8dfa812b005404a4341802a0d02486c0151e61212e00a884a9217005478142d3802a0b4a484c0151d79241e00a8eb2920b005472d402d802a00b203ac01500e9240e628822d1acd24061a8838691ff2a042f548fd9e6605c40b48cee91f704d427e849117f923e632d8b4e91ef1be499a42c1806a0b02053c047014d0f9606583e487df011c1f743d78e0a0f5a389c36d0e25119e39784668caf195c9ce41978c9a065a112c6c9044917260a285c8862319fc18844f38d9613ca1fdc56107f5228636488a0800f04bc00348f581e23d1a130c0dd04c10ffe20883fe91e70dd458b48ef81b6426a476c3a3175123ae0eb926691d319cc54248e78026401a46fc0131fdd0bfe00982fe8603004c18046af80264372175c6b10d661abc175414d829a053c395439b87364e3246ec0132319236e009915285830af416048d5802642ca466c6eb20592316065923485c30af417047bf8d9a1efa45fc6531d7122d636492f091631ba497648a18dd24bba44ec65126d1005e00a843703f63c8a003c0ef021d000e22c80070ef2026c001800d002d2266900835a860f004c18340a781a6029a446cd43076a366a444c7611c2e0af489b86290695221e1bf876e85431bc41504851a07a41fc1be92331f2520de1be8e108e9b1b6c3a6482595be1ecc9d5478783261e1a3fbc4ad09521922181c01306051ea60a3920121a91dd674284ad25351d7e77e884c8e6f005492246018062180238cca27147a28d48f7899e8cdb0dcc1ba896e87cf0f3420883e68c3700c406787708ba70cd408a4579829e046c009910d085e1524928871924d20f541754441a57602a4127808687bb03fc41b43b380da01ac30e43778bba1fdc2494325864a40fc194436f802a185c67342f7830241e459042d98d8e1b4c55542bb806600c4619425d829e0bda107c64d0dda149c83e41958dda149c716410d8cea20e43fc84b515d502ee51e8563143d019e3298201053208d2032c0651a960ecc69e4065877e4baa031c66b042e028c12d4061806a41d201fc4bb096a2b1201ec35101fe0cba01dc25704ba066c0de4039802a01d478481fb0e4900be00a80e919ce3c24392401b865221441954019802a012c79a4017806e116420c8fb6802b083c44688bf0036005c55a83631e9600640098b9f005e005401f88df124e24a48019215124a1104439401b853e0e3c00c83690416005c0098b9f00363da439c86a10da2409c3e58839128e250c33b836e805f088c00a8017021a2e0200dc01710d621dc71c87db06960f0415d83310329005601788d5074a00e42bd8015041e018405b801b002e004c01d803d1c660dec7a1806300ca019c8d888a1072a4a2201cc01700c2018c009803b007a38cc0c2820f06f63d0c01c888917222c7200dc017002600ec01e8e3306f6083c57a861b11dd006608688cc802f04341078061002a00f4032866d002e02ec39b82b7003217c400d890912d224fc49c88f70ba60a7c4af88f3034a02cc642401b803217c4107806100ca0adc39b82d9002e19b4031803d007e019c00d88f9126a24b414f826d0c9e21cc41c9357096e24bc1bb89310baa1b742bc8347126e152453643778e6e006c49a820f11f20a7c00c806100ca0adc1ee401b803217c4107806100ca0adc01e803f11ee174c00d88ef11b623ac14f8ae8803700642f888f7041e018403282b7007a00fc00d88871201006e00c85f111ee19b400d82990402005c13688730f521ebc9c2893a8037174c00c85f111ee083c0308065056e19b4086803d12b62bd41c58d5e8033083c0308065056e1cdc33680630036006449a85d311de3d4c57a8825068e226200cc01b0032083c0308065056e1cdc336810d00c6019c14f81d31272174c4798f5312be2dc4307834706ee25aa2e9c20f00c2019415b810d123a1dd20e9d3e704d900660e98019071a083c0308065056e005400b80bb0cda) (ReplayFast.packedGroup 6 0x44a22aacb9909ab316463c816519c1023e2ba8581011d02be21984d4811f38ec88080af0aa2023c2b7848d85720adc227c68d206d08b614f928c811f44042658285015e38ec2b786db0e8608f411680bd011e02e2142c5b50b662ce45b4423da41e052431e9231086e2da2116cabb083a132c0c1cc4b18b22eda047c68d050a023a057ce3b22021bd40578b7d1c76440456182b9056e092c122824d047a3b1c346892b1e9e11342aa844e815f2aec7748bf10db64ce431e86390ab61b0426e923d267218d420e8fb30cd2132c88080af086e1c842468e7106063152057d3390cd238ec0578b8b18021bd431a875d0db63ecc3e08c3f15d63c842f48de102aa2dec2a282d505de103c634822d180e079c6648c571616060c5aa4c69989a32ec5c08d8a97e32aec7748c690e421c6c31e8bf098db0efc0d34bf18996107410e8bf098d32aec630c4cb187e3dbc20e8de118bf06049394bd3808a2f4c6268d8d1afe346c0ed8ba898b305840af8c6a969b2d3462c816102be318a62ccc7b02d6338a01cc0db007131568288382989733ac640816b1a2531161c5838923be237c16285b51889311e10e8d9091fb23f468d4c4596d207f430c4c41a0a20e1a61fcd5b1a7130e60db8ab2986f3514675816d1a2530d616a8384986717cc4bf4c2b9932406a612cc9909051126240802508924a02611d0ed04a5120e31b86430905306e31b864309152b465688300983319b44c28371136d2b4656882fc982b0b0c18041098d7e1af4084491f923e0c021e9c42f07a52fde0398bf6981b01b4034854897ef01bc2a443d5885e0f54934408784860954324808704a2111412e8c0d070d1c4e327871297eb0934744463d829230520d7c6350c8218f40d7825a80c71b0c1208063123d24561c389151cd12bd60fd8af497b728e44e5836d136912be8d184ae965b2fdc5fa43ad97b634ec6a283ad1a81097e31b864504bd2c165768b2d15da12d45824c1582561c0489240a9a4e202a2608c63920292a6e31a8a9a979b2e544e34b0f8bfe17e45874133979a04ca20ecad915e212dc4e84253883a467a120c24104a5303e335848881d703ac9174c0d923e0c0a577caef14352f6e5ed8d9d07623662605c64f22ee30125bbc13716ed301636985ea97f309141584bd3806600dc0188c36833b49540ce8bf897172f4c5c54bdb876a0eec6d5413397b632940998cac9803011c0218d0297a703445e94b8b97a603540668c40971314242f7490797162e22192c70106490426084890697ef2fdc6cc83bd1af92fd669b8d3b077235025c9c04317e92e265c98b8918da05c46694bff84e60ac25e6c13717992fe62dc86c297ef0eec1df8d8297eb011c0228cf097e334dc68c815f19e92fb66478d1b02d633da5f5d05b1a352f9e69c8c8f02ca33da47ecd3902be33da301c8fd192e352c0b28d008007116492480030ef2180c3ee83e897c3337c0b38d2297bf033c0698c4290a7214c50d4bdd8c7a1d724b1c41912c52f6e09c8137025e33925eccbf10d852f5662b8ecf19392bd60248af497172e245c5816902ce317a5e9cbd30196034c6254bd3987e033c69b4ac58df62b125e8cc9d02ca34125e6c13d0262329a5e4c04901ae01d25e3cdcb0b1a3712429c5f910a52efe0f981f906052eee2c68d9094ff3da436790a4947f0a8c14f8a3e851b0a541468df494f7349c6aa815f1a090a361de9088843b368c1df8d54811f0874047828c94ef29dc53f8a7a832306440e24bb9809e109403a4bb798ee059466e422d98b6334473387850ef608b46b7412581de04925dacd0b02ca328a03cc04700f12ece33286dd1c5d2ec60a9924a975310647944ba788320f344b14ba58c6e190c24340ab848e02aa5d0cd7503b235fa5cfd0f907cd2e460f4939e95df28cc25d84b715dd118604b8460971b42344d1836712dd2e2e66d8d1102ca31d25c4cb8902de058c0b68c6097132e4c0b0815f18d12e1e1408fe2970b06044d640099e5e13b4004800f12c52e06277845d13a52df636d87450cd20ae25bac57503112dc65b88b7518b2115c62a4b7b874a0e0a5bac45908b6374a5b8cdcf18ae11746f04b63991e12446c7490383c207946b146338832000a115c6330456240a406c67b10192d7621684d494830a8c520445f8ca220e43f7845f1f1a1a525acc0130b6a1c1486f493186fe3ab2356c15101ce1cda29ac2110b66199432441af80261ab20d6c13509fa14d2089c0491261026609980ef05b6044a005c0070f0a1dec3ca81af035a014c00580988003115c20c80cf097a1ffc3fe87dd0eee000491544af8c8618f42574b558066436a5a8c0d923f612ac7cd458381d210d4267432f8332178c02684310b9639c411d890924490c9e27e80ef1e590a4e0a98544807b384483482cb04360ea4380868d064e0cbc1458293007a051c06d85831f0d2d3e366833526350a8615e83650da60a82280cf07078604c409f8500969b31bc686816519a91e960d28f770f4a40d259ec51f09a24eaa27ac55d09e92c9e2af8de0962f107c29b4af581b601d254bc5cb22cd195e317881b0b25101602681f100e90dae1b58404898b12d432b44c3898a130c03a475981661d6253fca97096a29fa578c4bb096627ba56cca1913ae12d44f44ac18daa170255fc6f70c3116f602180ef1f2108c611885bd12f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2caa0dac613036909a633b8268805f10cc017467b8746249a31cc6eb11b90be60a782f886ef19ec1bb460181961802282c0cf16350f4e3388ad682b7056c4944285966a12d458641af994235640b08d2a831b322c0c68c6302ce31ea057c9bf138615844e640638afa06bc390806316d20a1438f86f909b24d8c1e98189015e43041c240af8e4202bc173871f16d20c9481786c089cb2aec6e240af888e31d460780ae87a70c2c47b4285835e1c7c37c8a63267218e49b191a705ce1b020d7c6f9035e48cc774825c835f06bc7ac80630df21414286857d2182155427290c900d60a141e944e59eb230941e9c3d30e360e121e9c6c3020e11c20d7c57d035e018c0c4841d188d0c962ad83d3064906be03186f90a7613649d886670cd63112031c53b035e2e040318013070e0e2c10a86dd0a7615f426984cb0cd6096c90484e480c714ec03181af8afa440a031c57d09962c445c086f90a76134c02c806326c6111c8d3406387121b0426c8447089a06bc0314b818e5a2cc62be84ca905b0e544164b1387224d3210ec5ed0b1a08745dd4a638d62298a588cc9918352c3e07384d2876b01941da8d8895a303745984a77853e29da222cdd5088a36321efc0cf07bd08f67d9842f047a4eea413cb5517022eda2e0c8270b81191e5878646956b430484a923b242e110c5a54a799d463a9c33c428b8c6a18ec1454a438c9e456a156c29f0546290a155c2ad055601d249fc48304b924560f981c0836b06d44af4909a26a1a6a480cc3312f9070656881c091ab310c22e8d4c912709b47d28dfe8c8f2c4c588448b9786445a0cfc48b0c8e067c484430384a20c0c480486f819203546474715819a033c6c846c191260e1a320c64f0ca2278231ec5a5099517a65b88da3199237846eb8dcf02724462297cbd3077e0a946308c4e81533d4484b4087815248cc04344498a5e350a054c575015110fe67b81671b110f666218d5908b63552054c0a90a850e1661f8bb517ce1a4c36040a98aea02a21abc2831f310b360aa854484b303140658c30815302a471d8581166102be1a98bd08153021c1668e3b24f20b3404386f5015e1c6c21b854512ba041c71d910101521d6c997893e8153154c042871b0e421bd43ae8a790aae156431a86410d1a2584749847104b2172c05442cd8dea02bc38d8087086e15144ae81070e42487c2ab85530e2a0b341ab8385089205721c2c087015e10dc90f8e3b052621ba192c5e916e2274c1fd89d6859b3bfc21f8324815f021c2a98e3b070a111c04380af010a062437a921f184a155c2c090c1059a1b74301875b07b20214054933d18110f6697b9278859b2b0c3928107059a055401683d90a8911c6042835302b90e16043863d015f062437a8087122a111c23880af156a154c71d9101088e021c2448481181e198c21783f105721514015933d187e055446a81bf1ede2e143368f66815f154c1a88489181e30943338557070a004c0574bd185ce0e1248ac189010e487c71d886f8b023e1c389c41d0d832f446aa463d9c7643222f4c41d1bc111c63ae855321f911163498dce847b12043338fb3091211141f8408fa3ea25c41ba89cc810f15d404384330a8a05542a18e3b2202023c238823d20d511c60438e3b1662128c86784330a8a05541498329969a31b45cc40879d8a021a11ecb5327b60ae2043ce3b1ee6150c37a9101056e021c928871f17ba3102043c543011e3f042f490950a861bd48808e3b056e0a1412e8f731586023c194875b047a157423881ff1fbe08540438f930d820e3431e912b187e3dbc5c2871306991b0671d8f730aa908f604791011c760adc7b98e2b0d6608f42aa43298bd2150c8808e3b056e0a14194854f0dea1d743208eff20a2136c1928387241e18f401380210dba06f443743299c76440415b85430dea023c71586b30d8208f419445e98a86023c7e08543220238ec15b82851ee6023c2c08447017a31bc3ad8c750a9e136c48a85551bea483c62585e898eb38ac24093b109ba10bc7ff4c6fa202150c37a8eff0eba4094217854502920c92596cb2d1b2d0ed669c83b51afd31866d08ba91a392f4e5e98d72812b1ac435f86bd0129245648a838a8213012489180830211312e1468c4a965b35cc2ed8d8e95771a4c6e6448d8db64132057c3090e49023e2ba8abb011e150c8808e3b0dea02bc596856f0b02154472286db0e8e123411e86350eba155462080b9017a0a0c012923d19212cb62c0841d011e38ec8808abb2212150c62d8e3b015e31843908b2c98d31d6c3244c5b8db61d2255dc5a11575316625a89f284f709ec7424c55851a37d469c8c4b877635fa5eec63d061e2f72620cc3f15d6057c53d88fd0d26342a600c1f51f952fc65c58d1719de05b46a54bb7989a316c3498c56864b3b141924b8b971634940b38ce09717058c7dd4b5596aa32ea52dc4a914b5023e04785750a852d56668869319910bc60b08c96811f023c37a8b8b16aa2edc37a825d16a60bc46204b8b829e166470485451f4e15ba5aacb550b3e2e2a5dbd3390c6e09725c5c58109952dee1208fca96ab023c5aa857b0b4248e437a814f023e046417c8b7b00422dbc5bec0b90aa92d5604786f516a92dee00982f10e492d56880828504b92c2e6f08d950d2637a2495cd95197613bc6c647c184964c922f4cc3f1796) (ReplayFast.packedGroup 6 0x24d64468db092370b2c8c344e589ca362247ac033200a23d248ac1db03ca35ca489c2590186320a0cdc19b0d5d08e621582390809236e038806909a51e2e3c58c368e371c6c68a8d4702da33b2429c6fb0b8d0986130802524c520ae07491108e2f1c7438b86c2904f04ec087481d8156091c01192c082df345c641816f1a950ec64b38d85076236223c5c78b02c6057c67e478b9a42059c66e478782c2057c633471b99fe2f82389c5ff11b51aa639587270dba35a21f9c3f507e601cc90346a789de332a32ec51f141d187e30f8a008caf091c48a46478a56187e29389f68c33038c95d8fdf21d10a1e20e82868c27193c32989848bdf111c22584ca8bd31a3c29a45d7936628d41b689c88a17187c59044d58a1613542c4858b1a8901f603f807d107d171e00990de8b5719c4549452f8dd214ac40e450b89aa37042c68d4689ab371c6e1858f1a9113363639048895f1ba489c870e8803114c4bd43bba5ce26a21a9c2bd06ca1aa21a2c55f0a562eb21a1c3bb0762452438843298da217aa192c64f0ce61a9a181c30316290c6632e86a6815b0d140564213842600b2181caf91aae16246aa41b1836205d217cc36913850aee15d85610ac62bea15dcb190abe2d02143caf113b90a1603b845d08ae2de2140c6e907260af46d78dfe84ff0374269427d99ae31c40b28d0e849710cc26641f18d9a1b2c556417196be0f8458441338e42322201fc039143200fc0c48f6482270574483403f8afe00fa084c3a9227504160c08fd081d706041cc85610b26151c56440bd871e409a056c34300e900fe05686db156202b436d803f0072147450c8b6d03020d8c360855d0cae2722056c03906c614744ff8a19030228d42b08fe8807f28dc01cc03f007203aa031c91b159d00e605e803f00ee0f6c0318b6700722d4c4188ba4807316cc2da8c1f007207c45674039983e01dc1ed86b70b6616d4358853b0a7a00e478284af1bca2c1201fc57d0afe02b4284850b0a1a04cc05e8063052a0974084824d04960e041bf81051f664ce411e8fa1007e17a2084c063017a04cc056850d0a16185c089853b0db6465401c872d0e2502b6099874300c620ac28685530aa202b41bf8bf502e2241c13e83aa815b0ac45ff8109120d00fe57780ad007e2c0c58242719ef609ca01cc049007104ce2be813283e3214c25d86468267018c26c81330496465405e850d03e215bc1928f890e2507c6125824d088e4ec45fa85530aaa05c613f8e848267018c1c5838902261be446f41138c2e48a477a854c815b02b414284b715e50426138827d0c9102f603184330afa244a031c063017a2da42d985b50b5630bc8f28bca81d716cc2da8253159d02f6031843712ba2dbc5fd40ad89760a12031c18900c5021604280ad02da05bc63540ad98f205c46704085992e34040b58d2480c7209c3c5843700c602148e892c502920422031c78b086e018c04291d1258a4d3c0378155029218740758555017a29ec47e8113097612d450d80ad163e019414f8ec905062a1a089c2bb0302286c0568af6817b10dc962806f0c3a05240aa934f24524744228866306060aec24385c7017a2e2a075c085157502f62368e7305022e1c05e8287185502861e684110801021603185530a1a02143c5872100c615bc59887430afa29ec47e855514ee154403282871c85021603185530a1a1e2c39080850a7a02840898328814302142be90f2810b1e2c38d853d0df210dc04280eb0a1a02843c58437010a186437c871b0e4214f447e85550a122f240328b010afa0c642f790250d12495c01280be810b14343c586f90e360be40998085021304242aa4085810a0d4a099c0630266154c2aa413380c61be43c5871b05f2028426a81f103ee1c8453d8509026632bc69e8d171a6634c458e878689ab022c1a9430388863dea140c3191d9104ce2ae81f7128a07c40358b8b026611f492b8025016e02e414087f682672e4c099852e81d70d4c04280ea8143143437c878b0e360c0c30984370a7a198c031847f0bae09446ec80a106a62f242aa43038a1a1e2c309853d00c624d4089855309aa0c0a49ac78b086e183c2be89350cc6184c228871b0e4214f437c80eb05762e2c2aa8b87088e15fc32482870d2124d637c82f881d70d4c04580ea86a7041c0ae835326c50aee09982bb1aaa34e46578d3d1886345c677896b03ca010c3bc8ba90f06353490889348f170624286878b104f154c031478b8f1630fc181c30317311e2e53f878b02be05941818c788f1733840b08c6b0607128c56840638a1a018a10ec4d91c55041611e848080c7041456b818900c6053c86b92c51881041656b8063020a08741814385a1c204963bf878b02490c0e0c48303258a0554623857d08390c0e0c48b0b187e317c7b7421d820a2b5c0c480631f6648a49dd934f088a2c2c41390c918810416031818915ae48a426c857d1c56111c7c3850b020a10dc1c24105831208742a68c4502aa303c08283030c0508767d9914b269e3e84585821d187d2b5e0318abb8afa2cca2f4cd05199203bc2f44a7f8a1a310217bc39905ed298e3638eaa8c67033c31948ff8ce623fa2bccc990af1141620985049253033c75f49278caa29fa0d6c4150359114e3288452891704bc88d447181be122a082c10508e10496097812491ef1c8492c48dd8df2)) (q (ReplayFast.packedGroup 6 0x161c2ba85710ae60ef438485f108661574250903d098b072420485d709062c4c59044a18a9e154c2ae8fdd14d6121c5e28a3c890f1024315848390fa1d841ea843796461a2c36889a8886733046dc8d1f237236ca204c6730cfe27ba1ded03d06c60e1c1c580090aa629ac10a854f0aba0ef435d8360877b00242f88a83071a00241a4906908aa10244c586c5076628f41de8a04881f21f43b0873b07ab0f544f042a1931626244c982a1133d102e7e789be881310244c643d594060f5451a440993c227740e989a487ab1944440887d10721d8434a882318b10ef6368865b149e28a45748a088767410c47f888113e6289c50187ef098905be1c6816e86d710841d9433f86ca2c2a193c68115ad0bd66f6840a80c71ae403142cd8b461282103c5e5040d0a061b28280805f19dc01742bb86ce1e820f8c6c703e1092e2cf824a850b1acc1ea40038832000a12fc65906d508c6162892e833b00cc5d4413386d2252204ac1370ba501de06488fa80c7137c33d402f871e3a2a00ac457097d00260318015005e16840044015802a3df2017c1890011005635b86b10e4e2d04004c009002a2d82004c645002a1afc004802f24660d7c17a86370d621d1c390807707b616cc6018de505dd00be19e80150c6e002401781f902aa01dc1ed8643216a02540999199090610cc0ce91b2826700bc85a801500121c840999325046104ce0178015216a04cc12f423180ee16cc6018c2f16fe08c45eb419d98062e6c16f8bd6812b025401780150c6e01dc1ed86430266121c8ee8e0e826700bc00490b5002a07e43908e931c2218dc358874700ee0f6c2d98c0317362f5c6f28aa705be2ae204ac0150c6e1ac400487470b3215ba017c01517961ac435b86bd0d7e300c1de8bd8802b00540178409001100be04a8015001201dc1ed86b70d6200bc6128c1b0b8620c4392402f802a0254004803f0d6e18dc358933902662b0c142872502aa00bc0ce4285802a04cc31b9339012a170c0cec33f0f8230b41fd828513a504ce00a8009012a14fc03b85b30b6a3c146168c2f064e2e6a04ac009012a10cc0ce803f0d6e1ac409982cd0e4904ce0998008812b18dc207801500ee0f6c241819d26722da461682bb012a2cfa207c19d001200fc21b895d0a8910269198ee8833b00242cf819c864f13bc810419d802a002429f807707b6120c5b380770b6605c64ff8a2307c2277200ac009007e1adc3588015029e38241938170807f14e401f41718a8a10dc392409580ee16cc0b84015802a2d4c644801580121adc2da85b70d6205543908095081e16942198015007e10240ce802f117622cc0c08bc0833b4a8c390819d0c8a18dc12d807707b616cc59e440f812a0024390819d00ee0f6c32185b30c6e16d42dc85b7064e00fc2078409151a28845118be516d24c646fe92a9255e121c5768c1e951b01dc7a48bd6812b002404a85a5007e10cc166440f8e4206745464095864e16d42db8009007e1024390819d00ee0f6c2d9840f106202545f28de514412a3603b83db0b66379450a440f80121c8403b83db0b662da450c8a2303022e8a193c5990013002465b42ef944e0da44e24009a3d600220cec07707b61adc35e85b30d6207d4177819c80130c9c004433f80ee16cc54689f8801346bc004807707b60cfc4fc40098d6e1ac43938009064f1adc2d985b50d621c8c78e8f9e80131adc358872716be161c0048f7d0b6616d42078f17064e3e7a207c7090b0e01dc5de8c28812b1adc0268dfd06260252004c0771852106c38480771852307c5cd800916fd0c9e770840f0e1201dc1ed8c29067e304c5cd832717552dbe785875496cf46dc5b44b5fa07a434a5a0c15116de061259ecde517d225f259ac02702312cce1cc84cc9663128c2654915922a2e820b7c16f02d2058c63c4b2b843a161258fd1a907690d661ac8c68963b32a40b28c5c95372a6c12b8c111d3606f213ec27d163a31f40b58ce4963b05840af8c648b1336ec6dc85891b6d2c6e7138744961f059463944a189422c3a58cc02303712c5601c8086880f39ac20349138dd245bc38845e58df214e482042078df21b6c103803f0e4d14f66d48cd105ba35ba12cc2591226310a12ac141027232fa121c24304aa19221d9c693097d08e611c85e5076514ee29e853b00e92c36869811f20163de49b6401180222c32588c5431aad2c3610a866915363044324403b8cd600ea585c6e9066a0af41c98a5f1e312bce1cb8af31bf23f12584c6f317052c1625b8b3c9607428408e84df1c552c0637486c711c9170632685c0895f1b5c19a84ae95ff1bb42918e2c95f73a347584aa3a0d22a8a52bc29714ad2be67ec896095ef3f841588d8895e70e5c6f94af18d124e6a1a9c6530546256499585f115150926378839304920d4c43e46c18db61b0221dd15d0d36025c21d916095df4a5c9ab4ad784160e7485e40ad802602b2568c29f0ca209a2116c20b071e08b2056c0ad0e4d2b3e2f88ac495931ba47e2440b9cd6102a0e8c1d121612aee0db8afe92a30e3c4a84aad8d0e4c82549ca150d9e29c2543c2cb160d29fe9d193228e531b543944a778dee1a24086c65102191fae25a86a286a7135c1a9437787fa0dda360c6c118b51b6626b87ea86a71b641a946bb8d6a1aec710496786fe253a206c393081a1d5a4a2c7611739) (ReplayFast.packedGroup 6 0x4dd228cc7130a311b661b3855a8bdf2c846fc855a8b63385c3b0894d0179156e0c0934289ab16c437986d90fe510262d785ff10750b96433899513160b944cf8369081221ac431440993160b944cf8369105e18bc4d042e5931620bc4d0839310ce265417280130cb6264c3788755110a1f6c204898d0ad63d14875836312da06049a1899a881320bc4d08867132a0b9432d89930de2262c1c9875510fe201c161904b08120e0487589910aba135c6f88791132d102641789a1131613544b642e5905e2684172898b13122644271899d0db610244b683831e8a263426ac4531335102641789a113162644825839306ca0af43718993081215742b5898d105e26844338995131615f44c7862f10364f72204c82f1342262c4c884e3133a1b6c8258867132a0e4c1b282bd0dc6264c26c82e5129e15f401f8409081a06241d5815709aa17bc2ad482f90ce26542c0898f133612dc2bf8993010e20bc2658ddf10ce265428f8990905f15fc4c9882f133616044c78867132a15ac7e08fb3133a083c4cb482f8b02263c43389951336267c4c88b43105d219e8c1898b072245c41b488671326412c37893751335219e2c3917890a70cd44894831877a284c3768a3a842f21bc06790951899084e10b8212900b166408e47f78df6004c3a3913a8fd71aec39347c1853e290208ec56902391ea678585188f431bec586475987421d62173c6f900261c9c1738658823b166c08e435987ca2042004c00906b10d56004835484870024121471780121c5a0d8c0090361186600486188b8f00242e3477580122a523a3c00924851cf60048bf48e1f002452d46c380122dea120c0090481024600480908d7f002454c432f80120cba35ec00911311aee00487a88d6f00243ba444180121102358c0090fed1a2e0048ffa8477002411d467b8012435232dc00916d90976004825c8cb300249b14175801205d2324c0091cbd191600493da8c87002449146418012448231bc00926b1179600492f68baf002446f449b8012126a139c00904e5174e0048e74820f002408342e980120ba2184c0090611170e00492648b730024892435b80120d6a279c0092245136e00490fa899b002426d4455801243a207dc00901f511160048e80886f0024324440f80121b0a1d9c64f1e4d04762b3811c86870e5c54082e485b317c42dc411d8aea0472150c7511dda1bc4505411d8aba047415082d90ae60f6c58984090eae220443e87ef0ec20d0c1d989e113e6227451a43b3876644b21a1c9d313fe22744f242d9940a15cc4fa8a3d0da2278c1ed82d9099a2272150c5710542103c08e83db0aba0d0c5088a39086e280a1a1c573077a0f6c2ae8343088a27544ef843789e620148c8440f854204741ed8a0513c6103c2b88a12881f28ec3658a3d0aba219c27942a1854204721d9c64f0cb62772150c57107b615742a9854f0ae629ac2e182a113c228444f98afb11390a86004864105961bec81e845520d22c1c4b082a10d8a0e3420783b3086d170e535855d140a28f44f189f5113a1fbc439882289db2efc98544cd9d5e2c8a243c00910a5120e84589f0888b1b4432d88231faa11121a1c9d30686280221bc43713a911164f384378de229ca219c9c106da26aa19bc6eb066e17f4387435d819e2ff2138cec705c907c6742811f8012036c138411d823e04744ee81f105b315d451b41f193fe28d4519882310d637dc16c411d823a07c487885530ae60d721eac18304f61e2a1aec4451881047e0f8811d2742053408f42d98ae62a944f741f186ba07c42ae854f0aea0b645198a3713ba28d41a1c65b16650b6600485710aea171c5ac86e705b22ca42e142d98aea15c42b982d915aa0f5443e85f90ec2121c51742d993be28ec50789f10fd628b20f8c35d023a161c2ae85530aea15c42b9848305b228cc51b89dd146a29ac0f883bd162640aa16cc2d9070e0d0c0f885f908662c4c6628db11b7e3724276840a88670e341d590ed165228bc5e688fe86872f6c21942d98c820d24165906913162c1c1c682d903e2174c1de84cd086e280c50892ff0a460d0a2e9ca3d13c623e44fa44378a3223fc44089e113e620e49eb42d9941e28e451d86f105b240a21aec11d06b9103e21b886b1bee3b441b989a686bb161c2ae85750ae215cc1ae8a6b146e277451a89ff13922834368865b073e2ba21aed03d0aa60024395870906ba11143d4840f069a0e1c5ca8432888b155413d8bf0881f0c3c543435d987e11145aa8aeb188246e40b1830f1b91047608e85f10aba15d42b885c3081e0ef41ea411d86ba15cc81e855321e2047c08e806900422df21aec57106b91316754935a87ab19cc2b9875110fa0f543b0848796461b443638a00890715cc2e1840f077a10242418750881f28cc4ee8a3513fe266450643bd8dd22a7a1aec3bd0be215742a9854f0aea15cc2e184090ba60d745898757081e00240098c15061243545f8440f898a103a1aec0090a9e154c2ae8a6b090e004c47382c506120d722e9c5c3081215741b185d316260e241c38757200621f41ea87611dde1cf22e9c0090812153c2ae8a6b090e237c373875110fa25141ea45c3947628f450989e3133228122dcc1c30f2d16de5278a088b6b1b449ba45b380124902250c0091561103e250840e8b4b002422a44a189062aa451a43bd8aa6))) (q (q (ReplayFast.packedGroup 6 0x27e2ce8d94806f168c6c892d9197604bc0778101013e106401b80430b0e21bc25e931f0ffe1ff40ea87830fba122c1f483e305aa068c0068d63221e02fa080c48f250e323c2ce8d9501bb02e405fcc4d00ee393a05cd0d124d9027e228845901172adc626407f804a002c69c92d902422fb42bb8f0f056901b60058d38807712747e34025a1e233da011c1550b321c84962400b82f6008c47e8553030202fc6268025066205ec01188fd17ce02e467b92b11b2201b404582eb02ce010c21f812d1b2a116c01d8cbb01ba03bc005876d107a45d498f8e130ffe1e1427584f1091e12fc0038d931f3219d43b18371047a3b144708a3c8017008c67b812d02f623f421f8be70086022c1758025030202fc6ca803b197603bc62680dd06624ac46c8806d02ce2fcc5f781291b2e10c4005836306a20f0499e85590fb2040427583ed1b26439c244400b804610fc0bd8be7004a04a467b812d11fa010c04582eb030202fc01d8cbb01de31349588d9108b601b45f98bef1b0a002c03f878525b500ee62692b11b22116c03680f91cc221046b1803b1c264434115403b83ae040a005c1291b2e361465d80ef189a2fcc5f7803b021e1e1403f845108b204c46c68d63045610c41fa85bb001501fe3bd87e3013e12f425f809b045219d403f86de8263114422c90ab1b1900ee0ea803b1b2e04a60ee8103861a35ca01dcd8519760b7c6b182d511ee4c042e58a97007642aa080c45b07ca4b6c3fe8785097a12fc3bd86751252026c329807c81bb157465d817b00462f9c67b88fd25623644036812d1b1a24ac18e87850ef61f9446240bf804605ec2798be6804b05ec0118be7014e008c67b817b17ce23f405c80bf18aa10fc1a893d1197603bc2a98d951afe4ac46c8806d01160bac021812d012e116c06e8025107a45d47098d930f0a24ac1118007047a30d206ec91506660d5c911923e817f05ec01188fd17ce4ac45dd80be817300c4053c4f3189901b620f84130832364c6c78d8d00d312ac2848fc6804706040538d93004613ec28a8d8f21e232ec019806d082a011c096817b00d2143c8da84eb01720d3a036c0d3019603146c88c4d016a323a034c0230a2201b40348d7f122a07a44818d97060e04a41ad40b9823a3652034c0230a22051c35d83130616004c6b981dd1b2e1c5c91b402380da029c6c99239025632ec03880231b2201a42518f6b04c209fc6c7818b0b3636542758c8680d3029c6c980231b2201a491c806d0256051c65d82fb191e03140b081691a36362418f891503020092034c41b082a36346c783d1219500966bf8033025a20f43c285531b2a13ac04a8f14804748e4036812b028e029c6c9812d02f6107c0118025005601a417d8c8f02c205a468d8d89063e245406e406981a6051c91c8cbb006601a4096817b23fe02dc05c868f0956040418f83b48203363c023818b04c6364c20f806f00e235cc48a87710f3e072c4758b2d1ac6252c30e85cb0b8a14d481e919c804701b409580690096008c6c4816302d2346c647808b25723ea410c802c8047029c6c9841f01a601b409581471afe48e465d803300d201bc025812d02f60c7c6b98915008a1dc43b6883d0f3e1de43c28023191e058468d80dd81ba0f7462a40dd81a632ec019876d0ef2313493680bf8aa63652011ccbb025a02fc01180830116313468d91d324224dec1118d6305aa06e205fc0b7005a098c0c8406d814e364c0bd80ff1a3605840b18c8f1b1201b42518d910b1e0c3c190879101ee00a42dc89f90bda4c0436e92570e5501b607f8d1b02c2323c0bd80f71976040c08080ed004200a40538d93017202fc03680dd1b22163c20f813109f6145c90292031b2a4c0408e83f112c217b2098cec50f221612053c12d029204c40a98d891afe487c907850d2402346c01480270042040407b8321063e171c0b08cbb1ae62454647804505d6029c86080b9017e48f462680dd1d8a363c6c8858508261664300845b1b29029e01984ad094612ac2548d911b1e104c05388f50f0a36149088d63048206e40df896117ed0bae06080d30172128c6c8415382620c3c6c4413182c6487c68d412d827e04f409881371b2635fc67b8099997603dc91c831706160bac283840e80ef01dc2d18d9080ef01c40378587028a33dc0a98d93029632ec0a8812d01be323c04c8d8f17da167455b8d9508a201da04ccd931976026427593011b2a11fc8614099883e21bc0198d7f19ee0bec4a68d6312ba122c04c82d51b0a395c1288b1892bb107c6bf87850f1220f440b891503d22c5c6cb870904712536077832d05ba4af21fcc12f01de0fe408881d50f0a1e244828bb90fca205c6cb8d8d07d2181c795407789d601da14cc201053209a2336c3710cda26da4a4c39526cd251e346875c928b0c2438f8fa2925f13ac29849138d1e1a2473f41fb807e1bd42468e451e420ac40fd8b3904ea244a049c09319b1248e29c808692271a145c448fb8bf217cc57048f99eea1d1a2eac369128e17aa18ec0ef09de0442174c9610dba175418e920b05d23002054c38f015202f227fc4950ff213fa46fc25d0601219e2298866917f1be432c48998d9e17aa194c3690651219e339865306ce081415d82a31ffa22fc1e0869b078a0784210813d0c01218e0318774907715a43604791823a16b2371c6c70dd2) (ReplayFast.packedGroup 6 0x256200ec39f1da1003602d8059030a063400e800d11a21234460805900ba222c15c80dc803b013c00688d11192007444d83a3074a0b9446c801f1116044c3e488970aa61e6a00fc01d11360b2c0c6800d11a208541af855300b60134025805d21d6253c1a38aae803b063400688d1003a0d941b38897209e222a00ec34911920634027800d11a2007c00e804911b20ea40ae805f209e044a024c3491192063c198818d003e0074024804b02ba024c7b08787161d063e1a4818d00b6007c00e815d00be046460a418d809e007c00e8e510431044e44580590092012c02e82e5055e0a5c5a6405f8e12016c02c80490096017402f91b3068e0cd413e404f80b601640c2804f003e0074024804b0225013e460800d11a24f1402c805b030a0124025805d0319003602d8059003e0074024804b00ba013c46c88c1030a0e64590887d0ec209b444b800d120e05747f0818d91160ae4151818c801b230402788d907322c8443e8761001a226c19488ac801b23040c78351001a3844447418f9182013c46c8399164221f43b0826d112e016402d81850092012c02e932d11160ae41518b4c809f15d42bf88af00b601640c788b314b222ec02781810b0222941fe8d4e843301240258554801b016402e8263053e003210bc6751ed907ee37a8b7503ee1d744918087162a07ec62a41f78dea410209dc0b30275077614b898083af295c54841d1853e0b920e5c5f30e5106e61a7865c835b194425d8aef10b106ae28f8ddc83232e540c8419b8d021b920c8c9cd02a70dcc1b489a282774f5c3af8675087a12d424a41318cfe02cc27f412d86121c9a094c59d1009043e33986530546081490983670576210c21d41039d8a20ba080cb4b10724d5c17240f589760bda079cd4b05e2349205fc08d0d6102f61c88abc813f22a43a2401b817e270c00d89ad27a6027c1c88a0701e60e0c33489f901ea0af41a580bd03fe265431b8ec513d2092450f40f5817e270c1c887cb0f9a1ebc4428a191642287c762882f0b02082c14f938513d103ce2f68e45142a02fc4e1801b135a0af41c886db0df6123412f897a8037027c3ce85ed067a0b0c4bd80130df640f447c825d06562acc738819912a6006c50c80dd8546000205fc5ed0db63dc44eb919312f622cc43188510eea26544d68201052e27e41b887a5142a153c7d940a78562000204fc09f0bda1b6c250409f8bda1b6c7b889d70afe287c4e1809f091a100450c409f93861be450f8399031200fc39382e7135a027c83681570afa2b6426586bb14f5027e3e688851642286204cc33125ad022e07a873880ff19cc1c988670f4501de1d481d080db291c0004053973e0442022c3b9000100de0779174801b0adc000400ba45200fc71d40018016000469c4003894609fa000c189001a00046c9813b000632ea000c00d0b4234e409e8d7f000233dc09b8098801b01b401b800119ee00348788cba801b01b40008cf700fe00346ca84eb0066161c2d186bb1b22107c0458d1b213a03c4902877f0f0201dc27d8799189a0c3c8c08027062635cc022805322263a540eb8d970d5e358a029cd7300a6085c43782630516430493088eb03961ac46b1819b1659022e2d18d91000233dc03f800d1b2a13ac3e3808b0aee027a03fc00d1b2a13ac0008cf700fe427468d806d1e6e168c2bb808b1b22027e943886e8117000467b8f3709f6051407f800d1b2a161c2d1926f0aee36449438b6317fa114422d808a80ff01b46bf807f189a00346ca84eb0b0e1e2440b927d1b2e1e143ca800119ee051406f809f014e10d4490840503aa07dc6b98d63008a0b740d591f3212216ec6c6822308ea4b0a053c09f000233dc6bf807f189a00346ca84eb0b0e1e2440b927d1b2e1e140198d91083e24bc27d918109e60bec41e891512060c7c18383230889027e03f8c4d0b463644279886e80ff01dc0008cf7001634e403cc145171d01de3c488170f0a1dec28e800d1b2a000467b85871b2216b420f845b028a24bc4b584fb17d500960f48078801b00346c985a700d9003628e859d0239000e012800180da16742d18d91000221bc38a80a68003161c2d180011b2a16846c980771976000c0068d8d1b22107c0a58d1b013e363c03f80bf13aa0374626803100f6141404d8c8f0ef21df402480d910264ad440181ad03aa12fc3058def1b2d0376237927e817f114422d84711899027e2c385a3000236542d08d9300ee32ec001800d1b1a346c03f809e801b364420f8135024213a494f8531001a0f345f688111b1e49843bb8c4d0e2a48aa001cd91083e04d468d84fb09fa363c05f8c4d0e2a01ec22d809b0efa200c04f84bd097e363424784e912c6000c1e592df1b2d02fe27e8d8f024249845f640779b2a02fc0008d1b1b2a04bc07985a31b22161c08887850ef616846c9841f240613ec27e8d8f013e363422b896b189a037c930886f00ee0fe204fd1f702d6323a000c00125b232ea000c59d1b2a168c6c88001191e040409780ef01b9000608085a31b22161c06c84f3250e3134247854b0e2a32ec09780ef0002363c209809f08b612f49d48110800313cc94384a70002363421285a30b3a12149264101a5b232ec2ce8d95017f13ac01bc5a11b2500061ed92d900024c042d3892a80034b6465d80ef025e168c6c88587020200dc2798c4d0002)) (q (ReplayFast.packedGroup 6 0xacc81386e70dde0ef43e58a0b25221a1c56889d485bf043c00f82e51382193c21987c4803f043c4d589c1020a281c00f8a0f05be20ec50842df86ca0e4c36988fe803f007c4e0838105be26ac3668393066a22c216fc10f003f1c2416f801f12f107de1c9820506ce297209dca0d0276281c0fb822d820a284a0fbca0d04c602661508263013207da09dca0d04c608b414f800102760ac449889d4845b02cc34189c1053e08b43d687b10eca385c77e884f10b226ac0878a130aea281c25b82170c4e125204cc79d013226aa0fbca0f05ca1d3c19281f70f3a26aa0fbc74f064a4ee49e089c08133021c8c981f7013227021e7c001079741ac87f930f023a03a42d643259422284c1e589c1064a0e9e7628a12864b0e9c3b0884505ca4dc41928a0a879728441d38761108a21c441486c70c9e08549c083a520aa26ac4f383350cea4de45058ef926e60b921d3c64f04da48544d5836927022702192c6850dfa0b949dc895113561e74508401f941e19cc1de832514220e0400f87a31382211c41b8829278e26aa192c2a30ca623cc43988392656282c9ca83ae85bf283c16f8a11064a284c1d783818be217e48768a0a864b1b1c1d38fe1135609b419a887110524de45408a0a863b464c150c32112f10946009810f058a3f841bd932d071a09444408ea30dce041c118ced704610946128810f08062824326837b058a20e419e86fb1c22237c53f82e484a3043c2018a090c9a3f841c6837b058a1d3c50788310a31043e0878a110c9e27041c9832506d223c44bc82e504a227543718a0f0c9e27dc3688ecd141643b455d85f10b6d09460878a110c9e270447882e5064a25e41b4839313ee1b447668ef31415043e4e0810f020a281a087c79d12f2114c4ea86670ada043a082c74f063a18ac4408839020a275432884bb26ae0b941c082a0820b0e6418e862b110a1f6c3a785870cce09444bc810516c90c76508864f07322c8443e8761225e27da150ca130ce60a8444287db110220e45058587063a25e433482110c6e161218ecef105e245ec25d84b7138228244ea89e70cc20c721c0ca130d1218ac44088390ce643b40c585f1085645a44ea8e6f09b61e8c4bc43378ac62c0425d86510ce6206c421886b0b22165434d86951f72108c09f80d103ce4192160c5a9023902067b4886b1c724d94438882910e63cec367838f0caa022c105867d0bea0cdc233892725f202041e782c086df00344c341c5838a1e7c30d4323a0d20c82053cec5014d0c76221868a839f12dc3779130820b0d8c2ad400d84a215c4128879d252211441918673020a0e04006815710620c743a8887f105224c40e7836f135e2bfc4d5400d888e15b43348a8f1c5201d426f84dd001a4cea1c0cfc304a1073e4da8a691395003600681ce86df19cc3a8887f10524f845a78a0884a31144082836f0ad62caa0e7c0a304a200b497d81cf0d210dbe3348451020a0c8c2b5874b06c6155c223815700360e049e28b130b0a4cf4590836f0e0e00e444182e50f1e3bcc203851b024206040b9438187960eac334856b0e960e34228832300362c84441878f088e15ac082928b02ae3bcc33483cb089a101c2c285570e0e00e41c0851b0db61b84090861504a6379c0b9858b1bd10c8e08283228703111c22684d9080e16cc28d4323864615ac2734323940a0f745b5837f139e1ccc1c089b9057a0c8c2b883d687bb2dac1bf89cf0e660e044dc82bd14760cd419189f5003612dc50283d7069e00e46d28ddf234246a426943d794761b2c4fa83d7142628c459484d4840f0eac4168d4a837317b40dc861e820b081c08283cb86fe2daa082c2071f8204121b7c18106dd04162b98641075620b408285ec86df4dac44243239342273c51d93b91371081e3ce8323040e0dfc9e2838d1c220cc44f1898d053e15cc00d8181164237e41e34323840e0cc433489a513764b5c1b782e4840f0c8c10383cb1349081e19189e30cd2464c10389bb23d227541c98a8513a50c8e4f183dd0b0e19cc3ce844b1696274c4ef89a5131a1b2c1a7832287bb15cc00d43cba1d6153c243436f842218da1adc10d103d0d5e0f18b76867719d425b85c083670cec0d9895a868f1ba4833909315550d0638385c686470e5c42940a78f82029a190c2a3014d09a61ca8268863b274c9ea8a010ce63dc437089a913f617fc257430b914227ea170c17d1e0e0f1a140cb751aa9007e339801e83471b24374839306ca0af419a833f05021ee41598a5f05c204fc3e9885d03460f049e380d10c0a1eda099c64f06d20e3c099829f06161f5442283c50b1a4d5a185c3690b610bc61c886d885c30af41c983650ece0b82175c5f105cf43b417242df86fe3842169c37d1c890aee32d85848573004c161865884270a7c000400d801a084a056c00d01590abe00686ac8557003429d428b801a0aaa13ec00d123d067e006819e84bf00342614017801a005a124c00d06dd0906006873684630034118423d801a0faa110c00d1259056e006815a80c700340314219801a24920c7c00d0c85063600684a4830b003448e415d801a0882089c00d06810376006890c812700344254075801a242a02fc00d05a500b6006802c80bb003403a405b978e352a02cc6731211013e36885610a5d01362688750809717e48a640498dd23fd200fd2131086) (q (ReplayFast.packedGroup 6 0x22411ad3111b21022622885ad0a824eec5b89081239e02249008182840311445b893251b2107ee0c487350542114426586db0e9207ec181803f0b0907ee5ba82e718b505d6228817513e608044f886db046a27d45ba81fb0e9215d426589e905cf2c5418142d3924604720fdc17513e608044f8823513ea11440fd8263053e000459b82b105a61e748c989e9134e06b44de41fb840227c40ba89f3046a27d45ba86db038a1144417868d03f6201435d8553099629ea11ac1c50ca219cc3158881107208d408289ec846b0714328867302ea27cc10089f10c56220441c86950be21a6c14a935705ca1fbc00f89750cd21b6c42d89eb1c5e0f6c11a837f137a0e4c0ba89f3040227c400f8975038a18ac44087ef0ca220e49ab82e50ce61a6c14a86950be21b6c334885b13d638bc1ed823506fe26f428989a710fa385c1a5863108be157499c42358cd21d3481d855d08c1080617389f504020b9c0ba89f313ea1e7411a89a685cf05d44f981c505ce0bac1d293c512ea197c4238e99064200f454081c3270627b2175c17513e6071432889bd1d8a0b949ab93b9108a210c42789a71c2e1eac3ed839b06ce1e744ba42e78ce619dc08189f485bf21cc16bc839020906ae0c487fa82eb1cd40e2845105ae13ec0ba8575010e132c4f485630ade06ac4f2417585ae27d40ba93aa85af228c44f89e70ae215fc4f489f5066e37dc5908eed20860e7c4f682e5150226f20e2c4b508a210740e2857513e909a610982e48407243c13641c5896a0714101417590fa1d840ba4203896a114420e84b1040627c4169826913e90b4e5ba89230f2109a622884b513e6080c4f886db083a007c8b28974840712d410189f2846b1ba400f862b12ea21fc3de8829278e17c42ff89eb0dc244540d08e7d20be26f2119cec50641080e25a8451083a15d44fa82330406269a119c4b508a2279420e857513ea15a400f862b09c625d416b89bd110e27aa101c79d040308344ba41c5921e05d641189e4820b1a549ab82ea80ff1d3c58940678bc243b445c401f870219cc3a7839900ce1f4c1fc8df721163b2c75086e505be20c400f831d1421019e1cc838100ce01fc5088375020a1a7447f4105870204144fb407f873219cc3728353041a01fc1cc86730dca21f43b08881106a1e9c32982a30de20164210837504da3da41e283c1128605f40bf81e906721f0c400870d107901fe43e8e17110220e43d787a700ce0e641c083530be208341518223119e28e403f83d7139a05d4100939727421b741c589b70cda289c70881c48403088c90c832282eb0b2c37d832b1236070c1d1884905c904161ba85b480cf0d4c2f88067158a05d439a83990702088c9f182a1030204142ad83630ede15747fb83ba82eb019c1cc83530be20a8c0ba915f078105d6111832106ce019c1b8820105860d8c1a985f1044605d47088fb082eb1bdc34493211ce205d2100c3530be226bc2f989b10dee0b9c1cc8673070226ac37288810ca60a8c10083dd04d21a1c4d34067841a0e041de83530be2019c12982e707ba21844f881c321c5071635582e480cf08341cc867307020ef475088811072231c3d3887d1c2e01fc4e583530ca60a8c5078059084220d446185f10b763a7433082d3034226d41b883c50782019c11a823302fa05fc0f482e503fe080c87281c50c6e13844f8438186a617c410682a3079e0e641f285d90be63b2c440887d110a1e9c41a88391c2e1f6c2f0807f07d60e041d3825313961b8425043a7854608341a985f1079e0e641f285f31d9622143ed83eb07021be41d38181078e0cc47904381947227cc51386dd07020cc41e385771edd0fae1cc83e51d9622143ed8353079e17c4106865305460dd47ae83c10d8a0cc41c0857d13e10f961e783530be20fb438183eb07ca0dd41f88577142d0fe633987d50fa61d846fb87931fad0fc61cc85ee87d70d4c2f883ed0e0608341e783eb07320a8c33986db074e2c84440888510721f6c79f855b13b60d8c7a243ed879e27b41a985f105ce088c131832087d727c43818a2c87cb27cc3818a2e879f0f3c17283dda1163a0c82c43cf879e0d4c2f890ed0ca60a8c1cc908b110221f444288390ec21f6c10b83a707ae0e0436286dd1fae289c2f98a2e87af088c198833d0cda0f021e7c3530be243b41068653145a0f3c51c837514fa28021e7c3530be243b41068a2d0dde194c151857100b212dc00d43a791ba006a1c0c6f90e490d4e1cc8653054619e4499884285bf007c4f388ed14150a8600d8a1c841b0a8438482230be20b7c10683631c8a308c190420d84460c842f8870918460b7c2fc85f10dd2194c15186731d3a06841c0820d1d4222043d38839046a08141a9438185be17c42fc82a305a643b44d8833507321ea216fc2df04460c842fc85f1011e08343718325a1da28ba106d0ed04190b7e1118381064a19b416f438184460e8c190432584460c84981836305bf088c19085f90be243b451783990dc50a86374865305460e6453c41658ce245ca09dcc3d186205946214099941a026408782df141e04ec19282a085bf026408789c1074e0b945098087142204cc14f83cf140d02660878a13141a3b1404c82e4856706040c4844727bd04ee1d3810f941a007e0878105140e26ac4e0801f05ca0b7c50883650276279c15e839d0416) (ReplayFast.packedGroup 6 0x10f40e28451009a029c51382a1145e0fec0e540a78aca1b440bc8a210dde2392026c451007215bc26581ab0e621c240ba843d0cea071432885bb009a159441180f5182e21cc43588750be21fbc3fc8839107e37dc2a3929908ca1a6c1138ff107b6029a026c451007204340ba81ab02061be433a81c50ca20a8451783fb039e1bbc77685f1009a220428e87ef09b24a641ed82e8821b06ac08186f902ea071421e813105ca1a2408688810c5506ae01c8089038a06ac0ba410382ea022401c843d038a06ac09882e503f6040c50841fb838a05d401c8089035610f433a862b110221f43fc88390ec2124c1d9882307ee17c411441ab8cea194451e8a050da205e441180f50aca4a4c51488730be2261c3f78b491765040e21e8eb10d4604c44408a2f14ee0b92044c03908a20224094856e81eb19442628822811300e40e284510112280c2ba84cb05420fec0d540898aea02240ba81c508a2132c07a89f90ac606aa07ac72f087a19d432881790aca208c60b88730fde20e441f889d08ca1a5434d822707b617c40d580a7943628545d9897a811307140ba80390e12029c501808914061b1c33a865107a63dfc16f89fc814f00e40e28451014e15d42658de0814f11442b283fb0aea0a82044c5630aea17b201cc175038a1cd401c8011011215d415080a7041e3e1431040a78e6a15d41508651014e27ec466855f14421bf4342835b27b9029e39a8575054210f433a80f4811300442ba8011011200e439a8175087a19d40e282a1014e289407ac76f0aba117c40f93dc814f19d432885bb014e20e434a93570be2094c876882e814f1cd4150881f012f28042af93dc802300e4044873502ea19d40e28651002228ec04b82a11402157c0538a2512821fb43f787f11bee207c42687571c6e0edc10b40a78e6a0a84500855f160a283c21e86750dc2117c44084a1003a272a04bca010ad21dbc51285af14761cc421e86750ca20f840538463012e007c3158983110219a441c883f0d3607fc9d640a78e7e1fb2008c039011205d40e280a70ad20804081876f01ea004400f862b12d207ea008c43d0ca20d3400f862b11021fbc41c8465032e3b6404b897d052a0042100c1030cea19442ae876f01ea080435a834d003e18ac440883925e61a549eb897d04a60b943348ff30f761a2411042018aba03d43b78675003e18ac4b281fa81eb1dbc07a894f003e0e4c8aa897c81eb004c07a41039c8a0802053c0391c8a1cd41508175014e27ec1a28a28814f3e1480e8a05179e210a01cc0890e6a05d40e2845100721d0405384cb054208140818b271401081639a82a1162a062418140a78aea00e40ba81c5014e040e3708103040328a49a48a0482071b84009801f0c5603d4440834d10720dfc0cb897c81eb0e4c8aa89fb09c626ba053c0390dc21b1404481750cea07143288a25140228ec1f0862b0b56220416b8a2c8073040c2b48039020615740448735038a114426582a1014e2c546ef857f0371029e07a8a3a8073040c2b481030aba022439a81c508a2132c15080a7040200e46ef834f01ea2812100c7350542191c2a18dde814f1cd41508b151bbe149c1a781ad20be029a0d6c57f0131040e39a81750cea0714228806709960a8408181ad162a080410289670afe0264293818903023542102c1ad162a08146ee834f12ed081639a82a10abe25da100c675035a2c5439a82a10546088c11941ad835a1d147d986691452261c59782a307b608020d6c01f0c5622046f092f30409040e04481ad020628ea0d6c06708a2132c04481c5046a1cd4150808902ea071411b898321d626d40d6882f0566113a11bd3bf109e1f6c1784235962a1cd415089cb12ce260c1518233846a0c0a033c08900ce040c2ba8a3a8207007c8d2898280cf0d8c0ba843d0cea07143288233020618ac193888110fe0b9441a88390f7a3b6434a82a5054e17c42fc860900ce08dc3ce828121da26c2140c6e90d9a0cd415e833f09c629a45bb82e2846f18ac4408839003e04144bf42058e8a3ecc334897c820710f433a86510e8a3ecc3348205130e25f411b8102840b1ccc190820508123b14514423382ea071414087450cd20b044e7823312e10b063a286351f660df416082d30aea28a2169c7bf20a626e2160c7450cd218d48298986850319d4328801f0c56220441c93d71db21a5417282950be217e41408971123225fa140c967151507ee4e2896712f902260fd86db01121d12114caf1190d07ee2b48735054207ec2ae8175038a03d439a82a10aba08a43f78280845315743289299058208a451442c18aba10f439a82a10cea117c140c81f1d4908a61f08a0483f71cd40e2845116ea0b4c11440898e6a0714228808903f62dd4402822989960a840c0828083f702243a186610cd218d40ba843d0cea0714328845103f6308460e8db705ce0a8c9df8001108a4c94701822918ad07ee265863d058102260fd80890b3e07ec2ba86db0cc219a431a8175087a19d40e2865105ce007c1518a2905d617c434c88470fce3a4450242eb90661c8c50986e70dee28c42f9837685cf19d44c3862b11021fe441c84931e4e0fdc175408983f602245ba89230b5902260fd86610cd218d40e2865108a2022484282e70546261c3158b71110229d441c8f2705d717c49cd890085cf19a40e2866103f6))))) (q (q (q (ReplayFast.packedGroup 6 0x359a053ccc11b72105422880a7206211cc23e846d1b6e141464982730d6d029e09f83590a6102266dc8415008e350c09f85871f02162c6dd8c55011202d4649845108e649ac6d990310ef21f7405340b59b3633040198db9105603a46de826703d241945ae90308033003c055850d1b7214546da8d430a2e033400c8f810b1602d46dd8c932546058468f40199b3633046dc84151a8604fc27d80051b760064818847f00c31aa408e85ec8033480c07885531a3d003e0558cc10a1a36e428a8db5082a350c09f84fb0032038c0308d1f061e36c42a98dbb09d624bc0b49203101e324c00787e91e024302030c0e30d7600640558cc10a1a36e428a8db5082a011c6a1813f09f6033490280f11b76480c818847f023a004c78685ed102a1c7436e8dbd07e601846b340e38d76004c00c80ab0a1a36e428a8db5082a011c6a180cd1f02162c6dd84792546347c0718001076e03f2071c14701c609046de8cc10116207481883571acd006628680191f0203dc06bc0d701fb0c3c6d840f79a860c3c9588db102d2324a00ccd43019a13ec28685151b6a011c6dc841501561aec0098019007b047401e40d79a86058c68f401998a233040198d431b7204fc6dd858b09d6480c287803d245a07542d6830f1b6600641d840cd81a6032c0628db718a202d464940ab8a2202861a08e3c8127050c07b81db03d207846bb8dbd1ace0c1c35e4085883e02148658db680af04d427e8db31b7a105c01880430156361404983e70b9a1f7c3e887e901420ffc2ec85db0bfa123c6bb80cd00ad024e0218dbd1b6613f409a80ab1b0a14741e6841700620fdc06b87e9101e14cc13386070ed2032c0498d4281af02ac6c28417006202841ff85d90bb617d42fb848f1aee4194066c2bf0186324a055c417006203340f3876b0ed241943f087e907ce17d40504093826a14746d98093087242b42c385a924b611746dd4083a102088c04180d7015608fc1278d6709362f8c2c1826304ee36f449e849f1aee36cc6da81930352431c0e340f99b36076c0f281e91aee36146de82d1065d00d602382fb23ee36d2011c42f006a03f40114035806a167c6db8421082636f46da850924a100d60aa85450a9a14243908db5082e36f2011ccfb1982041c07c84fb02aa00d42cc8023184e36f40f181090182040c15590131a85041e67d80f909f605546608035085e041c6a18103021a07540ef805d1b0a036c224410d99f6042609785bc820f36ec09780ef008605540d085a10126153400091cd18b6077c62882570456033470991130aca157c53040fd834210bc0a4921f0a1a152468f80fd1a86040c0838cc1026e0424928871f050a19ea084ccc1006a06846cd8f6705fa078490888952009041e28680f71c7a15e44ad40f9834210bc07e8d430242041c0a7854902be347c07c85790236004c8a8872518aa2bd42244107885e03f46a181a10206041c928828502ce25146d84107998206846cd8f67065a07ba081c0d3019603146db8c51192611d412540fd8b420a4a07ac48f09224a1c649409d85920bfa042c415083636d41e88db2802f0c1c04280171b360c346d88315020e16e468f816d19f5021618381f301ee03e407e82cf04ee09d40424017802e36e4198841b004200a40cc85e307b607cc13e903103d606f41118247047616ec62880f51b6e0274228845d105616a46dd409d87d21f743bc809d1d86324a07acc51033206f42dd81eb04464412054c3df2199029e1e6841107c5022e0fc8018800b00cc275892f2406204440a80050f0220f41998114803310b4074801881132cc47b584a308ee047a03bc02923f500e636d87ea8037013400d86ff057200f200dc0890072006c1c48a1906c60134043803d13860a842f693a10be201dc43482e480ef0ea408480770fee48e461c894a8113006c01c808910f225ec02689c314320e446d883a9064102260268581143200744f489d7143219d4026803913860a8417c864505ca1754059829f0d4202a2026ca1f007a196c02686f1140d013650c8a1f0ce600e44e182a10c9e2a4c02682e5143e0a8450c86730072270c01e865b063225ec10886652006144c31b8fc70be2062c42b404d9432287c01c89c30542193c478403d8072270c01e82e5135a0af415086d325ca2864327838f011500f601e897b1432013432289d70b020072026c2a1135a28641018a1e807b00e44e189ad057a0a8470e886b1c7218b201cc039007a2864190897a807b00e44bd8a19007a007c50f403d8072006c01e81cd0e020e8c708821b05960e2c009818e807300e450f870104e20a8450c8039143e4e044d6826d10e620e493a85f1053e0e949698eff0002301c122895f0bd900e650c82a10c9e080c31589ad110221f49988fe1080620e43b082e5071a28549918899116a17c45628a1a803b00e4044801d02ea19d40e28651009a28f451c862b110220e434a93d705ca17c42fc8324809b05d40e2804d014e03d4315888110fa20e43b081970766208c2f889fb0a26080c4d440f58c5621f43b08823041a25da053c04d003a2444500404d8112281400e808902ea19d40e28651104603d443982d71651007601c8175087a071408181ab009a280c45388ab02620b940538eed003a27f454089be814f13ec6fb83370ae227e2026c1030ae204340ba81ab0072) (ReplayFast.packedGroup 6 0x185425d82531b9a378c4168ef716620a3a014cfb321d62b4c2f6402385ca07440ee402180261d1431a92cb229643ac16180211dee06240268bf100b643c4276816e8043008c0008189229601345f880210606171c53692008047004c000818917e2052401085c70a0e1d1a010cbf1062e019200cc2ad03ad00562568014802f0bb4361401581b61c3a007d0451475001637c803f0e4d000e0018005019a350a002c0030182001464980c90186031c6db8c511b0a168c0078ed50599003e30c8441047e1152002c4f3000631440678db70946168c76a827e8007000c002844921ea003a001c00f0b0e005c00a8db5000606247c04003802e36e40028cfb0b0e008425190c10006314421684352062015a00ac00f002e001467d80151a863e049588028802b003c255858701b2498452482b523fe31448418d1f011a00542138002802b003c00b8db70b120054489843708fa493200ac017000a33ec0108cc1025e36cc81884590151003e00b8db900423304007801509d636ec0028cfb01de006441382d50046167400d40238042005c00a8db9198213ac01e40198042003c6608005024a33ea00ac00519f600841c28cc0801f005c6dc800519f6008466080ef025e010c27d84fd1b6a00640888785001e48748f980351b6d003e0028cfb00423304077812f003204443c488170f0a1f8c00b8db909fa36d427d80550a6e1c240078d43002a366c13381db047235da00ac05503aa05440118dbd03ce182c6c280e5215a2ee42d1859d1b6636dc00a8dba804705440028cfb00423304077812f055e10ac6db8b51031a324c62880b924be36ea00cc0171b72001467d84fd1b6a13ec01090310a46008c00c8a1a801f05ec00b8db9000a33ec27e8db50892057c0b384ab1a3e36c40078f988047005c6dc8021198213ac0948dba802f01440308d43002e161c0028cfb004233040978033008611240af81671a3e36c401883050b3236dc0008dbb00a601a41df876d107a00dc6cd87ff0f0a13bc0aa80071b660b54217802311ee359c6de81f506d62f2422d8c5080d301846a1800519f6057c68f80311b6e112420984191b6a01a46d940618b420142029c1d903ca35dc1868d9a80a306246a1803b8302006a018c00500a1008601880211b6e039c0a58186804300c40028cfb0076347c01080d900a50086010803102963d8a010c0210bf600c2010c0611b72107c62880cf1b76116c25885890076347c923877d100612f424780211a3d003e13d8283001e0002010c031000a33ec88b802102d60ad464940618076347c0028cfb09e6014e0b58c9280774b640184035807636ca018c035006236e46a180530aa636ec2c5801a80a700c408e8005006216b4028d2b1089100d668f8d43000a057c67d40319a86001467d92330053057c68f401781a6005c6db40199f8e39643fa90c50bce2ab200bc0d10196031400b8d8518a2324c2608082802f034406580c51b0a3144649923b17c611ac23d8272801f07646bb4005800a01446cd80771a3e003c2d0850d12ae483c660813924ba36d402390cf1b6e005c0148c5101be174200bcd9b03b607940f481e1003235dc6c28dbd1ace005c6d94029833a2ec46d9400f800a003c0148c51019e01e46db4029801e00140a28061011213cc2d18c93019236da007cdb9001e3144878800500c236ec66084eb00ee347c66080f100a2366c0a080291b6a011c20a911303ca078400c8d851ace36cc32b85bb00a500a603b8d1f01e2001406f80511b3605040a29261010a0bec88981d503d224146de400f80a2366c6dc814100ee347c0028145001e36d428a808524de48e401480ed1982432c6db8031015211646d980350032444a018c0311b3636e40a09031006a47dc00c924d19261dac22892a4801f01dc68f807b006201446cd8db9028200140a29201008e105400783ef107a1dc43bc87851032474c04d822308a2024c04a8cc120624274908937b1b76359c16a859d21560fcc0f5834f1b7a16ec6bb85db0c1902560509238812701446cd8db9028210540188047001e20f43c280771a3e43348788cc0801f01dc68f807b00a2366c002814503ca07a404980191b0a36f400781851b6d01de00281451e6e01dc62892d90a2a36d466080511b36487c12a8db909f6497c6dd84eb0112161c2d18db708b603d41ae408980363ce42c440778ae24732030c0df0b9101460288c93000a05141878db1062635dc13282e5261e0a22028c005028a4472007cdb320622e9a002cf5b1a86001403080891b6a00146a180cd1b3604f403b8db9010a025425591f704c2430491c8db3206236dc628800f00a218ca04ac0891b6a01dc6dc80851a86001406682fb2472003a03bc0891b6a487c68f8429000a350c0b0920f00ee324a044cd430112487c68f80951b3605840b1920f192636c401088ef077e000204ac089243e035a044c005247236e420a8d43008e0014066800f00c31f1c0308d1e807b00f46dd406182c603f200ccd9b03c202d2007cdb91982003c2758dbb111a36c418d83010079003e6a180331b3604fc007883d1e2a1e1404a400f9b36076c6bb831f126900166a180cd09f6143428a85171b7236d409f8047082a02ac6608033001e366c00c8c5101120efc0028d851b76029c030850f0a62204419991c280c3018481840b581f2)) (q (ReplayFast.packedGroup 6 0x96011801123fa053c2e1809d0f3a39142be9101018d008e039802300221cd40278025015101ce2be8025005600440c480230e6a013c0dc8c150026154c2a786bb06121c6a012c02300223e4c012402b804600aa031c15d0ee9008e008858101ca1b6c01d818905aa112c073802300c601ca073cb4b2326081a072c011007606242be80e383722c4206fc39907222b9a06dc5630ac2274a06cc6031f322fc2067c363091a2e32049c709002217b4067857f0125033e06c8181019e024c043852700222992067c09901264f0406786eb0dce060419a80d9012625e4505865301b62a0434287d905ca0e5414c40cf83020cd406c809327821b3416a89790546194c3df80db019e28243eb8a0b10521a1437e8e052419036e1b882a30791036600880d9069e27fa06cc0db05aa004438488210302004438482d51f42355a049c0d901260b540088189066a34f400881890e1200445028fa1069e355a06dc1810022062419a8d3c81270cd41cc80db00220d1c8c8887f10521ba4366871101be191c25086e10125037e16a840a81b73d8406cc0110075035e4ff80d3803a274a008c575002101ce1c18b8d000501960328ccf0d4e3742035c6fb0e8d004600880d6805301cc03584ce80234f8c014801101b215cc2b880d3144626040b88a0d13de38341cc93e481a7007406940d98ad200ae010803e802315a4010803f27c615a401486690e8a15cc008874b06fe4ce406c802b019903669f18569005215cc00885690cd21d143a5837f267228cc015c4e306990046334874b06fe4ce43a2802113a626a44fd88a7115628041a68011034500a65b585690042199c2238b1b214215cc56d85710e5a4f8c06c80db00524ec499d835102b20d542d1802b037e00fc301802302561f1c344894b00da14f2014c0d90ad2199c2238b1b0ae21cb49f1802901b74c5c93c927b181a1e4206cc6670ad2111c58d815716d615c43968f7100424f8c4988029048619bc01f834d106229a206bc56900424f8c01f8a29146e035c4f1872d14761efc1b740d7946e15cc00e40d393c6007c4b940d1856209a2067c5f902c9033600e89de81970d9c3748ea110fa385c7fe88810f5e0a5c84b816115e503260c4803b1ab1028e37d812c805b00b422385670cd6028c99d40c783762cd40e0401980320002062c7070cb1030e1b486c70e66189472092148183195451140b995120a5c52940b5930219044f740ab8cb60262054c65b0a85029e2f888fb15150286143801a813707e44aa40959c22008a049c30b13fd02361b2803e81130e240478002810b097c10c8a37003a278a041c39505c901461c3805080f705bc079406380c6169203ccc3b05ba312203bcaf907e901c610f8a9a80df028c11e406d84a622dc51940698aea006a033cd091ab22b1c0b383051b95019666784eb198d01860ae85d680bf121c1c1405b93e628e41078a3480af18ac3d98ae2807f26cc003857d00b6006c027803f137226ac41289a8809f26dc024c05b004b013c01f89b9004a26a400d852b0aba0122012c9b3007e26e400d80070afa26ac0278527168e0092027c03f137226d40278057136e26cc00f84e712dd015e39a89b300ae016e2b98006809f013c4db803f137226cc02d8567135224444d2405b809e26cc02bc01b135226dc003803f137220942be89aa809f001c225803f137215ac2b489a5003626cc315801f0ca212ec440810112dd001e00389a5003a26ca003c007136e00fc4dc89b3003e00344b740259f6626ba003c03f1372269c33f88911366007432789a5009e15c42b389ab0de23ac443f887d100e202c414876100ae26d4363915b164626a45818b4509ae394c291902315424c744d78f070cc6016c27b80070f0a009425c83b900b1016e277805a80af00fc4dc89b3134e00744d2804f0ae226ac378864f0cfe26a4368918500ae054a02dcccb09ee167c1ed8afc80af00fc4dc8571135619fc32786f113521b448c283631d62159c440883500be015c4d88b5b135e1b7437d815a80af00fc4dc839909ae3ac444287db10fe202c44088390ff21ebc378864f0cfe224454082e5020a0a7c0599275097240641708055841221ea027c9b30c9e269c01f89b90036014c02789af153a26c44d4912f10d637dc1a18b20809f26a425b803f1372013c5a189b513561b7425040538e6a0e1c0a98002807f15fc4d5803f136a26a4291857503122e1401b4051972a000a01fc5751366160400e89a5007e1cb44db89a70afe26ac00d8b43135100fe4d98581003a26942bf89ab010e159c00d8189170a355c28f89a8807b04cc17240378e122c4201ac29f14dd00ce4f0801d146900c6158806c80534cf4223933a804f01bc0388abf029900868a590eb0046009c0108973003e3b144f140218042009c72a80130ae6019a013ce5506fa27248758981229627740108575146e07dc2b989ee80430084875802700520ea40114027858643ac7d986fb158a40f412e81fd16722acc0dd80270ee6008e1588023000100a6875914b1caa00a4026818906fa3ecc32d844d03023564018830305220f62018d2bb23562352010c0130e8a18d48a590eb1f662b4c96580210053277c4ee8973041a278a010c0291f6643ac56980130e8a18ec31a8e5506fa452c0c480210aae13345ac8031146e06041cc8d4a8063) (ReplayFast.packedGroup 6 0x27fa01cc6550c9e394c2f88513144500de003836905ca1f143278a32804f00dc003803d004e161c01d80390312008432280431ab100e601380210c8a036a013c64f0042001c1b4805302660b941088039011e0e4c37180570c56158c43e89df0ec23da44ec86651576144c31b89db0be2073c013408f8b0e278c05d801d20ba112c2f488711452201c2be80991be2281201cc02100a6161c0c08189040e190415d4037800e0da40c089ff0ac242bc43588750c5e151c51b9071035900b60c4803b1a95001e01c8007139e1bd401b801b018a023c06f80a9137a0d344e4801d0cea021c4dd87230f22132426385f1096202b401f83731815001e01c86fb139203bc05489bd018a026404786f10cfe00dc00d80df100a0d34327801d0406007c4dd803f12e20b0c4df86d1230a0d8c2268f950602001c07d802c81df023c01c89c904060cf401f40df806e006c48b80370036168401c89c9011e080c81e803e804b080c0124039815226f401b801b011e27244e586c7007217ac4358df7018a026475889cf10e620d46bd89c70d0a1bf4438870b137d031601b80af8ae2006a054c037011b15cc00d4037811a273c2c0808f015200dc36889be8153023c32789c8806f27244de808d139e00dc4e586f5069a023c4df856115be4e2c439851d1072451c39140378152161c04c85270076062401b40a9811a15fc4e7408d811e26fc3688587015e023404c88e31391023604689cb069a023c45f82c300a5023604780ef139100e62ba80a906d21ba401c808d007e0b0c327801306c626f406283af0e2617c428980de818b3ac40628098811b0b5404640ef8dd203bc4df404d80be01fc2fc862b10fe20a437580891dce394c0268577021d03e6444887d06da149477d8e1481ef082c1ce86810ea5039e3958727086a3a5a038ca6700e102e63e080b88137039c7cc8360806b00ac0728002801f017c1b9803f06c60b0c04d80a906ea261c20182151cf6003c1d182e4801f28dc0078295145228ec02f8263006a19dc95b8e93056e0f6c53192bf01d215745d7848113c503d651d8a1301ea21c44148e5301e2003c51b40f59476017c4798f69130e03c451440f39476017c07989cf15020b941ca865b007e4f6451b40f380060d2432d804881e328ec02f8a0501e200fc2018513139e17c4729885f0ec20ca451b40f19476281429186ed00be224c51b40ef8da2158447240e381c603b6024800281cf086c7f1408d811a0dcc047405b858a08c2002c00500b503960028c1880a300140284033800a00ca071c0050321037e00282ee819f001430940af800a02ba063c005160d02fe00287188177001405d40bd800a2e5a05bc0051c6102a600281c8814f00146c040a1800a232a04fc005071102760028a38812f00144c24093800a2842047c005139902260028a0280ff00145174073800a2782035c0051469018e00288ce80bf001451e404f800a289a024c005070d011e26484c70225010e002856e807300140474031857a1cbc43f887d10aa1d84311402b800a0e2a013c9d1003a27ba012c65b007d008e00289f2804300140444019800a00c200bc2b1003100467128754801b021c81e400b808e010c2814007858e06c2002c0110076062400580050db63dc405093de800b1cd4010804f0126004401d8189000a15fc51980870372355a002c7350042013c049800b13e2001401280110076062400385851476120c6a588830a8e003404b89de801b15ac10e835116d5001639a8021009e024c01280110076062400580050d8228044f889cb057a0d940068585147619fc6ac840d0abe055c10e89de801b1b04008857f01c500162b580110016132c2a7856b0e6a00840278093004a004401d8189000e002c0068017019e028436d8d45000a350200bc9f120c6277a006c56b0e6a00840278093004a004401d8189001600344f889df0a8606e42598d50801b004400585850a9e15442a9856b0076062401080070db6033c37a80a10046003420788f9030635041ea875b22022ad45c387430706005c12d400586120012012c01100350086005801100420aea011c00b002215ac26580a11a890086010854f0999003600884cb0036026405080d70a3e3542003c00b004a001c0158023072200441cc8add03022b340c4838315ca12dc00693de800f001c35c838d0d66153c04f40078afe00941c6800b000e1b6c37a8b751f8223e404f85530022132c1c680270f15001e012800b00721334003403981260e444e5402580461cd41be8039004a013a01cc38d00c5009e00880bc8047008c00980270aa61d22013c023071a407c013402b8016004415d402780fe0e444e78ec50105008e0058023000e0096049839901063b1451d40238016008c714801109961b6c1c6818901421e2c35d83ac8047154c3b785590106012462d80930722002c0088a1b1c22037c2278a3315c22b2c52680a70dae069419d400b8056154c2be80e50056008c3a087430b02112c2a78027004a00e4008800b0312241c05f80b716961a2c02f4039829201aa012c4870b4a00941c1402781ca009c01580230e8203942a780a3002206245f840278df600e2012cb4b0755008e0158553004a00442be8543004643c40c481b91a0d009601186db0f420cf401286db004601cc08c8e45004e1c9a039c4df090d))) (q (q (ReplayFast.packedGroup 6 0x21d42a381810b0e164c28e852b146600341c683c30662000c064928f14d6028c0098048801b002c2c3802d001601ac2b086d1003a1cec43a85470302164c2958a3300a6002c2c38399072a0e440358561001a154c064400d95460032005c0af141a002c03480af000a28dc03586d1003a0e6476e887f10fa202c3b08fd710461cec39c806d13ba1574325803d0c823bcc05a840314560bd45818b0907fa13ac1d18cc280170b940578a0d011a27bc0598069146e0e840cd887d0ec201ac41184d70da227bc37883a1033621fc405800b110a1f6c44087f90f5e1a0403588bd003a14048c286290c4e4064013875880db008403540618ae600b202ecb1d195d014e0298575072a00b2029c6f5128e0b92028c4fb1676177a022c04506c6001402892e301c9014614a930315ed0116000805d18a608bc022801d06c60144029405d86c60ec46a58e5d008b01146cf405b8da6456c8c286ef150228b200ac01503e1015e301921f00f5014e04b80710009014604b8fe10009013600e8b5680573844320802a808341a4002402192ee007401086d10bd62602010c021130e21ac6fb8edd07323b44020804d0ae225e2026c05114a901061cc88770fb621d42a3886b0f1a37dc43888070da200740c0856101d618ac821804d07860f1429685290eaa03540f286a5055213e43da80410f6d01462be8a50809b06042b08594804f0a6c14e80270931010695a804102ed009e2098f128043009c0104031805600be00e8002804f0074013802f0b0e00ec00e80311fda25da018c2c500261afc4bc402f805e008416583a50aea160452281890076294404d907a805f15d40c4803b0e020ea40178a4b013e02f2017ce1100c200aa013c02b00050076002837306c600fc00e932d02b2016c35c848706e6001401f801d080600c4512802f004e3b74440883906c64cb40ac805b0d7238445ac82e514424dc4511403982fa048c0b9403186c600141b9803f003a00bc0138edd0caa4cb40ac805b0806220441c86b9006238445ac82e500da4c8a018c363000a0dcc01f801d058600bc0138edd265a056402d8a330c721c14515402f86c64cb40ac805b0e0200bc0078001146e0a7c99882e4805f0d8c996815900b61ae42434027803a0dcc01f865b04a2283200ec00506c60252006c39915c9001e327864d009d0016003857501c602ac00d801d004e00340178005009d00be003801d001a027401380230042149c017807f0dfa1a1427d80130cca400c0358033010e12dc0488ddf08e611a403a402f8dda089402785130be21fcc40688350d3e2192013c581000f0074035802f0bb2001c00e805f0726003404e80270132419c4408835009a35ec011402f800e007402f8393001a0274013809920ce21fc017807f0e0a00c417286890e160222018c6e907261a0467980cb10fe21f404b88291c2e216401f80390a2500be02f8393013a013c017807f1d9617d443f8829006100be04e805f0726419c43f8829005e00e62f880319ca60222017d0ed017d009e057800d01c6008400e809d00be1ba4035862b10fe20a401b8099032a013c28985f11dce0222006c01d004e01ac071857f0019009e0038051004e006c00e805f0042001c1c980ab0de21d5444087af10722b1403585f122d201cc01880230c8200bc1724031896e142c49b864d00fe2aec0274027800e014401380990a7240f2013c01d004e01ac018805f0c5621fc403888110721ebc79d8021000e0144339866b00d640f4562853f0a8217c404484d7005e0b94108828b0072013c0da81b701ba029412d40398a3a1bec32686d5158216fc34a81a107b612c4559810b09ea24fa017c02f2646070c3268939009d00c600e806b000e248c0184027803a009c02f857b0065009e00e8073000e0224028806b004218ac4408f3b0df62b1499b85f1004d00c681e8050804f3a44027401d80ae020451b808100a6015c01c848f0062009c00d8021000e00744f18a050da20ca4438880b0baa0b942b88ef3013228c449d8b0880af001c1c9805701f200fa02bc057002600e433f8007072600c401089ff0da21bec161805d007a29c437886590131017655d851312720b645154057807219fc0038393091e00c401083690c9e015c315863f0aba220443e81ff106a20e43b08f69065217ac34e80d713f619ac0da8abb2006144c0db861113fa39fc2f887970bba4dbc1d981c3190e0a5425892f504b60294037812700b900e60038039011e27bc315887d0ec20ca44f2408f804e023201ec64f018100e601880270036001c1b4857313de27d4491903d01d900c60038369011e00c401e83930dc627bc0038369011e00f4374839305e6030c15e803f0dc61b1c013801b004219fc1888fcd10fe20a49c4803913fd00f600383690006012432d8081000e0da401e8020806300c4010800706d202a476280030092196c01e40a9811e0084018800706d20e4c17986e30dd2030c15e803f0d1e084432486370cb6277433289ff01322024511408f800e020451d8a330c5621f43b08329140100c60188081804e01a201bc65b01c500c600382e50042088c1b4803111ae28ec0018049006e28a40408a3101e600f607a8a04806f03c405540318042001c172838f06d21f1407b885d006e2b2436382f30dd200c401f8027003615c404c80390c9e) (ReplayFast.packedGroup 5 0x2c0028003052a168c007828d06a20ed2007c00f008e0014004802900b215cc83940298ae600a202cc25f010a00cc010c021005d003e002800b001a000c151804a80070004001859f001e15cc00280e90016167c02c83a321fd016607480052562167c2d181290c0603fc878855921fe1bec97182cb15024aa4126873d048a039c13c808b033e0194069400f9c1e092439540038ab2001400692b10b4612c409485730ae215d4418800b019e019c02c800100c2003c00140679062003406780590c06000451d89f514264a0c0708a0515024d72030c35100090086002801f040600fc1bd8020805b00b401040178c9e005a02dc0090009009e01380e28097008404b403587460012013c035001b002c033800900b6012c1d188e9071a009c01f82e5003601ac03085e516421a4444087af0ff201b4059800d096e18c4313849704de142c1fb81c30be24d7a036c2030045019e02d804b07460e3400482cb004e08542b8806d06be0d8c01f82e500d6019c2f2406d80960e8c036932904d101b6013804b0746016c2b8835100da000c7cc803f05ca084c8358ee5022e069c16d805c80db0c3c82d906b18a901ae01f82e500664f64066405b8ae6002c2be800900960e8c1c68027007e0b9400d822d00b6018651d93d900bd016e590887f1052080c700809c8097085470d836305960d84004802700b6018402582e480c3098c7d492a7232e2c7a02dc009004e00fc10a8e1b06c6012c1728395192e02cc02d904310fa1d840058c0500c2008a02dc3951476017c9ec800a809700fc540800b009628ec02f8a3116521b3419a8c050dd62c92025c05b013a01fc36683350095016e339864f00b5019e337883100ce01ac3a8887d0ec2301404e8397053e0cd45b7406b9476017c44985231409019e50780931486284a013c37b004e019c6d6930f0296239a033c37b001638441344027804e154c996402786f6002c10a8e7b1c2206cc01391bf04d1009e1bd81b31c22002c10a8e7b071a100c996822304d23844005800300120b541a482951d260adc835825901d20b940038027001e19dc3e787570ef622045ea88390d2e094c5ac920100ce24a409d4069a6460b92029c2230069012600f8096807b098c1e58212805b0a8c988800080330f1c16d83c4802f12dc436400996e60024172400d896e1252004c06920aa00342ba800b0afe021c13190510ab2154c0c483030996236c335928300120362006c00d04c600c400c400d8aea15fc13193810b02002c00b800d003200049668a3f168602e2013c01d06f1004e00e85ea801b1c04290400b93fe01ac00585610da2007439d88770fb6)) (q (ReplayFast.packedGroup 4 0x55c182905b0072017400c803b02fe003a00ac0050012004c02f862b110220e400680490806001c01a82e5159e4c8a009c005005e004c1a8801506f601040684015803600140048021005e004c1a88129071a007446b88d30c9e00fc013805304da21cc43b88390fb641a417281d3053e4d5c9b3803d25aa0004210817b02fa05fc805833106662fe490d8e770eda008c00a8779125206ba009c0050596005c00280131fc20344025802d04360a8c1b080010c2e435c82d84ed0c05004e00b80050012008450286d1002621dc3ed801d0036009c063802505ca020c14f9367007a00040bd9219254e180a012c017000a00240138021004a281436880130df6031c6f581c3006221cc41a8a81146219c437980511d6e13842f88a2913ea2ecc33285cf0c8201da012c017000a00240108a128037005c0028009003608b4010801b000a00240268a04804701e46274017802e009402f8023001b012400680048047005c012805f0ae2006c26c86f9000a175c31580891106151c2be8033004612dc0c4803b05ee165c2ae84eb160632ba012c009006d005e32785710036016c01b8025140a02dc897801d10ee1f6c32d803b0192252400b804305ca00ac4fa400f8c5622043fc87af072e0a7c05086770ae615c40368093270a02cc37880548007) (q (ReplayFast.packedGroup 3 0x600b80050012004c02f862b110220e43d78399001a19cc16583a30df60b9414f80012652003c9918629000e09ac36e8961016223e400a400f802e0014009800900be0e8c172829f00024ca400686fb0596012400c8007001e013a00cc6dd036a258447c933f002b155c2aa400f802e0014004801300be18ac44088390126005401f83a305ca4d5c00686fb053e000483585d32652007c1cc86f10ce61cc405080630b5e003c1b18bf91cee00445b7807917be05f403e8b911c45003e0098017000a002402f800d012618ac00a803f0df60e8c172829f000241ac2e99329059622143ed88830f1e012410a839906be) (ReplayFast.packedGroup 2 0x16005c00280090026024c02f8049001a1bc41cc82150002029c02282cb0df60d840018deb1b8a001c2f8869309ca00440f6817b00ae1e42003c017000a0024009805f0092085400080930c560b2c1b0800d0df6220441c8835073219cc6e6805100fe183c540800700d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30505 : (runProg 6 (evenMask 217) (s30505,get4 s30505 0) p30505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z6562,Z1789,Z1789⟩,Z2678⟩,⟨⟨(R u1 Z193 1),Z3884,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1169,Z5262,Z1169,Z1169⟩,⟨Z1970,Z6940,Z1970,Z1970⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z427 65),Z4230,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5673,Z1337,Z1337⟩,⟨(R Z2212 u47 47),(R (R Z7264 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1544,Z6030,Z1544,Z1544⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7643,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z4889 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),(R (R Z6671 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2721 53)⟩,⟨⟨Z258,(R (R Z4006 u14 14) u78 78),Z258,Z258⟩,⟨(R u32 Z1196 32),(R Z5308 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2011 111),(R (R Z7033 u64 64) u128 128),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2918 57)⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨(R u91 Z1386 91),(R Z5714 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2244,Z7364,Z2244,Z2244⟩,Z3098⟩,⟨⟨Z864,(R (R Z4783 u14 14) u78 78),Z864,Z864⟩,⟨(R u15 Z1573 15),Z6182,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2487 111),(R (R Z7711 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,(R Z5063 u106 106),Z1107,Z1107⟩,⟨(R Z1893 u45 45),Z6787,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u117 Z2745 117)⟩,⟨⟨Z334,(R (R (R Z4036 u14 14) u78 78) u120 120),Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z5528 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,(R (R Z7136 u64 64) u128 128),Z2058,Z2058⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z566 4),Z4551,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1430 91),(R (R Z5784 u106 106) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2287,Z7447,Z2287,Z2287⟩,Z3203⟩,⟨⟨Z916,(R (R Z4817 u14 14) u78 78),Z916,Z916⟩,⟨(R (R u32 Z1628 32) u64 64),Z6298,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2582,Z7782,Z2582,Z2582⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,Z5176,Z1128,Z1128⟩,⟨Z1946,Z6902,Z1946,Z1946⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z372 68),Z4142,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,Z5574,Z1310,Z1310⟩,⟨Z2138,(R (R Z7187 u64 64) u128 128),Z2138,Z2138⟩,(R u121 Z2977 121)⟩,⟨⟨(R u15 Z707 15),(R Z4694 u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1499 u125 125),Z5841,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2360,Z7510,Z2360,Z2360⟩,Z3331⟩,⟨⟨(R u4 Z984 4),(R (R Z4847 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨Z2639,(R (R Z7839 u64 64) u128 128),Z2639,Z2639⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1036 53),(R (R Z4870 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1815,Z6602,Z1815,Z1815⟩,Z2683⟩,⟨⟨(R u65 Z208 65),(R (R Z3978 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R (R Z5273 u106 106) u120 120),Z1176,Z1176⟩,⟨Z1974,(R (R Z6970 u64 64) u128 128),Z1974,Z1974⟩,(R u117 Z2845 117)⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R u91 Z1368 91),(R Z5689 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2220 111),(R (R Z7289 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3052⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4768 u14 14) u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6094,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2465,(R (R Z7659 u64 64) u128 128),Z2465,Z2465⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,(R (R Z4893 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u68 Z1853 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2725 53)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4010 u14 14) u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1205,(R (R Z5378 u106 106) u120 120),Z1205,Z1205⟩,⟨(R u111 Z2018 111),(R (R Z7052 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z529 91),Z4410,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1390 91),Z5723,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2253,(R (R Z7391 u64 64) u128 128),Z2253,Z2253⟩,Z3102⟩,⟨⟨Z887,(R (R (R Z4789 u14 14) u78 78) u106 106),Z887,Z887⟩,⟨(R u91 Z1597 91),Z6226,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2495,(R (R Z7732 u64 64) u128 128),Z2495,Z2495⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5081,Z1115,Z1115⟩,⟨(R u117 Z1907 117),(R (R Z6805 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u4 Z341 4),(R (R Z4040 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z5538 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R (R Z7162 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z581 68),(R Z4578 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z5798 u120 120),Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z7457,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6342,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2601,(R (R Z7790 u64 64) u128 128),Z2601,Z2601⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,Z5185,Z1151,Z1151⟩,⟨Z1951,Z6908,Z1951,Z1951⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z379 68),Z4162,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R Z5653 u106 106),Z1316,Z1316⟩,⟨Z2147,Z7193,Z2147,Z2147⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z713 15),(R Z4714 u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1504 32),Z5850,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u109 Z2377 109),Z7541,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3351⟩,⟨⟨(R u4 Z990 4),(R (R Z4852 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1738,Z6454,Z1738,Z1738⟩,⟨Z2660,(R (R Z7851 u64 64) u128 128),Z2660,Z2660⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R (R Z4874 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z6646,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2706⟩,⟨⟨(R u65 Z218 65),(R (R Z3985 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,(R Z5281 u120 120),Z1180,Z1180⟩,⟨Z1984,(R (R Z6991 u64 64) u128 128),Z1984,Z1984⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z462 u14 14),(R Z4274 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1374 91),Z5695,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2228 111),Z7298,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3075 u64 64)⟩,⟨⟨Z811,(R (R (R Z4774 u14 14) u78 78) u106 106),Z811,Z811⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6122,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z4897 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u68 Z1860 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2735 53)⟩,⟨⟨Z281,(R (R Z4022 u14 14) u78 78),Z281,Z281⟩,⟨(R (R Z1230 u96 96) u120 120),Z5397,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2030,Z7083,Z2030,Z2030⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z551 4),Z4490,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨Z2264,(R (R Z7410 u64 64) u128 128),Z2264,Z2264⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z895,(R (R Z4794 u14 14) u78 78),Z895,Z895⟩,⟨(R u32 Z1609 32),Z6242,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7740 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨Z1924,(R (R Z6847 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z351 4),(R (R Z4044 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5553,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),(R (R Z7172 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z589 68),Z4614,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5807 u120 120),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7474,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u91 Z961 91),(R (R Z4838 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1689 65),Z6366,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R (R Z7811 u64 64) u128 128),Z2608,Z2608⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3876,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,Z5226,Z1157,Z1157⟩,⟨Z1959,Z6921,Z1959,Z1959⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z392 1),Z4178,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,Z5661,Z1326,Z1326⟩,⟨Z2155,Z7220,Z2155,Z2155⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z722 15),(R (R Z4754 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1511 32),Z5958,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7576,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3357⟩,⟨⟨(R u68 Z1006 68),(R (R Z4856 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1762 u106 106),(R (R Z6490 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2666,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4885 u14 14) u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z6658,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2715 u120 120)⟩,⟨⟨(R Z249 u14 14),(R (R Z3994 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,Z5296,Z1186,Z1186⟩,⟨(R Z2003 u47 47),(R (R Z7015 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2882⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4298 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1378 91),(R Z5703 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2235,Z7337,Z2235,Z2235⟩,Z3088⟩,⟨⟨(R u65 Z840 65),(R (R Z4779 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6162,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u111 Z2481 111),Z7691,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,(R (R Z4901 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1865,Z6742,Z1865,Z1865⟩,(R u117 Z2740 117)⟩,⟨⟨(R Z329 u79 79),(R (R Z4031 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5406,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2040,Z7116,Z2040,Z2040⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z560 4),Z4506,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),Z5746,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2274,(R (R Z7433 u64 64) u128 128),Z2274,Z2274⟩,(R Z3180 u64 64)⟩,⟨⟨Z911,(R (R Z4798 u14 14) u78 78),Z911,Z911⟩,⟨(R u32 Z1617 32),Z6274,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,Z5163,Z1124,Z1124⟩,⟨Z1937,(R (R Z6880 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4048 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1296,(R Z5568 u120 120),Z1296,Z1296⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7178,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u109 Z644 109),Z4674,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,(R Z5813 u120 120),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z7485 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z976 4),(R (R Z4843 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z6402,Z1706,Z1706⟩,⟨Z2613,(R (R Z7826 u64 64) u128 128),Z2613,Z2613⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3880,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,(R Z5248 u106 106),Z1162,Z1162⟩,⟨Z1965,(R (R Z6931 u64 64) u128 128),Z1965,Z1965⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,(R Z5667 u106 106),Z1330,Z1330⟩,⟨Z2161,(R (R Z7247 u64 64) u128 128),Z2161,Z2161⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4759 u14 14) u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1525 u14 14),Z6006,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u111 Z2433 111),(R (R Z7632 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3375⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1776,(R (R Z6529 u64 64) u128 128),Z1776,Z1776⟩,Z2671,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1030 53),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1808,(R (R Z6566 u64 64) u128 128),Z1808,Z1808⟩,Z2679⟩,⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z5264 u120 120),Z1172,Z1172⟩,⟨Z1971,(R (R Z6945 u64 64) u128 128),Z1971,Z1971⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z428 65),Z4234,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5678,Z1338,Z1338⟩,⟨(R Z2215 u47 47),Z7272,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u32 Z777 32),(R (R Z4765 u14 14) u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6038,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2444 111),Z7646,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1076,Z1076⟩,⟨(R u4 Z1838 4),Z6674,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2722 53)⟩,⟨⟨Z264,(R (R Z4007 u14 14) u78 78),Z264,Z264⟩,⟨(R u32 Z1197 32),(R Z5309 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2012 111),(R (R Z7036 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u15 Z500 15),Z4394,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1387 91),Z5718,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2245,Z7365,Z2245,Z2245⟩,(R Z3099 u128 128)⟩,⟨⟨Z879,(R (R Z4785 u14 14) u78 78),Z879,Z879⟩,⟨(R u91 Z1590 91),Z6206,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2489 111),(R (R Z7722 u64 64) u128 128),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,Z5064,Z1110,Z1110⟩,⟨(R u117 Z1900 117),(R (R Z6792 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u4 Z335 4),(R (R Z4037 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5530,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2061,Z7138,Z2061,Z2061⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u68 Z574 68),(R Z4566 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1435,(R Z5786 u106 106),Z1435,Z1435⟩,⟨(R Z2289 u106 106),(R (R Z7452 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3204⟩,⟨⟨Z917,(R (R Z4819 u14 14) u78 78),Z917,Z917⟩,⟨(R (R u32 Z1629 32) u64 64),Z6318,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2585,Z7783,Z2585,Z2585⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,Z5177,Z1129,Z1129⟩,⟨Z1947,Z6905,Z1947,Z1947⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z373 68),Z4146,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R Z5582 u120 120),Z1311,Z1311⟩,⟨Z2140,Z7190,Z2140,Z2140⟩,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z708 15),Z4698,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1500,Z5842,Z1500,Z1500⟩,⟨Z2362,(R (R Z7511 u64 64) u128 128),Z2362,Z2362⟩,Z3337⟩,⟨⟨(R u4 Z986 4),(R (R Z4848 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1734,Z6442,Z1734,Z1734⟩,⟨Z2646,(R (R Z7842 u64 64) u128 128),Z2646,Z2646⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R (R Z4871 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1816,(R (R Z6626 u64 64) u128 128),Z1816,Z1816⟩,Z2684⟩,⟨⟨(R u65 Z212 65),(R (R Z3980 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,(R Z5275 u106 106),Z1177,Z1177⟩,⟨Z1975,Z6973,Z1975,Z1975⟩,(R u117 Z2846 117)⟩,⟨⟨Z440,Z4258,Z440,Z440⟩,⟨(R u91 Z1370 91),Z5691,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2221 111),(R (R Z7292 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3072⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4770 u14 14) u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6098 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2467,Z7661,Z2467,Z2467⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1087,Z1087⟩,⟨(R u68 Z1854 68),Z6694,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2726 53)⟩,⟨⟨Z277,(R (R (R Z4011 u14 14) u78 78) u106 106),Z277,Z277⟩,⟨Z1209,(R Z5379 u106 106),Z1209,Z1209⟩,⟨(R u111 Z2021 111),Z7070,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z541 u79 79),Z4414,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1391 91),Z5724,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2254,(R (R Z7394 u64 64) u128 128),Z2254,Z2254⟩,(R Z3103 u128 128)⟩,⟨⟨Z888,(R (R Z4790 u14 14) u78 78),Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6230 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2498,Z7735,Z2498,Z2498⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6823,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z2753⟩,⟨⟨(R u4 Z345 4),(R (R Z4041 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5539,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2077 u120 120),(R (R Z7166 u64 64) u128 128),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z583 68),(R Z4579 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,Z5800,Z1469,Z1469⟩,⟨Z2293,(R (R Z7460 u64 64) u128 128),Z2293,Z2293⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z942 u27 27),(R (R Z4823 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,(R (R Z6346 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2602,(R (R Z7793 u64 64) u128 128),Z2602,Z2602⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R Z5187 u120 120),Z1153,Z1153⟩,⟨Z1954,(R (R Z6916 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2789 117)⟩,⟨⟨Z384,Z4166,Z384,Z384⟩,⟨Z1317,Z5656,Z1317,Z1317⟩,⟨Z2149,Z7196,Z2149,Z2149⟩,(R u57 Z3001 57)⟩,⟨⟨(R u15 Z716 15),Z4722,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,Z5852,Z1505,Z1505⟩,⟨(R u109 Z2382 109),Z7542,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3352⟩,⟨⟨(R u68 Z999 68),(R (R Z4853 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1744,Z6470,Z1744,Z1744⟩,Z2661,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z4875 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R (R Z6650 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2707⟩,⟨⟨(R u65 Z219 65),(R (R Z3986 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,Z5283,Z1181,Z1181⟩,⟨(R Z1998 u47 47),(R (R Z7000 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2878⟩,⟨⟨Z464,(R Z4275 u106 106),Z464,Z464⟩,⟨(R u91 Z1375 91),Z5699,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,Z7301,Z2230,Z2230⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z4775 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1557 32),Z6142,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1097,Z1097⟩,⟨(R u68 Z1862 68),Z6733,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u15 Z301 15),(R (R Z4024 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1231 u120 120),(R Z5399 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2032,Z7087,Z2032,Z2032⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z554 4),Z4494,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),Z5736,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2266,(R (R Z7422 u64 64) u128 128),Z2266,Z2266⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z901,(R (R (R Z4795 u14 14) u78 78) u120 120),Z901,Z901⟩,⟨(R u32 Z1611 32),Z6246,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7747 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1120,(R (R Z5153 u106 106) u120 120),Z1120,Z1120⟩,⟨Z1928,(R (R Z6855 u64 64) u128 128),Z1928,Z1928⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z4045 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z7173,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z590 68),Z4619,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,Z5809,Z1479,Z1479⟩,⟨(R u111 (R u109 Z2325 109) 111),Z7475,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,(R Z3233 u64 64)⟩,⟨⟨Z966,(R (R (R Z4839 u14 14) u78 78) u106 106),Z966,Z966⟩,⟨(R u65 Z1692 65),Z6378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R (R Z7814 u64 64) u128 128),Z2609,Z2609⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨Z1961,Z6922,Z1961,Z1961⟩,(R u53 Z2808 53)⟩,⟨⟨(R u1 Z398 1),Z4182,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1327,Z5662,Z1327,Z1327⟩,⟨Z2157,Z7229,Z2157,Z2157⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4756 u14 14) u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u32 Z1513 32),Z5970,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z7577 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3359⟩,⟨⟨(R u68 Z1008 68),(R (R Z4857 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1763 u106 106),(R (R Z6491 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2667,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R Z4886 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z6666,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2716⟩,⟨⟨(R Z250 u14 14),(R (R Z3996 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1187 32),Z5297,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2007,(R (R Z7021 u64 64) u128 128),Z2007,Z2007⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z490 u106 106),Z4303,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1379 91),(R Z5704 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2239,(R (R Z7342 u64 64) u128 128),Z2239,Z2239⟩,Z3092⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R (R Z6166 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 Z2482 111),(R (R Z7696 u64 64) u128 128),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3801,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R (R Z4902 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1871,(R (R Z6747 u64 64) u128 128),Z1871,Z1871⟩,(R u117 Z2741 117)⟩,⟨⟨Z330,(R (R Z4032 u14 14) u78 78),Z330,Z330⟩,⟨Z1235,(R Z5412 u120 120),Z1235,Z1235⟩,⟨Z2044,(R (R Z7117 u64 64) u128 128),Z2044,Z2044⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z561 4),Z4530,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),(R Z5748 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z7438,Z2276,Z2276⟩,(R Z3181 u64 64)⟩,⟨⟨Z913,(R (R Z4814 u14 14) u78 78),Z913,Z913⟩,⟨(R u32 Z1618 32),Z6286,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2560,(R (R Z7765 u64 64) u128 128),Z2560,Z2560⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z5164,Z1125,Z1125⟩,⟨Z1939,(R (R Z6883 u64 64) u128 128),Z1939,Z1939⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z366 68),Z4122,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,Z5570,Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z7179,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u109 Z645 109),(R Z4678 u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1495 u125 125),Z5814,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7488 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u4 Z978 4),(R (R Z4844 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨Z2623,(R (R Z7832 u64 64) u128 128),Z2623,Z2623⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3881,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,Z5251,Z1163,Z1163⟩,⟨Z1966,Z6934,Z1966,Z1966⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z421 65),Z4210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5668 u106 106) u120 120),Z1334,Z1334⟩,⟨Z2189,(R (R Z7256 u64 64) u128 128),Z2189,Z2189⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z758,(R (R Z4761 u14 14) u78 78),Z758,Z758⟩,⟨Z1531,Z6010,Z1531,Z1531⟩,⟨(R u111 Z2435 111),Z7633,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3376⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1777,(R (R Z6530 u64 64) u128 128),Z1777,Z1777⟩,Z2672,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,Z6594,Z1813,Z1813⟩,Z2680⟩,⟨⟨(R u65 Z206 65),Z3886,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,Z5267,Z1174,Z1174⟩,⟨Z1972,Z6947,Z1972,Z1972⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z430 65),(R Z4238 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5687,Z1339,Z1339⟩,⟨(R u111 Z2216 111),(R (R Z7282 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4766 u14 14) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),Z6050,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z7651 u64 64) u128 128),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z4891 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u68 Z1848 68),Z6682,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2723 53)⟩,⟨⟨Z270,(R (R Z4008 u14 14) u78 78),Z270,Z270⟩,⟨(R u32 Z1200 32),Z5333,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,Z7038,Z2013,Z2013⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z517 u27 27),Z4398,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1388 91),Z5720,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2246,(R (R Z7369 u64 64) u128 128),Z2246,Z2246⟩,(R Z3100 u128 128)⟩,⟨⟨Z882,(R (R Z4787 u14 14) u78 78),Z882,Z882⟩,⟨(R u91 Z1592 91),Z6210,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2491,(R (R Z7726 u64 64) u128 128),Z2491,Z2491⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z5066,Z1113,Z1113⟩,⟨(R u117 Z1903 117),Z6794,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u4 Z339 4),(R (R Z4038 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5535,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2065,(R (R Z7144 u64 64) u128 128),Z2065,Z2065⟩,Z2946⟩,⟨⟨(R u68 Z577 68),(R Z4570 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1436,Z5796,Z1436,Z1436⟩,⟨(R Z2290 u106 106),Z7455,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z938 u27 27),(R (R Z4820 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6322,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2599,(R (R Z7786 u64 64) u128 128),Z2599,Z2599⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R Z5179 u120 120),Z1146,Z1146⟩,⟨Z1948,Z6906,Z1948,Z1948⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z377 68),(R Z4150 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1314,(R Z5583 u120 120),Z1314,Z1314⟩,⟨Z2141,Z7191,Z2141,Z2141⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z710 15),Z4702,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1501 32),(R Z5848 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2365,(R (R Z7521 u64 64) u128 128),Z2365,Z2365⟩,Z3339⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1735,(R (R Z6446 u64 64) u128 128),Z1735,Z1735⟩,⟨Z2649,(R (R Z7845 u64 64) u128 128),Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1817,Z6630,Z1817,Z1817⟩,Z2690⟩,⟨⟨(R u65 Z213 65),(R (R Z3982 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,Z5278,Z1178,Z1178⟩,⟨Z1976,Z6980,Z1976,Z1976⟩,(R u117 Z2847 117)⟩,⟨⟨Z450,Z4266,Z450,Z450⟩,⟨(R u91 Z1372 91),Z5692,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2222 111),Z7295,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4772 u14 14) u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨Z2469,(R (R Z7666 u64 64) u128 128),Z2469,Z2469⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4895 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R (R Z6698 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2729 53)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1211,(R Z5380 u106 106),Z1211,Z1211⟩,⟨(R u111 Z2023 111),Z7071,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 Z2929 57)⟩,⟨⟨Z546,Z4470,Z546,Z546⟩,⟨(R u91 Z1392 91),Z5732,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2255,(R (R Z7397 u64 64) u128 128),Z2255,Z2255⟩,(R Z3104 u128 128)⟩,⟨⟨Z889,(R (R Z4792 u14 14) u78 78),Z889,Z889⟩,⟨(R u32 Z1607 32),Z6234,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2506 u128 128),Z7736,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3831,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,Z5112,Z1117,Z1117⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6828 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4042 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5541,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2078,Z7168,Z2078,Z2078⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z586 68),(R Z4582 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,Z5801,Z1470,Z1470⟩,⟨(R Z2294 u106 106),(R (R Z7467 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u91 Z954 91),(R (R Z4824 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R (R Z7796 u64 64) u128 128),Z2606,Z2606⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1154,(R Z5188 u120 120),Z1154,Z1154⟩,⟨Z1955,Z6917,Z1955,Z1955⟩,(R Z2805 u120 120)⟩,⟨⟨Z387,Z4170,Z387,Z387⟩,⟨Z1319,Z5657,Z1319,Z1319⟩,⟨Z2151,Z7197,Z2151,Z2151⟩,(R u57 Z3002 57)⟩,⟨⟨(R u15 Z717 15),(R (R Z4751 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1507,(R Z5864 u120 120),Z1507,Z1507⟩,⟨Z2388,(R (R Z7556 u64 64) u128 128),Z2388,Z2388⟩,Z3353⟩,⟨⟨(R u68 Z1002 68),(R (R Z4854 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1760 u106 106),Z6486,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2663,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R Z4883 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z6654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2713 u120 120)⟩,⟨⟨Z225,(R (R Z3987 u14 14) u78 78),Z225,Z225⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨(R Z2001 u47 47),Z7004,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z466 u14 14),Z4290,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1376 91),Z5700,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u111 Z2233 111),Z7302,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3086⟩,⟨⟨(R u1 Z817 1),(R (R Z4777 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6146,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7684 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨(R u68 Z1863 68),Z6734,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2737 117)⟩,⟨⟨Z323,(R (R Z4026 u14 14) u78 78),Z323,Z323⟩,⟨(R (R Z1232 u96 96) u120 120),Z5401,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2033,Z7091,Z2033,Z2033⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z555 4),(R Z4498 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),Z5737,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2267,Z7425,Z2267,Z2267⟩,Z3158⟩,⟨⟨Z903,(R (R Z4796 u14 14) u78 78),Z903,Z903⟩,⟨(R u32 Z1612 32),Z6266,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7753 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1122,Z5158,Z1122,Z1122⟩,⟨Z1933,(R (R Z6862 u64 64) u128 128),Z1933,Z1933⟩,(R u53 Z2758 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4046 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,Z5566,Z1288,Z1288⟩,⟨(R Z2082 u120 120),Z7176,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z592 68),(R Z4658 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,Z5810,Z1481,Z1481⟩,⟨(R u111 (R u109 Z2332 109) 111),(R (R Z7478 u64 64) u128 128),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z970,(R (R Z4840 u14 14) u78 78),Z970,Z970⟩,⟨(R u65 Z1694 65),Z6394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R (R Z7817 u64 64) u128 128),Z2610,Z2610⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3878,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,(R u53 Z2809 53)⟩,⟨⟨(R u1 Z401 1),Z4190,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1328,(R Z5663 u106 106),Z1328,Z1328⟩,⟨Z2159,Z7232,Z2159,Z2159⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4757 u14 14) u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u32 Z1515 32),Z5974,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z7587 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3372⟩,⟨⟨(R u68 Z1010 68),(R (R Z4858 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1764 u106 106),Z6514,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2668,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R (R Z4887 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),(R (R Z6669 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2717 u120 120)⟩,⟨⟨Z251,(R (R Z4002 u14 14) u78 78),Z251,Z251⟩,⟨(R u32 Z1190 32),Z5298,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2008 111),(R (R Z7026 u64 64) u128 128),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4306,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1381 91),Z5707,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R (R Z7352 u64 64) u128 128),Z2242,Z2242⟩,Z3093⟩,⟨⟨(R u65 Z845 65),(R (R Z4781 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z6174,Z1568,Z1568⟩,⟨(R u111 Z2484 111),Z7699,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,(R (R Z4903 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u53 Z1874 53),(R (R Z6763 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2742 117)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4033 u14 14) u78 78) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1242 57),Z5521,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R (R Z7127 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z563 4),(R Z4538 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1424 91),Z5750,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,(R (R Z7443 u64 64) u128 128),Z2278,Z2278⟩,(R Z3182 u64 64)⟩,⟨⟨Z914,(R (R Z4815 u14 14) u78 78),Z914,Z914⟩,⟨(R u32 Z1620 32),(R (R Z6290 u64 64) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,(R (R Z7768 u64 64) u128 128),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,Z5172,Z1126,Z1126⟩,⟨Z1942,(R (R Z6900 u64 64) u128 128),Z1942,Z1942⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z367 68),Z4126,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z5571,Z1302,Z1302⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7182,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4683,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1496 u125 125),Z5838,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2348,Z7495,Z2348,Z2348⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1720,Z6410,Z1720,Z1720⟩,⟨Z2634,Z7833,Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3882,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1164,Z5256,Z1164,Z1164⟩,⟨Z1967,Z6935,Z1967,Z1967⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z422 65),(R Z4214 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R Z5670 u106 106),Z1335,Z1335⟩,⟨Z2198,Z7259,Z2198,Z2198⟩,(R u121 Z3036 121)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4762 u14 14) u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7637,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3380⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1782,Z6538,Z1782,Z1782⟩,Z2675,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1033 53),(R (R Z4869 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1814,(R (R Z6598 u64 64) u128 128),Z1814,Z1814⟩,Z2681⟩,⟨⟨(R u65 Z207 65),Z3907,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R Z5270 u106 106),Z1175,Z1175⟩,⟨Z1973,(R (R Z6958 u64 64) u128 128),Z1973,Z1973⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z431 65),Z4242,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,Z5688,Z1340,Z1340⟩,⟨Z2219,(R (R Z7286 u64 64) u128 128),Z2219,Z2219⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4767 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6078,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2454,Z7658,Z2454,Z2454⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z4892 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u68 Z1851 68),(R (R Z6685 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2724 53)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4009 u14 14) u78 78) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1202 32),Z5334,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z7042,Z2016,Z2016⟩,(R u57 Z2922 57)⟩,⟨⟨Z523,(R Z4406 u120 120),Z523,Z523⟩,⟨(R u91 Z1389 91),Z5722,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2248,(R (R Z7387 u64 64) u128 128),Z2248,Z2248⟩,(R Z3101 u128 128)⟩,⟨⟨Z885,(R (R Z4788 u14 14) u78 78),Z885,Z885⟩,⟨Z1594,Z6214,Z1594,Z1594⟩,⟨Z2493,(R (R Z7729 u64 64) u128 128),Z2493,Z2493⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5071,Z1114,Z1114⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6800,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4039 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z5536,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R (R Z7151 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4574 u106 106) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1446 u96 96),Z5797,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2291 u106 106),Z7456,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z940,(R (R Z4821 u14 14) u78 78),Z940,Z940⟩,⟨(R (R u32 Z1631 32) u64 64),Z6330,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2600,Z7787,Z2600,Z2600⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1150,(R Z5183 u120 120),Z1150,Z1150⟩,⟨Z1950,Z6907,Z1950,Z1950⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z378 68),Z4154,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,Z5585,Z1315,Z1315⟩,⟨Z2145,Z7192,Z2145,Z2145⟩,Z2999⟩,⟨⟨(R u15 Z711 15),Z4707,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1502 32),(R Z5849 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u109 Z2376 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3341⟩,⟨⟨(R u4 Z989 4),(R (R Z4850 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1736,Z6450,Z1736,Z1736⟩,⟨Z2659,(R (R Z7848 u64 64) u128 128),Z2659,Z2659⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R (R Z4873 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,Z2694⟩,⟨⟨(R u65 Z214 65),(R (R Z3984 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,Z5279,Z1179,Z1179⟩,⟨Z1977,(R (R Z6981 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z461 u14 14),Z4270,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1373 91),Z5693,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,Z7296,Z2224,Z2224⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4773 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1555 32),Z6110,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,(R (R Z7672 u64 64) u128 128),Z2472,Z2472⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z1090,(R (R Z4896 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R (R Z6710 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z280 u78 78),(R (R Z4016 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1229 u96 96),Z5383,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2026,(R (R Z7081 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z548 4),Z4486,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),(R Z5734 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2258,Z7399,Z2258,Z2258⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z890,(R (R Z4793 u14 14) u78 78),Z890,Z890⟩,⟨(R u32 Z1608 32),Z6238,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7737,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z5131,Z1118,Z1118⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z347 4),(R (R Z4043 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5552,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2079 u120 120),(R (R Z7169 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z587 68),Z4613,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,Z5802,Z1471,Z1471⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z7473 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3211⟩,⟨⟨(R u91 Z958 91),(R (R Z4825 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u1 Z1666 1),Z6358,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,(R (R Z7807 u64 64) u128 128),Z2607,Z2607⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,Z5201,Z1155,Z1155⟩,⟨Z1957,Z6920,Z1957,Z1957⟩,Z2806⟩,⟨⟨(R u1 Z389 1),(R Z4174 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,Z5660,Z1325,Z1325⟩,⟨Z2154,(R (R Z7201 u64 64) u128 128),Z2154,Z2154⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z719 15),(R (R Z4752 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1509,(R Z5869 u120 120),Z1509,Z1509⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7566 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3355⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,(R (R Z6489 u64 64) u128 128),Z1761,Z1761⟩,Z2665,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R (R Z4884 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z6657,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2714 u120 120)⟩,⟨⟨Z228,(R (R Z3988 u14 14) u78 78),Z228,Z228⟩,⟨(R u32 Z1184 32),(R Z5294 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2002 u47 47),(R (R Z7008 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z487 u78 78),Z4291,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z5701,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2234 111),(R (R Z7306 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3087⟩,⟨⟨(R u1 Z819 1),(R (R Z4778 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1562 32),Z6150,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1100,Z1100⟩,⟨(R u68 Z1864 68),Z6740,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2738 117)⟩,⟨⟨(R Z328 u79 79),(R (R Z4027 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5402,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2038,(R (R Z7106 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z557 4),Z4502,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1412 32),(R Z5739 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2268,Z7428,Z2268,Z2268⟩,(R Z3179 u64 64)⟩,⟨⟨Z908,(R (R Z4797 u14 14) u78 78),Z908,Z908⟩,⟨(R u32 Z1614 32),Z6270,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,(R Z5161 u120 120),Z1123,Z1123⟩,⟨Z1935,(R (R Z6873 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4047 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1290,Z5567,Z1290,Z1290⟩,⟨(R u57 Z2086 57),Z7177,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2955 57)⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨Z1485,(R Z5812 u120 120),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z7482 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z973 4),(R (R Z4842 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R (R Z6398 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z7822 u64 64) u128 128),Z2611,Z2611⟩,Z3616⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z1161,Z5247,Z1161,Z1161⟩,⟨Z1964,Z6926,Z1964,Z1964⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,(R Z5665 u106 106),Z1329,Z1329⟩,⟨Z2160,(R (R Z7237 u64 64) u128 128),Z2160,Z2160⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z4758 u14 14) u78 78) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨(R u111 Z2432 111),(R (R Z7596 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3373⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z6526,Z1765,Z1765⟩,Z2670,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z4888 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),(R (R Z6670 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2718 u120 120)⟩,⟨⟨(R Z254 u14 14),(R (R Z4005 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5299 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R (R Z7030 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4374,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),(R Z5710 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,(R (R Z7361 u64 64) u128 128),Z2243,Z2243⟩,Z3094⟩,⟨⟨Z859,(R (R Z4782 u14 14) u78 78),Z859,Z859⟩,⟨(R u15 Z1569 15),Z6178,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 Z2485 111),(R (R Z7704 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z5062,Z1105,Z1105⟩,⟨(R u53 Z1887 53),Z6781,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4034 u14 14) u78 78) u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1253 57),Z5525,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,Z7132,Z2056,Z2056⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1429 91),(R (R Z5770 u106 106) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2285,Z7444,Z2285,Z2285⟩,Z3183⟩,⟨⟨Z915,(R (R (R Z4816 u14 14) u78 78) u106 106),Z915,Z915⟩,⟨(R u32 Z1623 32),Z6294,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,(R (R Z7775 u64 64) u128 128),Z2581,Z2581⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5174 u120 120),Z1127,Z1127⟩,⟨Z1945,Z6901,Z1945,Z1945⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z371 68),Z4134,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R Z5573 u120 120),Z1305,Z1305⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7183,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z706 15),Z4686,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1498 u125 125),(R Z5839 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2359,Z7502,Z2359,Z2359⟩,Z3317⟩,⟨⟨(R u4 Z982 4),(R (R Z4846 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1726,Z6414,Z1726,Z1726⟩,⟨Z2635,(R (R Z7836 u64 64) u128 128),Z2635,Z2635⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3883,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,Z5261,Z1165,Z1165⟩,⟨Z1968,Z6937,Z1968,Z1968⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z424 65),Z4226,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5671 u106 106),Z1336,Z1336⟩,⟨(R Z2210 u47 47),Z7260,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4763 u14 14) u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1535,(R (R Z6026 u64 64) u128 128),Z1535,Z1535⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z7642 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3412⟩,⟨⟨Z1023,(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),Z1023,Z1023⟩,⟨Z1787,Z6546,Z1787,Z1787⟩,Z2677,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30505 ok30505)
