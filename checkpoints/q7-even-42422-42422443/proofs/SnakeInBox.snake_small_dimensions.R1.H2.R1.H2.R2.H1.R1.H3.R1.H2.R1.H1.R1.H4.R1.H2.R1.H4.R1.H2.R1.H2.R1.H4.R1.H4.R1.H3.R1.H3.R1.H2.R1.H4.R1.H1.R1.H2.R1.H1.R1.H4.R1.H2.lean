import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s26888 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 112162668904506) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 6493929530858903093260) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 7969849227131725791292) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 1089620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 1022398488668962828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 7305703364793423233038) (lf 130306960629901) (lf 130306960629901)) (lf 1728691)) (node (node (lf 12013707411) (lf 10604232788) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 1022425977131155478) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 7674584207470803320854) (lf 65427317907527) (lf 65427317907527)) (lf 3293461)) (node (node (lf 14698373275) (lf 112161863598126) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1022425979412856888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 8117423166527531106340) (lf 1826911) (lf 1826911)) (lf 3227973))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 117661435084876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 8117315066942334484492) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 8117459209618201296958) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 786439) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1130524462145044492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 7969930266636251168782) (lf 13624729743) (lf 13624729743)) (lf 2023639)) (node (node (lf 810731505810817156) (lf 15436333158) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286613) (lf 1022425977399590938) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 7969840199041750106134) (lf 135804653068439) (lf 135804653068439)) (lf 3293473)) (node (node (lf 14832607373) (lf 11677974574) (lf 14832607373) (lf 14832607373)) (node (lf 1548461) (lf 1022435875286089788) (lf 1548461) (lf 1548461)) (node (lf 6510338129) (lf 7969849215037097885734) (lf 6510338129) (lf 6510338129)) (lf 3342673))) (node (node (node (lf 188423) (lf 95661135872007) (lf 188423) (lf 188423)) (node (lf 335909) (lf 119861129461846) (lf 335909) (lf 335909)) (node (lf 6107537483) (lf 8117423153333391573004) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 8191327260602071187536) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 1089662) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 1022435872199081998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 6789194534027151147028) (lf 62128917192721) (lf 62128917192721)) (lf 14093884496544365527102)) (node (node (lf 1677910037) (lf 837764096207568940) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 1022431475628900388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 8191345243114743496726) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3440943)) (node (node (lf 855771350710796430) (lf 119858847760436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819308721) (lf 1022435875822960708) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076771388835266596) (lf 8191201142220318539824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755))) (node (node (node (lf 598057) (lf 442373) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 14630764634) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 8191029986742780477454) (lf 51132727140365) (lf 51132727140365)) (lf 679987)) (node (node (lf 401425) (lf 981883685417205812) (lf 401425) (lf 401425)) (node (lf 8781505959233624260750) (lf 1022435872601735188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 7674701299961603538964) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 972878684850667668) (lf 11543756844) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1405154423445192728) (lf 1022418282294476848) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733439131) (lf 6936723459416915230756) (lf 121510733439131) (lf 121510733439131)) (lf 3277113)) (node (node (lf 11476983971) (lf 13690830902) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022438076188426328) (lf 1613893) (lf 1613893)) (node (lf 7584145509) (lf 7010609525898806263864) (lf 7584145509) (lf 7584145509)) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 8412679170193105797178) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8117243009348296425484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 8117450201319434911804) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 14362001413) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 1022408384273760268) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 8191147080333092323342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852433461)) (node (node (lf 14161207443) (lf 14362591318) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1022438071759241238) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 7674593214670058078230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227927)) (node (node (lf 120409073868947) (lf 963865985285799982) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 1130524465097834552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 8191327236412815376420) (lf 69825364451415) (lf 69825364451415)) (lf 3211591))) (node (node (node (lf 1597603) (lf 126454441500774) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 126457528238156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 7305703363693911605260) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 8191291221909447508030) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270329483268) (lf 125351842578439) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 1022401787338113038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 8191345238716696985614) (lf 16040648847) (lf 16040648847)) (lf 2007257)) (node (node (lf 10256777027746147745798) (lf 1294462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337380) (lf 1022438072027676698) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 7969849206241004863510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227941)) (node (node (lf 120958896783500) (lf 8043618184630142189620) (lf 120958896783500) (lf 120958896783500)) (node (lf 69823216705591) (lf 1130525564877914172) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 8117504232420335550502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490133))) (node (node (node (lf 1237127) (lf 11677319173) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 125358687682646) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 8117504218126684389388) (lf 1679563) (lf 1679563)) (lf 7584211025)) (node (node (lf 10671480971) (lf 1026915283644481580) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 1022399588717477908) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 8191147083631627206676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3227907)) (node (node (lf 204821) (lf 11543412780) (lf 204821) (lf 204821)) (node (lf 34638441930791) (lf 1022413883576811558) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374549144) (lf 7010555466210603302938) (lf 119311374549144) (lf 119311374549144)) (lf 3244337)) (node (node (lf 999903581552427150) (lf 12080382004) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548473) (lf 1130525565414785092) (lf 1548473) (lf 1548473)) (node (lf 1062975421309026468) (lf 8191210149419573297200) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162463))) (node (node (node (lf 1384583) (lf 1026922976333217799) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 15435874400) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 8117261024846317568014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007267)) (node (node (lf 11879456911) (lf 126454441230390) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688721) (lf 1130525562193559572) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972254741) (lf 7305793440084505690132) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 1270046982567772170) (lf 98967723868206) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622761) (lf 1022424879364341808) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 7010555471708161441828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440955)) (node (node (lf 1351717) (lf 14362001462) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1022439175968505948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584129065) (lf 7674701319752812838968) (lf 7584129065) (lf 7584129065)) (lf 3260777)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 102263037886522) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7231862344203410636812) (lf 15503794375) (lf 15503794375)) (node (lf 1958091) (lf 8117504244514963456060) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 14630469637) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 1022420478901846028) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415695) (lf 7674692289463813898254) (lf 14027415695) (lf 14027415695)) (lf 2023543)) (node (node (lf 1220629) (lf 14631026778) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1022407285701640218) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 7674638250666331865110) (lf 122610110881991) (lf 122610110881991)) (lf 3162395)) (node (node (lf 12684845205) (lf 981880384734838830) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 882808887701962812) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 7010555472807673069606) (lf 14967070935) (lf 14967070935)) (lf 3342663))) (node (node (node (lf 303109) (lf 1294343) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 1026940568519524436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 729161) (lf 8191147079233580695564) (lf 729161) (lf 729161)) (node (lf 15906480301) (lf 7674737355146901635140) (lf 15906480301) (lf 15906480301))) (node (node (lf 11611021453) (lf 15435874311) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 1130500273023090702) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 8117243013746342936596) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1040507)) (node (node (lf 118208171548823) (lf 783720901618548780) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996995733) (lf 1130494776941264932) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 8191237156723686408214) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 122606218076311) (lf 8486421107193269551156) (lf 122606218076311) (lf 122606218076311)) (node (lf 1432213954964668462) (lf 1130517868430622782) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 811043) (lf 6936804530807277813808) (lf 811043) (lf 811043)) (lf 3178841))) (node (node (node (lf 204807) (lf 963869282075574277) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 14362329174) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 6493920524759159963662) (lf 1663171) (lf 1663171)) (lf 974965)) (node (node (lf 1187857) (lf 810743601041932334) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 1130500273425743892) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 7674674278363839266836) (lf 1728595) (lf 1728595)) (lf 3416479)) (node (node (lf 729113) (lf 119858310889516) (lf 729113) (lf 729113)) (node (lf 34638307581975) (lf 1022421580158320678) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 8117414153830718210074) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424565)) (node (node (lf 19328139288) (lf 1026919679543509044) (lf 19328139288) (lf 19328139288)) (node (lf 4765294659) (lf 1130524466037358662) (lf 4765294659) (lf 4765294659)) (node (lf 7986798663) (lf 8117459201921619902512) (lf 7986798663) (lf 7986798663)) (lf 3408225))) (node (node (node (lf 1384581) (lf 12482723847) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 126459138850916) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 7969732108252646506510) (lf 121510062301381) (lf 121510062301381)) (lf 2023651)) (node (node (lf 14027202705) (lf 102265185370170) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 1022413882503069718) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632852) (lf 8191291198819703324692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211535)) (node (node (lf 10671579283) (lf 95663954509870) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399003) (lf 1022438073504071728) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 7010591500505180471332) (lf 1810525) (lf 1810525)) (lf 3178813)) (node (node (lf 88253503491431971867082756) (lf 786486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 6936615359831718608908) (lf 125907571876035) (lf 125907571876035)) (node (lf 892971) (lf 8117459206319666413624) (lf 892971) (lf 892971)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 12483166266) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 6494001588452941152268) (lf 15503909063) (lf 15503909063)) (node (lf 2056395) (lf 8191345264005464424508) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 126450683084807) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 1022431474018287628) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845521) (lf 7969849201842958352398) (lf 16040845521) (lf 16040845521)) (lf 7986798679)) (node (node (lf 10182981044251920580612) (lf 10604232800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482805) (lf 846761398985261082) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 7305739397988488773654) (lf 135804250415255) (lf 135804250415255)) (lf 3178785)) (node (node (lf 14832607387) (lf 125356003328046) (lf 14832607387) (lf 14832607387)) (node (lf 12685107381) (lf 936852083230507068) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982622) (lf 8117396146029278461990) (lf 122610177982622) (lf 122610177982622)) (lf 3490125))) (node (node (node (lf 1351813) (lf 94565516541959) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 15435874388) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 7969840193544191967244) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 8191345268403510935620) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 917511) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1022420479036063758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (lf 2056379)) (node (node (lf 963853893275631750) (lf 1035922479140749356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 1022420480512458788) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 8117504223624242528278) (lf 53332287332425) (lf 53332287332425)) (lf 3375405)) (node (node (lf 105014031999119) (lf 8043744285419708792884) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 1130524465500487742) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 8191183127821809025072) (lf 1859747) (lf 1859747)) (lf 3293529))) (node (node (node (lf 204817) (lf 12080021511) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 125358956118106) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 6124994650483552600078) (lf 14698504331) (lf 14698504331)) (lf 974931)) (node (node (lf 5435957263) (lf 95668115734574) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 1022424877485293588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 7231970434992514236436) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 14563877015) (lf 125355869110316) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1022435873809694758) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 8117504225823265783834) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473719)) (node (node (lf 2617548835) (lf 981886979388424246) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1022438075651555408) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 8191291214212866113584) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461))) (node (node (node (lf 1646737) (lf 13691297868) (lf 1646737) (lf 1646737)) (node (lf 33538393350181) (lf 15436071014) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 7305658328797149446158) (lf 121510062301325) (lf 121510062301325)) (lf 2056403)) (node (node (lf 1812111379) (lf 112160790020172) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 846759199962005526) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 7674539171474529533974) (lf 52232775721031) (lf 52232775721031)) (lf 3326223)) (node (node (lf 12550627475) (lf 95665967775790) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 846777891659677752) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767885) (lf 7010609514903689986084) (lf 53332555767885) (lf 53332555767885)) (lf 3359043)) (node (node (lf 99517413499043) (lf 15435874358) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 6051198665889813790732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 8117540271112959230008) (lf 811083) (lf 811083)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1026922976333430842) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 7305586270103599759372) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 8117423179721670639676) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 688135) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1022399588180606988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132676) (lf 7674638246268285353998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 981902377114878038) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 1022431474689376278) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 7969732112650693017622) (lf 52232641372183) (lf 52232641372183)) (lf 3326229)) (node (node (lf 102815008776339) (lf 11677630510) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1022431476971077688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 7969930278730879074340) (lf 53332690034775) (lf 53332690034775)) (lf 3293509))) (node (node (node (lf 1597579) (lf 126452897726469) (lf 1597579) (lf 1597579)) (node (lf 96218610196643) (lf 119860458373196) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 6789194529629104635916) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 8191246185913173721150) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 1106016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 1022439170599796748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966939791) (lf 8117504219226196017166) (lf 14966939791) (lf 14966939791)) (lf 16577781975)) (node (node (lf 1237015) (lf 126454441427046) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1022431474957811738) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 8117414151631694954518) (lf 135804116066455) (lf 135804116066455)) (lf 3326241)) (node (node (lf 103364428988556) (lf 981883680853508148) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685058221) (lf 990895278759051324) (lf 12685058221) (lf 12685058221)) (node (lf 6510321753) (lf 8117423167627042734118) (lf 6510321753) (lf 6510321753)) (lf 3375445))) (node (node (node (lf 319495) (lf 95666571755566) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 1026938369496318038) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 7674728317161321299980) (lf 5167996939) (lf 5167996939)) (node (lf 1958119) (lf 8191345275000580702288) (lf 1958119) (lf 1958119))) (node (node (lf 10671497359) (lf 1032199) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510375) (lf 1022438071222370318) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 6936768486617095995412) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 115457101795695841518534718)) (node (node (lf 204823) (lf 102266124582956) (lf 204823) (lf 204823)) (node (lf 9002857884217955877012) (lf 1022435873675477028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210304249880) (lf 7969732114849716273178) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3457327)) (node (node (lf 999886538786652302) (lf 981883683269722164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564857) (lf 1022438074846249028) (lf 1564857) (lf 1564857)) (node (lf 134705543946405) (lf 7674701315354766327856) (lf 134705543946405) (lf 134705543946405)) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 1089590) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 125351842578528) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 6125012664882062114830) (lf 51132458639373) (lf 51132458639373)) (lf 111830139851395718072385586)) (node (node (lf 663569) (lf 12080889908) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 1022438071625023508) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 7969849205141493235732) (lf 981902380672499858) (lf 981902380672499858)) (lf 3326217)) (node (node (lf 1269787) (lf 810743594062610478) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 846773493613166640) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066907) (lf 7969741127546529169444) (lf 122610245066907) (lf 122610245066907)) (lf 3309881)) (node (node (lf 12013854883) (lf 688182) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1130524467245318232) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584145481) (lf 7674692312553558081592) (lf 7584145481) (lf 7584145481)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 117660227125306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504451858438) (lf 8191029985643268849676) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941675) (lf 7969885255928744820796) (lf 1941675) (lf 1941675))) (node (node (lf 5033271307) (lf 14362386518) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 1022413881831981068) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 7674674275065304383502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007269)) (node (node (lf 12013756563) (lf 117658348404822) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1130524462816133142) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 8117315072439892623382) (lf 122610110882003) (lf 122610110882003)) (lf 3277079)) (node (node (lf 120409073868939) (lf 117659421818926) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 1022439173552586808) (lf 1548349) (lf 1548349)) (node (lf 1576312652513886294) (lf 8191345250811324891172) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 10604118023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 13691125836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 598085) (lf 7674638245168773726220) (lf 598085) (lf 598085)) (node (lf 7315693613) (lf 8117540274411494113342) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988683) (lf 15301910628) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 1022407284896333838) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 6789077440436839301140) (lf 16040845455) (lf 16040845455)) (lf 2007225)) (node (node (lf 84023517546404981246148614) (lf 783720896786710572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 1022439171539320858) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 8117423158830949711894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260709)) (node (node (lf 120958896734348) (lf 102266661453876) (lf 120958896734348) (lf 120958896734348)) (node (lf 69823216705583) (lf 1022424880303865918) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 8117540261217354580006) (lf 827491) (lf 827491)) (lf 3408215))) (node (node (node (lf 1368199) (lf 11678031918) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 1026938371241181270) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 8117540246923703418892) (lf 13758980291) (lf 13758980291)) (lf 7584210993)) (node (node (lf 11745222795) (lf 1035922482899238956) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 1022407285298987028) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 6936804515414115024916) (lf 14027432137) (lf 14027432137)) (lf 3260675)) (node (node (lf 3825410069) (lf 8043744281021662281772) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 1022418281623388198) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 8117360110635189665818) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 8191210140077751713934) (lf 98964503003188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548465) (lf 1022431477910601798) (lf 1548465) (lf 1548465)) (node (lf 1099004218327990436) (lf 7305793455477668479024) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244383))) (node (node (node (lf 1646727) (lf 102262098051079) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 126452293746784) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 6493992582353198022670) (lf 114912724082829) (lf 114912724082829)) (lf 2007251)) (node (node (lf 14026940559) (lf 10604118070) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672361) (lf 1022401787874983958) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 8117459186528457113620) (lf 51132995510293) (lf 51132995510293)) (lf 3293453)) (node (node (lf 1270064574753816586) (lf 810743598894448686) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1515689) (lf 1022425978875985968) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 7969786163542802956324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473723)) (node (node (lf 55528894275619) (lf 117656200593462) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1130525567025397852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621351947657871400) (lf 8117423177522647384120) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 8486529196882861523002) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036163) (lf 7305649320498383061004) (lf 14430036163) (lf 14430036163)) (node (lf 1958059) (lf 8191291220809935880252) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 14630838362) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1022421578413490188) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966988999) (lf 7969840194643703595022) (lf 14966988999) (lf 14966988999)) (lf 8523800679)) (node (node (lf 46732801122323) (lf 119857371660378) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 1022408385213284378) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 8117360108436166410262) (lf 135804653084887) (lf 135804653084887)) (lf 3195163)) (node (node (lf 14832328853) (lf 11677728814) (lf 14832328853) (lf 14832328853)) (node (lf 12685107373) (lf 1022424880169648188) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 8117360117232259432486) (lf 122610245099679) (lf 122610245099679)) (lf 3375437))) (node (node (node (lf 565253) (lf 1294471) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 14630469716) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 7969822179145682452492) (lf 13490512069) (lf 13490512069)) (node (lf 130307430383788) (lf 8117459212916736180292) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994319) (lf 1022418280012775438) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 6493992585651732906004) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1007707)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 1022413883442593828) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 7674737329858134196246) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 105014032031887) (lf 112162266251316) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 972881979761164350) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 7010591507102250238000) (lf 1876195) (lf 1876195)) (lf 3211609))) (node (node (node (lf 335879) (lf 1035926877187244039) (lf 335879) (lf 335879)) (node (lf 12416589993) (lf 1026940568519573594) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 7231790287708884205582) (lf 1794251) (lf 1794251)) (lf 958563)) (node (node (lf 1140973581) (lf 95668115259438) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 1022418280415428628) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 7969822183543728963604) (lf 5839167571) (lf 5839167571)) (lf 3514795)) (node (node (lf 5973155865) (lf 981879285223211052) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 1022424878693253158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 8117423161029972967450) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473717)) (node (node (lf 19328139280) (lf 126455917625396) (lf 19328139280) (lf 19328139280)) (node (lf 97322144410151951708749891) (lf 1022439174492110918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6912794663) (lf 8191246178216592326704) (lf 6912794663) (lf 6912794663)) (lf 3440993))) (node (node (node (lf 1646725) (lf 112159246516300) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 15301738596) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 8117306060842591354894) (lf 130306155323589) (lf 130306155323589)) (lf 2023635)) (node (node (lf 936845489248256140) (lf 102265185501242) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11216124826914795126800) (lf 1130500273559961622) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726246480931749908) (lf 8117540251321749930004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244303)) (node (node (lf 10671579275) (lf 1035923578652377134) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487963) (lf 1130524464560963632) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 7674674287159932289060) (lf 53332555817045) (lf 53332555817045)) (lf 3309887)) (node (node (lf 88255274378863047984037892) (lf 8456503350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 7674485122781442850828) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 7969930289725995352120) (lf 909411) (lf 909411)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12483280954) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 7010510422517748121612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 7305793463174249873470) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 7516979207) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 1130517865075179532) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988943) (lf 8117423154432903200782) (lf 14966988943) (lf 14966988943)) (lf 7986798647)) (node (node (lf 10182981059645284720644) (lf 1035953269224816740) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286643) (lf 1022420479841370138) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631447) (lf 7674674279463350894614) (lf 122609976631447) (lf 122609976631447)) (lf 3211553)) (node (node (lf 12684796045) (lf 1035923579323858990) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 1022431477239513148) (lf 12685107373) (lf 12685107373)) (node (lf 6510338141) (lf 7010609516003201613862) (lf 6510338141) (lf 6510338141)) (lf 3178833))) (node (node (node (lf 1613957) (lf 11543085061) (lf 1613957) (lf 1613957)) (node (lf 335911) (lf 917588) (lf 335911) (lf 335911)) (node (lf 14564270277) (lf 8117414146134136815628) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 7969930297422576746566) (lf 7584210991) (lf 7584210991))) (node (node (lf 1215980696489771014) (lf 1106032) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 91277957880799342247591950) (lf 1022424877082640398) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 8117306064141126238228) (lf 62128917192781) (lf 62128917192781)) (lf 14093884496544902529118)) (node (node (lf 963857191877664902) (lf 11543167020) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 1022421580024102948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 8191291199919214952470) (lf 53332287332377) (lf 53332287332377)) (lf 3440941)) (node (node (lf 122606218043535) (lf 963869282746941492) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015844126878) (lf 1130525565012131902) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 7010609521500759752752) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 335889) (lf 12080701492) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 1026940570264436826) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (lf 974899)) (node (node (lf 139277) (lf 11678236718) (lf 139277) (lf 139277)) (node (lf 8781442908838841073806) (lf 1022425976996937748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 7674692292762348781588) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 12416393365) (lf 1035922479812231212) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813337) (lf 1022438072832983078) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610379350227) (lf 8117540254620284813338) (lf 122610379350227) (lf 122610379350227)) (lf 3178809)) (node (node (lf 11208532131) (lf 102261024309302) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1130524466708447312) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 8117540266714912718896) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381))) (node (node (node (lf 1384601) (lf 13691314252) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 1032304) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8117315068041846112270) (lf 130306155323533) (lf 130306155323533)) (lf 2056371)) (node (node (lf 1812127763) (lf 13691502668) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 1022420479572934678) (lf 11879702697) (lf 11879702697)) (node (lf 65427317923927) (lf 8117261029244364079126) (lf 65427317923927) (lf 65427317923927)) (lf 3178773)) (node (node (lf 14698111123) (lf 837765193840148526) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 1022420481854636088) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567305453124878412) (lf 7674692301558441803812) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3457347)) (node (node (lf 125905692565667) (lf 917558) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 6493920523659648335884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 8191327247407931654200) (lf 811051) (lf 811051)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 12482936890) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 7674521151578461880332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 8191210156016643063868) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 1106004) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1022401787203895308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 7969786151448175050766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852564565)) (node (node (lf 10403111059) (lf 117658348159062) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1130517865746268182) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 8191093041535610290198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 102815008776331) (lf 95665968021550) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 1130517868027969592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 8117504231320823922724) (lf 69825498701915) (lf 69825498701915)) (lf 3342661))) (node (node (node (lf 1335443) (lf 1105925) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 13690994764) (lf 127005338443943) (lf 127005338443943)) (node (lf 598087) (lf 7010555458514021908492) (lf 598087) (lf 598087)) (node (lf 7584194637) (lf 7969930293024530235454) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797105876965343236) (lf 1035953267547095140) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 1130525561656688652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845511) (lf 8117540248023215046670) (lf 16040845511) (lf 16040845511)) (lf 2023641)) (node (node (lf 47832447000599) (lf 1294448) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864341) (lf 1130517866014703642) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 8191201127926667378710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 120956615032972) (lf 12080037940) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564735) (lf 1022438074309378108) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 8191210143922015158310) (lf 6510321745) (lf 6510321745)) (lf 3424597))) (node (node (node (lf 581639) (lf 837765192095219719) (lf 581639) (lf 581639)) (node (lf 401449) (lf 14362083414) (lf 401449) (lf 401449)) (node (lf 6107521091) (lf 8117459182130410602508) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 8191345279398627213400) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 1106046) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 1130524462279262222) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 7010555462912068419604) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3162371)) (node (node (lf 3825410071) (lf 837764097147093036) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 1022438072698765348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 6494001596149522546714) (lf 14564384969) (lf 14564384969)) (lf 3522863)) (node (node (lf 999903581552459926) (lf 1026919677798645812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564849) (lf 1130524465903140932) (lf 1564849) (lf 1564849)) (node (lf 1099008066820260036) (lf 7969849220534656024624) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539291))) (node (node (node (lf 1187975) (lf 442375) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 15301640288) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 6493947546356924235790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023669)) (node (node (lf 5436219409) (lf 98966650732596) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 1130524462681915412) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 8117423157731438084116) (lf 51133264076869) (lf 51133264076869)) (lf 3178765)) (node (node (lf 50031738707987) (lf 6862999539014284247086) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 1022420481317765168) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 6789194542823244169252) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 12013887651) (lf 8456405046) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1022439175700070488) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145449) (lf 7969840217733447778360) (lf 7584145449) (lf 7584145449)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 119859250413626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 6493947545257412608012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958115) (lf 8117459208518689669180) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 14362001415) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 1022418279878557708) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 8117396132835138928654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007221)) (node (node (lf 14161240211) (lf 119857371414618) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1022439171270885398) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 8191102048734865047574) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 8043618172539877081226) (lf 963865986225324078) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 1130525564609478712) (lf 33539064504365) (lf 33539064504365)) (node (lf 1576329145255452762) (lf 6789194543922755797030) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3260743))) (node (node (node (lf 106501) (lf 1294341) (lf 106501) (lf 106501)) (node (lf 1035920284480454790) (lf 13691240524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 7969786150348663422988) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 8191327250706466537534) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 15435874309) (lf 13758472331) (lf 13758472331)) (node (lf 1433647) (lf 1022408384407977998) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 7674521155976508391444) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1777849)) (node (node (lf 10256777044238889312262) (lf 6862972516317008347180) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 1130525562596212762) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 8191210135125922136086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309861)) (node (node (lf 87421577519247) (lf 837768495193604148) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672815) (lf 1130512370872401982) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 8191327237512327004198) (lf 843875) (lf 843875)) (lf 3424599))) (node (node (node (lf 1630343) (lf 11677319175) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 126458199326806) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 8191327223218675843084) (lf 14698520779) (lf 14698520779)) (lf 7583965233)) (node (node (lf 11745353871) (lf 11544018988) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221903) (lf 1022408384810631188) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 7010591491709087449108) (lf 14027432081) (lf 14027432081)) (lf 3293443)) (node (node (lf 5972893717) (lf 117659287601196) (lf 5972893717) (lf 5972893717)) (node (lf 65425170178103) (lf 846767996055027750) (lf 65425170178103) (lf 65425170178103)) (node (lf 52233044189211) (lf 8117396139432208695322) (lf 52233044189211) (lf 52233044189211)) (lf 3309873)) (node (node (lf 19327549456) (lf 8486529193584326639668) (lf 19327549456) (lf 19327549456)) (node (lf 1515697) (lf 1022435875957178438) (lf 1515697) (lf 1515697)) (node (lf 9003074083391570215076) (lf 7969876242132420296752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163))) (node (node (node (lf 1187973) (lf 12482723845) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 917600) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 6936714440123032567822) (lf 112713566560397) (lf 112713566560397)) (lf 2007219)) (node (node (lf 11879456909) (lf 1294390) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1022407285433204758) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632900) (lf 7969930269934786052116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326221)) (node (node (lf 1270064576834265106) (lf 837765192095285294) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1515673) (lf 1022431476434206768) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 8117360116132747804708) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506491)) (node (node (lf 55528894308389) (lf 14630469686) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 6051171644292049518604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621357445216010280) (lf 7969876246530466807864) (lf 1621357445216010280) (lf 1621357445216010280)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 125356808634426) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503777987) (lf 7674584201973245181964) (lf 15503777987) (lf 15503777987)) (node (lf 1859787) (lf 8117540273311982485564) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 125351037239303) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 1022424876948422668) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730823) (lf 8117414147233648443406) (lf 16040730823) (lf 16040730823)) (lf 8523800663)) (node (node (lf 46732801155093) (lf 125354929586272) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 1022413882771505178) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 8191147084731138834454) (lf 122610110881943) (lf 122610110881943)) (lf 3244315)) (node (node (lf 12684845197) (lf 95665968119854) (lf 12684845197) (lf 12684845197)) (node (lf 1548475) (lf 891816086956720188) (lf 1548475) (lf 1548475)) (node (lf 14967070879) (lf 6936804525309719674918) (lf 14967070879) (lf 14967070879)) (lf 3440973))) (node (node (node (lf 1155205) (lf 963864884028997637) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 786516) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 8117396131735627300876) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8117504248913009967172) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 917509) (lf 13758734477) (lf 13758734477)) (node (lf 34637770711055) (lf 1130504671069667342) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 7010501419716539875348) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1007675)) (node (node (lf 711652314142883974) (lf 837764092583657516) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447573) (lf 1022418281489170468) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 8117459187627968741398) (lf 53332287348809) (lf 53332287348809)) (lf 3309863)) (node (node (lf 122606218076303) (lf 98962489638964) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 1022435875420307518) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 7674674293757002055728) (lf 1892579) (lf 1892579)) (lf 3227993))) (node (node (node (lf 598023) (lf 12080021509) (lf 598023) (lf 598023)) (node (lf 828759099802173604) (lf 14630518874) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663115) (lf 7674512145478718750734) (lf 1663115) (lf 1663115)) (lf 958547)) (node (node (lf 139279) (lf 837765198806204462) (lf 139279) (lf 139279)) (node (lf 105015105872015) (lf 846758100450377748) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 8117396136133673811988) (lf 6107603027) (lf 6107603027)) (lf 3547567)) (node (node (lf 10268893333) (lf 94565516967980) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1022425978204897318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 8117459189826991996954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408183)) (node (node (lf 158336117047312) (lf 12080513076) (lf 158336117047312) (lf 158336117047312)) (node (lf 13356277955) (lf 1022435876628267088) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 7969930285327948841008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490145))) (node (node (node (lf 1253521) (lf 1026932871938015239) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 15301853284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 6494001589552452780046) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 1204243) (lf 12483543098) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1022418280549646358) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400518164) (lf 8191327227616722354196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260687)) (node (node (lf 12550660251) (lf 95665028251694) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 1022439173015715888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 7969822192339821985828) (lf 53332555817037) (lf 53332555817037)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 1035953265466703926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 7969633027961332547596) (lf 125907840344261) (lf 125907840344261)) (node (lf 909387) (lf 8117504242315940200504) (lf 909387) (lf 909387)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 112156629172300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 7305658327697637818380) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 7969876249829001691198) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 786437) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 1022435872064864268) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 8117450176030667472910) (lf 16040730767) (lf 16040730767)) (lf 7986667575)) (node (node (lf 12147925139) (lf 15302115428) (lf 12147925139) (lf 12147925139)) (node (lf 31339638579237) (lf 1022421579353014298) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 8117396137233185439766) (lf 118211661586583) (lf 118211661586583)) (lf 3244321)) (node (node (lf 14832279693) (lf 126455514972206) (lf 14832279693) (lf 14832279693)) (node (lf 12685058221) (lf 1130517868296405052) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 7969840207837843128358) (lf 53332690018385) (lf 53332690018385)) (lf 3244369))) (node (node (node (lf 1105927) (lf 11543814188) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 1032276) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 7674701295563557027852) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 8191345269503022563398) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 8456634375) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 1022425976594284558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 6936723450620822208532) (lf 62127843418129) (lf 62127843418129)) (lf 14093884496544902529086)) (node (node (lf 963857191810515078) (lf 94566456148012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 1022424878559035428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 8117540252421261557782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3457325)) (node (node (lf 122608365592727) (lf 963869284760207412) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341489) (lf 1022425980218163268) (lf 12819341489) (lf 12819341489)) (node (lf 7315693605) (lf 7969840213335401267248) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 598033) (lf 98964502642695) (lf 598033) (lf 598033)) (node (lf 3020251147) (lf 126458467762266) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140421) (lf 7674521152677973508110) (lf 51132727140421) (lf 51132727140421)) (lf 811091)) (node (node (lf 3288473613) (lf 95668115849262) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1022431474555158548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 7969840197942238478356) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 14563877013) (lf 126455380754476) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 1130524463889874982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 8191327230915257237530) (lf 122610379350171) (lf 122610379350171)) (lf 3211577)) (node (node (lf 11476967587) (lf 102262098051126) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022439175163199568) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 8191327243009885143088) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533))) (node (node (node (lf 1646745) (lf 9060483156) (lf 1646745) (lf 1646745)) (node (lf 33538393350157) (lf 138001326563388) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 6789194530728616263694) (lf 121509793800333) (lf 121509793800333)) (lf 1859795)) (node (node (lf 10134659219) (lf 10603987028) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 1022421579084578838) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 6789140491931134230550) (lf 52232775720983) (lf 52232775720983)) (lf 3195157)) (node (node (lf 12550627467) (lf 837765194645454894) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1022421581366280248) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 7674701308757696561188) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 125906229436579) (lf 8456634422) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 7231790286609372577804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007691) (lf 8191345261806441168952) (lf 1007691) (lf 1007691)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 102263037788218) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 7969669056758351577100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 7969876248729490063420) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 117655261069319) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1022407284762116108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 8117360104038119899150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852564533)) (node (node (lf 12013723795) (lf 1026938373388664918) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1022435872735952918) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 120409073901723) (lf 8043744282121173909550) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 1022438074040942648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 8117540260117842952228) (lf 69825498701911) (lf 69825498701911)) (lf 3162439))) (node (node (node (lf 1597587) (lf 117658348478550) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 125358016593996) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 7231916387398939181068) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 8117504245614475083838) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 1035953267681312868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 1022399588314824718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907023) (lf 8191327224318187470862) (lf 14966907023) (lf 14966907023)) (lf 2023609)) (node (node (lf 10256632912558071889926) (lf 10604232816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538661720085) (lf 1022435873004388378) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 7674701301061115166742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173)) (node (node (lf 120958896783508) (lf 98964502659124) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148527) (lf 999902478013808700) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288977) (lf 7969930279830390702118) (lf 6510288977) (lf 6510288977)) (lf 3473749))) (node (node (node (lf 1171591) (lf 95665028186119) (lf 1171591) (lf 1171591)) (node (lf 466985) (lf 8486529212276024311894) (lf 466985) (lf 466985)) (node (lf 6107521035) (lf 7969930265536739541004) (lf 6107521035) (lf 6107521035)) (lf 1958063)) (node (node (lf 96217938911371) (lf 94568603631660) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 1022439170734014478) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716473473078722576) (lf 8117360107336654782484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3195139)) (node (node (lf 5972893719) (lf 112161729380396) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930803) (lf 1022439172210409508) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564384921) (lf 7010510430214329516058) (lf 14564384921) (lf 14564384921)) (lf 3211569)) (node (node (lf 999903581552459918) (lf 98963563479092) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685090993) (lf 1022439174357893188) (lf 12685090993) (lf 12685090993)) (node (lf 1099008066820260004) (lf 8117423173124600873008) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244381))) (node (node (node (lf 1253511) (lf 963872580610506757) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 125352782102624) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 7010456380421731205134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056437)) (node (node (lf 9731956877) (lf 125354929586230) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688745) (lf 1022439171136667668) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076821) (lf 8191210134026410508308) (lf 51133264076821) (lf 51133264076821)) (lf 3195149)) (node (node (lf 50031738707979) (lf 8412526041208705155118) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515701) (lf 1130507971886301232) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675210) (lf 6936768495413189017636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391803)) (node (node (lf 8338730055520019054755) (lf 117655261069366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1130525566756962392) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584129097) (lf 8191201146618365050936) (lf 7584129097) (lf 7584129097)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 12483035194) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512067) (lf 6936714439023520940044) (lf 13490512067) (lf 13490512067)) (node (lf 2056431) (lf 7969930291925018607676) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 846753702403866636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989003) (lf 7010609502809062080526) (lf 14966989003) (lf 14966989003)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 1026940572411920474) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1130525562327777302) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 6789194535126662774806) (lf 119311441748119) (lf 119311441748119)) (lf 3326231)) (node (node (lf 10403094669) (lf 119858445107246) (lf 10403094669) (lf 10403094669)) (node (lf 173726931255340) (lf 855787289937690684) (lf 173726931255340) (lf 173726931255340)) (node (lf 1576329145255452758) (lf 6936768496512700645414) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3293511))) (node (node (node (lf 172037) (lf 1294469) (lf 172037) (lf 172037)) (node (lf 1035923583082487942) (lf 14362001492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 663625) (lf 8117360102938608271372) (lf 663625) (lf 663625)) (node (lf 15906676909) (lf 8191345265104976052286) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 15436128358) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 1022413881966198798) (lf 34637904994343) (lf 34637904994343)) (node (lf 999913480043151502) (lf 7969669061156398088212) (lf 999913480043151502) (lf 999913480043151502)) (lf 135256306548920)) (node (node (lf 87421443301523) (lf 95669054717996) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996995749) (lf 1022408385884373028) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 7305793441184017317910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 105014032031895) (lf 8412634130898297126964) (lf 105014032031895) (lf 105014032031895)) (node (lf 1432179320012849198) (lf 1022431477373730878) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811075) (lf 8191345251910836518950) (lf 811075) (lf 811075)) (lf 3490135))) (node (node (node (lf 139271) (lf 95665967710215) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 14362214486) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 8191345237617185357836) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510795824)) (node (node (lf 6420178585566483398790) (lf 94568604221484) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 1022413882368851988) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912656949392) (lf 7231952420594004721684) (lf 114912656949392) (lf 114912656949392)) (lf 3326211)) (node (node (lf 466969) (lf 963864886713696300) (lf 466969) (lf 466969)) (node (lf 31339772698647) (lf 1022420480646676518) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 7969840201240773361690) (lf 51133398212635) (lf 51133398212635)) (lf 3375413)) (node (node (lf 158336117047312) (lf 125356405981236) (lf 158336117047312) (lf 158336117047312)) (node (lf 104466222612656) (lf 1022438074980466758) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892455) (lf 7674737344151785357360) (lf 1892455) (lf 1892455)) (lf 3375457))) (node (node (node (lf 1253509) (lf 12483338298) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 1032288) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 7674584203072756809742) (lf 121509793849485) (lf 121509793849485)) (lf 2056439)) (node (node (lf 14026940557) (lf 10604232758) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1022408384944848918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762089264516544363790356) (lf 8117504222524730900500) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162383)) (node (node (lf 1270064576834265098) (lf 95663149203502) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1531963) (lf 1022435874480783408) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 6936804524210208047140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522875)) (node (node (lf 55528894341157) (lf 126450683084854) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 6493893502061884063756) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893003) (lf 8117450199120411656248) (lf 893003) (lf 893003)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 126456320278586) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 7969732107153134878732) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 8191327249606954909756) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 125353386082400) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 1022425976460066828) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027382927) (lf 7674701296663068655630) (lf 14027382927) (lf 14027382927)) (lf 8523800631)) (node (node (lf 10182836929063844724740) (lf 1294432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 837768498751226002) (lf 1130504671874973722) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 6936804516513626652694) (lf 119311441649815) (lf 119311441649815)) (lf 3277083)) (node (node (lf 14832328845) (lf 8486529190285791756334) (lf 14832328845) (lf 14832328845)) (node (lf 103916399665325) (lf 1022425979681292348) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967038111) (lf 7674674288259443916838) (lf 14967038111) (lf 14967038111)) (lf 3457357))) (node (node (node (lf 1220741) (lf 1026915279751708679) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 15301640276) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 7010609501709550452748) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 8191327254005001420868) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 1089648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 846754801915494414) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 7231862348601457147924) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2056411)) (node (node (lf 7895918115861830975622) (lf 963864884029079596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 846766896543399972) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 8191246163922941165590) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 122608365592731) (lf 12080283700) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 1022438074443595838) (lf 12819226783) (lf 12819226783)) (node (lf 1859779) (lf 8117396151526836600880) (lf 1859779) (lf 1859779)) (lf 3277145))) (node (node (node (lf 335877) (lf 12080685108) (lf 335877) (lf 335877)) (node (lf 1400875) (lf 8486529214475047567450) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 8117234003248553295886) (lf 14698504387) (lf 14698504387)) (lf 958515)) (node (node (lf 3288473615) (lf 1035923582410866734) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1022420479438716948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 7010609506107596963860) (lf 6107619411) (lf 6107619411)) (lf 3383707)) (node (node (lf 12416393367) (lf 11543511084) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 1022431475763118118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 7969930273233320935450) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424567)) (node (node (lf 158336117047312) (lf 12080627764) (lf 158336117047312) (lf 158336117047312)) (node (lf 13624713411) (lf 1130522267685158992) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 8117504237917893689392) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3514795))) (node (node (node (lf 1384593) (lf 112157702848519) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 15435956326) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 6936723447322287325198) (lf 130306960662733) (lf 130306960662733)) (lf 2056419)) (node (node (lf 1543675923) (lf 102265185615930) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 1130504671606538262) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 8191345242015231868948) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 14698143899) (lf 11677384750) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550600218) (lf 1130525564072607792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 8117396144929766834212) (lf 51133398294605) (lf 51133398294605)) (lf 3547567)) (node (node (lf 125905424130211) (lf 15301640246) (lf 125905424130211) (lf 125905424130211)) (node (lf 918844288368394372) (lf 8117206980551277395980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 8191291218610912624696) (lf 909355) (lf 909355)) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 13690896460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 7969741114352389636108) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 8117450202418946539582) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 1089632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1022438071088152588) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966939847) (lf 8117459183229922230286) (lf 14966939847) (lf 14966939847)) (lf 2023655)) (node (node (lf 12147957909) (lf 125354929799268) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286629) (lf 1022424877887946778) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 8191183113528157863958) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 14832607381) (lf 11677859886) (lf 14832607381) (lf 14832607381)) (node (lf 1548469) (lf 972880880249536572) (lf 1548469) (lf 1548469)) (node (lf 6510338137) (lf 7674701309857208188966) (lf 6510338137) (lf 6510338137)) (lf 3260753))) (node (node (node (lf 122887) (lf 11543085063) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 8412697199984778100822) (lf 3825541157) (lf 3825541157)) (node (lf 972891882211819716) (lf 7969849200743446724620) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449927727) (lf 8117540284307098763344) (lf 7449927727) (lf 7449927727))) (node (node (lf 1215997189231337478) (lf 1032197) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 91277957943850287122137102) (lf 1022431474152505358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192777) (lf 8117315071340380995604) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544902398014)) (node (node (lf 1253401) (lf 7896044227642150830124) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 1022425978070679588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 8191327228716233981974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3359023)) (node (node (lf 122608365592719) (lf 981883681256456244) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 1022431477776384068) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 8117414165925346115632) (lf 6778560549) (lf 6778560549)) (lf 3440987))) (node (node (node (lf 335897) (lf 7516635143) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 14630649946) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 8117243010447808053262) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 5435957261) (lf 98966650142772) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1130517865612050452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 8117414150532183326740) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 14564139161) (lf 11543642156) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1022439172344627238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 8191345245313766752282) (lf 121510733439179) (lf 121510733439179)) (lf 3227961)) (node (node (lf 12013838499) (lf 12482723894) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1130525566220091472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 8191345257408394657840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615))) (node (node (node (lf 1646761) (lf 688133) (lf 1646761) (lf 1646761)) (node (lf 33538124849165) (lf 1022395190134030348) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 6936768483318561112078) (lf 130305886822541) (lf 130305886822541)) (lf 1859763)) (node (node (lf 10403094675) (lf 1294420) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 1022424877619511318) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 6936714444521079078934) (lf 48934106488855) (lf 48934106488855)) (lf 3277077)) (node (node (lf 14698111115) (lf 102266258800686) (lf 14698111115) (lf 14698111115)) (node (lf 105015911211163) (lf 1022424879901212728) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832845004) (lf 7969849213937586257956) (lf 14832845004) (lf 14832845004)) (lf 3195205)) (node (node (lf 99517413531813) (lf 1032246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 6051207673089068548108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 7231979464182001549372) (lf 614443) (lf 614443)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p26888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48209ac0490269171e2d985c68b9716cc2e545dd8b6a17722edc5b50bb517662da85d88baf16d42eb42078072081a107c039041d082e01c820a841b00e410643f980760fe21fbc03b07ed0ff601d83fc87f700ec1fd43ff80760ffa1c0c6b907010e0e35c8382870b1ae41c243878d720e1a2e4c5b30b9117362d985cc803b00e400e4f018d6e3c02772c04b1dc9393e01d8e4e8d8b1b14009409b819e026404d861e9ed7106c2db83db0d053da6341810f1ec93d9e26d84dd00553d9630b8f648a87053401985429ecb185404f8eda9ec7007c2714f618356069c04880b69ebf18ac0f782809eaf245c2c289109e171acc3588a609adf16d478542a58b72185c10582a4949b1a4c34a8a4c9ac31154064809e803b01a400e820a8eef0d9c19d476f8ede1ddc7ab476582963aca36bc6d70ec933fe6b78cff069e35823a9c7530e7b1ff439e4e5584be39526ffc5bf1bfd3d762c486ba8a8713a42a14f5b862e1a0a7acc6b504be0e9c1ba4f5790423ba27aac03700720c341cc83429ea71d0c3b54e839d06198a39fc8170e7d3d1e7a380628f771eec40b87cf0b5117162d9868b0b891f6e3fe87da8ddf00fc40786ef01753d4638f81d48dbb202c36e80628e471e840e787750e453d3e263879d8f3a018a78fc0631e3e07c2163c157010108ae163822a9e9b144428b81c890271ec4382c80f0e09200640988010cc51b7e36f80629e97073c796cf2d0e11150e2a181191e931ecc37ec8110df9150e21485429e8f3ca436d4f458e3a075a37bc74d0f9a1bda7a1c0f702513d067a08f43144a15dc51a4f438ae615d450f4f4194aa288c2bc8a329e7f056409a4f3d94de29542c48a449d530734373cea90dcd3cee1d6897e9e47277c79189fe9e731a4c34d89fe9e6f0c2418589a48eaf20343ab4f358d0e200e40688030cc51ed640587b49e671c64798c80f0ddd3cbe0e787b51e5b202c38e4f2b874e27fa794c8110dcd3c9e1a78eb29e4b0ea4791c3ab12ed3c8637388110e0d28fe2c28a3e9e3f1c9c36d46df8dbe04643f986fe8f3b1b74405879c8e53202c3944f1d81d6020278dc15f01013c660a281530a0d3c5e780856d0c3e138426f82691e2b09940154e7182ea39c2789c31506263b7a3e2c76f0eee1f12788c6b507521f523d6c80d0f593c3e07880809e1b1ddc3b747e18ffa1f82762c6b507523b12785c4190bad3c2626b85830aa13c1e1ca81811df13c161ca8ef89e071a4c31e86ba9e03185433e856c9c9b114c30f4e498d7239241c38e4d06260c547714711901e1c4277fc71f1d5f3abc0314e498d72187413882731c913bf638e875f90161d7a3b1c7cd0ec53bee26b85068daf1b5c39c47f18c721aea300c7f10c013b8635c868106260c54770856e9df31ae413683b307093bde06684b29de718c47794ef584ce0e6c779c0b5054d3bc640b87ba8d831ac436047d58d2e1afa369c6d30fa93ac60318eb106c53bbe082813c9ddb18e434b86ba9dd714cc283452d85c60f3a293c52d0ce6149a35ec6410d621a5c1d686bc88a31154228802a9dd31ac4349863d0d7917562d685d49dcf09242e34ee58b6a16e41154e519ca21aea3f6c6d70fda18023e1c6d30f851ef640987bc9dc71164770c45700553b7e227844b00553b7635d86d18da21ef23efc7df10353b6e2db85b900553b6626c85930add1e5e3fe87969daf20543fa4e978c623a5a76ac4d50aee1542769c6391da31ac435e4ecf8c5a187a3a2c1e304610ee6066826d07720b7236ac6d50e891f7e40687de9d9b097c15c4ecb84b20b9415c47ef8fde1802764c6c31d760ae2763c0b505513b1618583749d87097c185837a9d83134c28246bb8d621aea75fc55108ce1eec40b87928e871ff43a14ebd8d62097c1d582c10d863aee3a187fd10393ae6114864504593ade07e81209d6b012c11486451d153ace1b080631d631d84757c7f30dbd0d1601c824903b6082a19dc33b0cda0d12756c04b04960b1c1144eab8dfa3aa6408871a82df13642b4416d82de002c0b64ea781b60732080c10302021a0a752c30d07013a8e33a86810a49144e28585130d053a86086856309c53a7e01b815b01013a760ed820886ff092c12482a2859f0b3c1bf8e9b83c209d224fc49f1d32106c24983d509053a66219843509053a5e35c82670c3d3a563218e938892187a746c04b1d193a46025824d01013a3e03c807700ca3a36116802908351c9e40887269d17092402581db04593a26025824b045d3a1e00680050002018c20286d90f0f203c3c34e8586d60db40404e83900620343b44e81876a39ca73fc0750a9139f626985330a0939ee32384b69cf3205c3b24e778d620c2c34b837b1cae1af272fce5f0b511b4636888189c8f391c2b74e75882600aa739c6b91ce3099c1c983849cdf033416e43778d620eac320825f0d82395c1bb4e538b561a1c3158e529cd71adc2be8e6a9cdb1eec26a83e70dae1e8c2764e6b82ee1654229856a9cd316cc2e24e678e12202c3794e658d6e11342b64e63819a071a730c367067d397e40a87ce9cbb0fcc0154e5b8d6e13642c884530acd396635b84d90b22114c2b74e5790321d9e40987669cab0c241ba4e5383de1702728c60110321fbe40987ee9c9f0f54219868b07f5205640b88149c9b15b434083869c9715e42764e498ada391e26f84e10055) (q (ReplayFast.packedGroup 6 0x15f47cf50258c06184424450238eea1c0a810c4250db9407e08f8548a03b182430e82a2a0370d941e7501988d611ec30f5017847e00c402081451d5d40560a680f709fe04aa809c44909113fb60738fec8217042c341501181ee0462807c2490451403608b800b0145402e27b8548a0131cb437550078e521ba4051500588e20fda801c0f9023140061ea83f69fff1bf408c4ffd8e5a1c0210fc34f03b2087a378c0850de13f4608b8fd102513fee04280bc8de302ec7fc86f08e2b03ec0b581290e121c527fccf2901493fde04380a302d61c443724ff59da2395c1ba4fd988a616542b74e759ece3f6429281331ce93fce127820a9fe309441044fef82863f8c07d86f30e1204a27a7c42d0b4e038c7a74fed811e02da7f5c4d90a51261e2c289869fd3135c2698a329fcf385c2d08e0e94a7161c2c48a529d073a0c4034fe581f6049a7f1c08d01753f860178033006232da7efcbcd0ba62d627eec4e702313ea67d480be8bdb1b6c3e685ec9fb7376c2d38dd69fb33d9c2944fd784be0af272ac4331ca9292e0ec81f094870a4c1044a3f949628fc5214fd59cd23dfc72a4fd389a613c27e8c6fd0e0d3ec632086c294c7090475749c78c523ec21edc3db09c511a6220846892ab271c53181ef12a93f3e08281369f9b19642fa8550902319044084d6f8c861a8c6b74fcb8bfe0dea7cec3931f393f2613182dc9f8f036c0544fc583de0ca27e1c4d50aa53ec61f385c087330e647d84fc18e923efe3af83629ee31a3c7b84ea58c863a927dec62d1f771a3c7344f998d163e627dcc5f90aa13ede047802a933719044cd439187660e427dac15502693ece10285c69f630c341c14faf84e60e121c8c26d07213eb605a863104c60be41534fab81c63bfe77f81cc9f531b743794eeb89a63baa730c68d1cc13e9e30e82a69f4b056409d4fa3849a08ba7d0c075099d3de61cd8f788b9b18bc2e64f9f889a3e4a7cec26707011e76226857d0ad913163ce84c49f3707e41514f998d3e1772752c41909590e461c88ea49f2f0f641fb4f9587663dca7c9c631016a12227c8c68910053e3e40a85510bea1aea7c3c7c30aa517762eb85dd0c0619147738f8704513e3632285d69f17077c1034f8983020e547244f8783b6171a7c2c6290a661a1426985791f070f9c27684650f2e1e9a7c0c7bd0aa13dfe31683f51cd13df604b80ce9ef704140ab81349ef3099c1c34f7785ba0b7c135822c9eeb1d3436d4f7384da0e0217ac6db0e9a0bd2761c5771d861faa7b8c20506793dbe40c87bd0fd5392e1f3853309a61a147254f438d8e1bc278bc2fd05f60202784c57508821ffa764c5751d913b562768ecb8f521f72764c4410aa13b1e127820e86030c0417f80809d8713b43c287be9d7f041409a4ebd8db61d3417b4ea184be0dea73bc5b31cd21724333868f049e187c14482068a0b1eb428244af8c2212ba72ac3d50835391e3e185508fd711043f548178d6e3c5a408c6b11d91203e3598ebe8137011c04d42a58b660a92406c6b71c8d202e3208ebc893f013424f4809875239da403c6b51ca920160208f428457012c11547ff8d663c223fec63b1d951fee3188ec68fe70e9c76147d58d621f523f5c6b31da91fa62858ea0822f00bc08b41f3806207ca0fac03103e907c601881f087d700cc1f543e980660fa21f6c03307d9029e01680a6814700b405140a5805a0292054c02d015104ae020812a82530104094412d808204b2093c041024d02f601f80bc817700fc05d40bf807e02fa10ec0430439087e021821e8437010c10d411b805e046a1f7c03307dd08860218220823300bc08c4407808a101a204c045081110160228404881b0114206440b808a102a35fc6b10d7d1b8e40b86e28dc3205c37046cb8fe61b2a399c7f30e651cae3f9872a8fcf1fcc3f4474b8fe61d2a37ac7f30de91e7e3f9879e8f1b1fcc3c646c990161b223ebc80b0fcd1e0640587808e63202c398470990161c223c5c80b0f151ebe3eb87ae8f531f5c3d447998fae1e62300c7fd0c010f4e3fe83d28f4b1ff43fd4751901a1d423c2c80d0f491dd63ba87848f431dd43d047918eea1e423e6c7cd0fd51dce3e687728e9b1f343a647358f9a1cd2396c7cd0e591b1e40886c68eff20443bf471390221c4a362c80f0d891f2640787c88e5f203c39746639012198a3bdc8070cc51de640286628dc71ffc33143d38ef60f4a370c77907a5018e37180628db71b8403146d98db6018a367c6d900c5004e36780128d971b2c00946cd8d9a004a364c6c900251b1e36380129edb0f9c314868508d2028415481e90b810dd635a837486f71ad41bd43798d6a0de2361c6b10d85155635985548ab31acc2ac45518d6615422a9c6b30aa5155e35985568b8316ac2e04f3f80923cfa77ac6311de939c635c8e708e8b012c3a24eb584923ad275cc04b1d713b9e2d98ee69d6f00dc75b43b98c8e0ee2777c0491ddd3b6635b8ed882df1adc0b74ea58d723a9274ec2491d390b3e04e82ce8453012c114422d809608b2118c04b0461106e026841a845f012c1174209807208222b5c6b70ad515a635b856887131ae41c4456f8d6e15ba2b3c6b70acd15b635b856c83cf16e40f343df8b6e0f7a2efc5b50bbd04de02481368273012409c413d809204f209dc0490275033e02380ce816f00d405b4121806e) (ReplayFast.packedGroup 6 0x45d63a5871ea2e71a84297517188ea44ea8b7c30f00551bbe37781cea01f076c807500587aa40128b6c17d02f23b6a8b5c0d51e890b7e79887050176002c09342d785be184c16b51698c760af2057c0af04d2027a8b3c25f101140460a090108f6f1edc2a05165895e395489d84490c8612ca8b1c3d51d2545860719058a2bf3ca489a515d8de63f8a8adc47507ed1cde06782ad0e6d0d7e1af912f024d426e84d85eaa2b3400c20d410b821a042a8abc46122ab021406980a4a2a718b42e35151851e187a8a7c033084e3aba00bc01b002e057421e8080a16742cc052514d8b4a1c8a8a5c4370101452601680e3222f050c88b514788b644d28a2c79100c50aae35486a502110a86150860b05550f8e042805d1e521bf405283e30231450e25a84089fff1c2c3c684048a7f14fc7ff87b2a2830f0c6dd513f89063d0289ec207210e082a858d0b1039944968928116a2770f5421983f6a27310ec2a4513781be117c0525135810e029287ac14921e944ce21084049e97050c7a58128a2630514123812706c244be3b1870c8de3034c378512d8c1212da895c0852253034c05d5127839a3bf41b051258dfa448e38d81cca2431c6c0eb50f581ee43d288fc5030809447607e81b9026d1bbe3778718a0430114810511b802e006c040401983be0c5a00ac0150032020288cc42109854036794900ca06f40dc08d511780823bfa88ac6a10d3e106a19cc121065a0ce434151139caa400e32185d8812b052480140938126025430f5111887a056428a8548a21f0ad405e5079849241e2886c71d0399442e03b807f016e008c1fb46df805e1b7a884c3d10ba6101a883c47722054416248849d0c3d440e21e84cea1bb12bc22484ad204a12a632390dc89430f641fe42cd894212a430f42c5858a0b3430f43e989d60fa27e7c1b11f9d402627f8128949703bc2358095016d029e05390091495440607c8323022d439e11c90e6a1ff1d8c1ae4f49828603ec7a581268a7b03e40a684e702323d2429e50fd820a3cfa87dc23f06960d7273fc0791cfd43e6229856ca1ef08d40ec81f4a1eb073c7558118a00b10e480250f3811a02f2877ca990b4e2a725dacbb50b4e2eba7f7c0971db53c9e06a8fee96fb2c9c2d38b2296a3185c8774afd95262df45a88afd048e00b406d814f1e4d435602481051db605cc09a4b7ba1aa2cd45bd832715a543c606a8abea1df0aa486b82a6a1db1e1c20350eb8642052c08b50e9828203dc09350e786920d72872c00f03e1438e1938a4aa1c305440a48ae086ff0dfc11650df81ce437604780cea1b7036c86cc0870145435e2d985b91fe5435686a8ad7063e2b2a86ac32106462ce2869cb9b0b4e2e82868c24104762cba867c03300622cf2866c42f08562efa78fc1d91e3d432e06d80e31531403637e900ca19311f41fe50c7866e4252862c043007e2ab2178c64d05e12d26122823b1691426621b909897bb43145ea859f17b943162d385a117c9430e57085a715b943063858128a17f03e42a150bda12e1c6a85dcbd9217319345b850b78a9a2c2285ac0db010e028c859c6e7039d42c68178718a12b16cc2dc9094a15f39e43a750ad828604a2855c04500822c02854c0e11d79429e338867d0a56124c29450a5818612ca851d0a30b4e16945f050a397b2168c5ea50a18bfe155a84fc58309ae154a84ec5b30b6e0fea152c06d00ee03bc07882a4a1371f3436d50998b6a16dc288841a85e30ac417850979e52028a848c47108720fe244dc03721210fbe031877507dd201e21c80ef08ea133a3b7c3ab0ede201a44cc5b30b6a225444c85e11135409e07790269eeb3dd4177509584a2082a849cbd317ca13fc586509181fe024476d508f82fe05ec0154fb38d1e3eca846c6030c160b72845c1e3062d42261a29079210f18bc734508582b2145c09c508387aa0fea840c453096541fe28e85230d0541f6126822ca0f703f40aa81389d6f055475b507983b6081a6c7c2b51b1d41de1a285d8a0eb0c4c1388380a0e718c4154418b83163eba838c69f0bad41be35386ab0d0539260c0857d1c91072e0248047039541b60c38ee1030e41ac1c44ee18d023b82835c61d04e209cc40650698d2e3b42833c44d0acd4196128820ea0c71bd438b5061860e1a74371505f804a08a282ec15702753b862b784591dc1416e20c86a30a493d7634a8f5ca0b31b747a24e958b6a3a5282bcf0d10423b4282ac44d1db11d1e06e82ef01463ca43a350539da217dc1ba50518fb61f02827c7990fb9413612d8374a09719d419e4205840a18bc15150498622047419f50478c5a39a2822c2ab054e07e4134802aa08719cc3574ed79dae1aea7d9c62f1f6541064ab89490ae6254281fc4cf01d612da81ec1390213042408386828df31014246c7910df112163018611090d12062468609090911be240846f0c3d1c8e0718723098540ee1898271070d40e61ae90378ec61c021f4c41f07a2046481183e8a06b174c10e503383f640c631785c68e6f174c10e840b0f221cda749c3fb07ee18b4749502f8e0a049a816c02d01be1b3a69bc0db005a010407b86de909f182c30e8488908b0cdc09044b58f221c3a257c4af09691d3602280411a6d0bc636d874d05e12106427884507522102815c3e90eea1bb2814c0f1099d409e23c84ce8437049c007821a9f3f))) (q (q (ReplayFast.packedGroup 6 0x187a36bc6d705094a6e07f91cea533058c8b3477b8b560f9c3bd51678c82459a912c401244a193a94bc173018e071a94ac17102660712949c0ad02e606a2948c0ad089e1222947c62d1dbe4a3c01543e587ca4162947c3f309054a3612c82e505054a26185837a8037006c944528b8e320742911c12100f6082a8d8d2232361495e92b8816a44304f47779220a513019c090528784a63a7a03ac07506054a160ba8916a507104c1ef4189862a06241c152818092011c0e0420585f2081293fd13b1c3d49f612d9056a4f7096c1c69056818301dc0608f7683a70e7c19f41d183a201640e94fd982ee3f6293cc9f1075229ba93bc1771cb1416e26c85911cb205dc82d420584c60812850d0a106f549d6788923b103617cc401505b8d46106482d90fd0a5d49ce3688f5ca4771acc35d881b24762062938ceb7038942be184825b03de0de4857832a9feb0eac320825f1fe949be40187bf0aa149b606686471dee187416e526b8b2e0712934c5951cc5499e796812c8a0b141440d526583d20a0a931c1d70d961c7a930c613054d419e2be9066a4bf1e14278525d82ee15aa92dc3f307bd49660bf84590add495e3098ef2a38b0e548e252558c7a1752929c589120949461d59236a49f3adc0d151b78afa46da926c6230c01492e1258302a49319a42d98e9d0679491e1a282da8ad7114c2ca856a82df164c0b75245865e1a0a921c567033215ba8ddc15523753b7676e87eaa483033416b523f8f861faa91ec2190ba948ee4018fb98f7a3ee291ccf31017d48de3208ed0a46b03340e452338fbe1752829c7691036414a8cdc177233548c62248486a45f11247c9522d8b4a3752915cc4b0de23292914d1e90915489e21d83fea44b12e425752238542067419d522189c21e7290fc44d091148760ad8120a4371e5c2325219809a3d9c83f810ea42f05d41cc52158c2a1a0a771c30f1dc5484e78a86828d33134c34c465f8bf6197c1ba521188a615aa907c6c50dc948363508feaa417089c8de5209885e4162821c66b2085481e21786dca40b191c2595203885e130a900c043007e0afa8ffc66d0cea1aba8fec62d23151cce399871ea3f7012c02685dea2ef45dc0fa51f984321ff2799cf33039d42ce04380db21651e6e017803309e5163e2c787c90f351a662d686989eb7009c0148f5aa3ef114c77b4ecb9d9617028fac0c101e5413e82784688ef713b43d4877aa3e7136434144698aee11a28f8c3f31cd139363238e4ca3df0fec24051ed8ee61c323e2c7c519a547ae1f084f28d331a6440151df824614ba8eec74323ba0ae2366c72d0d9946ce18791b2a39303fc09043f788760fda669c57723bd333e6698ccf239146ce13291b2a3d3182430e82a8a3cf00e401a82a0a3bb08442ec506b804e0632770c57723b937b607680b699a7472427384eb1bd9333e66784e519a539768358ee1070d1a3e3478e5c9b2308646c851e589d6338a8f1c92111da086446d446d88da11fc30f47558b5a1a6c10c8754a3bb1a141f391dd23bf13548ef51e18d4214a27b6c7db0f2e3db28efc4410aad477682885c0a3b710ec1fd51d98d3e17628ebc1ab01da3d8272ec62d1cd239742e343d787ae0fda8eac68b1f32474e2e385cb08660f5431683f6a3a310bc84d51cf82ba04828e6c5e114f1472e32382d8a39337e466a84e91bdd471e024804703910f761ee84e29d473a8c79f852ea38b05d41c151c38d66135440051c1a0d63b841c44e5d83fa397277bc6471ded3e067ae84d70b123e0440c51bf84be0c2c10c875986a60ae43a18758a09719948254f9b84ca3e6a8dec6450bb146ee07e81369dc71a041888ee30add15a68dc908f0ad215ac2708459005546e626f84570acd46de22680b5236b18c424551b383f2079a8d7d1af0d02159a8d8c33b203a0a840c7856ca35f15ac2b3866b09be0cf40fc908e9ebf09647af4ff38c6241cc7f982a6a09b0c241c6904ca35b1a2c8234e758b2e39d21f1c14907c5458e21991628a7f053429f435f828a0d7a053c235014d0ce60ad8338a35710d42a44f4f82a23d3a7b5c04d1ed5203e220880ea0af1a5c82b5185886246127a5c0fb1e9543ee0a190faa353050c0e74d37828634da7eac62d1fa93b0e26a8ec2a2df0c2c8b750698c7241a28c7c423231d44060a59100a34f03647f151a581b202ea884c42b221140260a39008a1c708d487151a3828642d28d0c149023140d611d90348dc316bc37043d38b5e0f4a8c9c159232502be22780aea23b055488e42a58c0a0a925a8c60516a121160ad88449ff7034c7fd4a43849e290a7d6c3a11f5920160a088048457092c11547f38d6a1fca3f4c3d90fd112a607384a8a10710cc841519f8876427275ac1db1d693a7601c8e9ca33b191c06682e0a0af0ea482b8ec4a2df096c1d483749e2b0c448b74f139dbe3c4c0bc8386902f02d42d9844d102e122c30f817b02fe0fcc78a519b889a15f42b547c58f8a0de28ccc1751df13c6e1298f1aa32f19142ed5195849e081a8c9c51902711d56400875506a546461fb915307f5463e27c84049f77081c7dd8208a31b08ec2df81d903e5462e34585c6a313165c29351878c8e12c27eec0f9029a3f728c2c24702a61b728c1c6130c3a12da8c0c6e71d4d45fe7949154a2fb0edc16b517b892e070a8bcc6030c260a8a8bbc72d0e41) (ReplayFast.packedGroup 6 0x11c9ca8b3d02924e4401a808f1db603d414b8b93273b0c9c08b42978c2a181414b81a109063fb29c8d35d16a604ac3939015272a2cf454a939127370f1c5c9539988c24e5e0cc8bc2a72b011c129812b1e5216cc2dc8039212a0824521831904ee2a5480690d902822c7c7f78afea72309fc871412ba6ba1c1c0178b5300864e4457f814104764e4c36c812b202b038c5df412b96a64e4457f8707272604ac3c4843d086a2f045de84ff0ba6102a095cb5327222bfc0a0823b005e010c38393930db219c433f86770b6a19a40958bc1214e3dac5de9395202904ae5a9939115fe050411d802f00861c1c9c986d902be402c07b814102564e561a88bab078203845b4539395fe16d42db841d084a2ef420d84f710094e465a983cd16d208dc021802f2712052407086d8a71f038c0e7538d89ee16d42db84fd0a062f0497d8bbca717010c11d86d8a71310749af8425270f4d545de53858cfe19a49a2833f21ad44a655d8085270a1c647989128a70b053c75353838292045a9c0d34304ee028a9bfc1731db54df62da85b9055a0ad41188b52a6f703848ba82ee955f03540708aae92b718e431e895a959f2bc407e8acea6f303840e653778c1a185c023804b05c14dd62da85b9049608b29b9c0370b7216dc04b80ff00554dc60438746a6df03549b6c0bd26d73cc49b4c71903994b7e50d92df13ad4d9e57785d3160146fe34d863f074e46fa9a8d35114f54d8e9b18bcaa6cb10c42178bd4a12316cc2db9090a6c7174c5ab5361836e0b829afc42b08622f029aec5b50b7241f29adc5bf168613a456553518b6616d49a749ad8c2e19fc9a8496b92d626b29a1c5b30b724d0a230ca9508c22efa9acc23f04862cca9abc24301c20bda9aac5b50b6e145c20d5353965e16fc5a95351a2da0e1a9a7d1cd14e94d3617289a083a719fc33481d2a69700c411f9058a64f18543029326a68f16e42db9346a6932f2c5de845f152d4d1e8478f0094b7160c52d53458b6616e41489343849e08229a0c2a704114cfe5a285bf17854cf600591a0a6772cfc2df8bbc9fdf04147f7533981b649560a481cc9e3b10f478e47df9e061f7c92a42bb8de20aea896c60322594cde035854880cf01ac0338548a66b178450b5333886e10f42565331809201342974ea38cea3a8a7a1cf430175477e34982190d7a0eb440e881b0fc21d5c8ef9254a65f4764317900f23151bbe04286ee9f6b03f47da514b809a452a724c3951c9138260d790fc8bef382466f84e91c290afe40c876710361d4440e873d0fb618ac12d8309071a1a1c0f78ec505020ca487f832b0b8210ac1228764856f0afc2fb82b69ea718fc7a952a5872a46627e5c58909ae4a947e5837b103217dc361520588924812909c4350835116634686b70c2a116490952158d6e48542b7532d8d261b0a995c1431dfd3e4626a8f90a653115406484b6a49b16ac9265327815a122a992c3a920d13d4e1d38f5904323d4c15c4313a0760e0c1c2866d0cea0c54305861304e639a42eb83d5005509c6189827107114c8e22d857e9ce30ed47385321812200aa8f9c6b723e5429626690a49c0f16847124cdd99ba13ac7034729847a0bbc3a487290dba00240f84f1f80863c7a967c3a3259d48a63189228a63f124c1ef531d83ba09d298dc4830342121a98cc61d09054c5e47a83ab11b543fe14380dd05011c3687f870c9f1f3bc47c7531387564c4a98ac41309593bf60a781d71dfa0d72989c25f10214c461db83ce9fa714cc7e9530f8d2e1b0a985c4d326154c3626a83e70aee13ca6ffcdff1af14c2e29984eca09f0f9c82789c6a3bf0d5c20091de897b0ba425e864ea4eb1a5c93a53098c721b02983c25905ca45a2982c4c1260703e40a49124a60301140219254a5ff104c29752fd873e0f3a828c7eb20a2271a97dc43708354be635086aea5ef041497ac09703194bce22992d2a5e3161c34a87f0a5df091c0a78efea5db13642c99066a5d710e481f4801860e1a2440052e98b0a3b72973c151048a3bfa972c4ad096203342cc52e38496078416182289e3f08d478f421b8e121cc410d471788b644ea365c13b026a1a8408441698d961c5c0b452499d56046a36fc0f70dbd47c633f9248873b18b48f84205873a08124e3c685138d49563499254a38b0ed48e251f78b2a47da39bc23b0e6d4b86220857508cd4b7e1c68960a5bb15cc53052db83c208c296cc4150bad43b68768718a5af1ef43ff52d5a0b628a292bd1e70d6e15f492b52d3819a39ea968c579145925ae1d3896aa59f02d41504f5986163d62966cd6f14f14b2e0bb81c29fa303dc7e852c994da161452f50538eae414a1fcc3d507f13f2e3b387bd1f954b1e06180f2a58b0edc961c0cd0381398e1db85971cc54b0625d86250c9d4afe0bb9269876e49a295ec625128d4aee515857914754ae6224848aa2eb45d40e652b788a615ba726c6b71c991b3601886cd21ed4ad6021804106ad4ace38d81d09f973f2c2ac52b18d6e114c726856d02f63b6a957c177034d1846308848aa4eb0c2c35a85730b0a135493a52ad81c23bfa7b7cf6f0d854aae12d892ea5531c3409452a7819a0edc17c86471f914a9678688210eda1f0c26b85890d8617d42ac4ec98b0a3b22951c25720ad4a7e12d929ea54301bc08f91d6a53f18e482b51bd8d4646f294ec289052a)) (q (ReplayFast.packedGroup 6 0x3fdc095800f15b21854302846117863fc40cd8b93177e42d489f4fb7808e3eda85ad0b108c22f0c0a1812b001e2b642498bbd216a073c38e875f22522dfc863935d219e43448105129828616d41a7824716a60d8c745831f167942d62da812b09262ef40a180410b462f043568b7f084a091c1a78b531dfe3a2c86750b1828603ec8584bbf81c603549c18bbe9fe311845e1814301f6058c0958a950352021c06d90b51fe2049c7a487071e521c4c052857502d53fc67f8912916fd3fc67f89390a2530d2c89481bf175542d62308a95178604ac8d185a50b462efc5e0849b0d5a44a45bf44618286003c56c819f033a2e4c54a80db08c23aa486d4ff7801e2b642a58177163e3c0407d819f033a2e4c54a80db08c23fda5e3c0fd1db519de0dd852a82572f1c0958bc30cee2c7c2a686150cfa159c2cd8a548cef003c56c8677031e2a5233bc00f15b23da455d812b17862f1c2cd912b1e624a2a178c59b235104ae0078ad90256067454a412b978e003c56c812b02ba036c3568b7f048e053c0e687190e3a1c143af82f106c60c64090412b82562f1c2cf8bc08257003c56c812b1782064c0cf819d163e2e4c54a81510ced3da6023937296d316d42db9212825704ac0078ad90ce219f421e815d0a924cc40078ad9033a2a540ae843d0a9213dc0c98b1f006e19fc33480db1e962bfc07e8eb71eca067c78e8b9306d22dfc19e814f049e42d413e8b68825704ac5df85a1178d04ae5df800f15b2038c0958b1f1ed2053c5bf90c7167a067c0ce81d117262a5438d827f202b3ca486c4f6982562c7c0078ad9033e06745c98a950cef42d4230c27704fe09f459e934316d10bc60078ad901ea03f457f938d215904ae007819315b1003e007812b16fe0444121823f16d24e1459e400f8cee04ac5bf814b001e2bfc07b8461152a3da408b901505e13da60958b7f0b6616e418c832306422cf45c9829d041911860078aff01ee19dc5df812b16fe052c08885b301be0bc408b831906462cf49c2834516d22d4c1a7864d13f50bc6020812b16fe052c01786ff219a3aba007c677177e04ac5bf814b005e01249bc93870dfe038c7b48abb007e1b64794872705e22cf41919101022e2c7c07a800f03e24c8454a915504fe11849cb8b92a64316e42db803526410bc633b8bbf01c600bc9bc812b16fe052c7b48abb007e1b6479493870dfe0124088867f0b7216dc334803905e20c6419f811701ea03e40158b1f01222a549cc915485e304ac088938516d200fc5bf814b005e16cc2dc8345041a2d4c13b82f09ed319dc5df80e3270e1bfc9bc804902562dfc0a5802f0b6616e49c98b69272a2cf401c8fef163e03e408b831906420d141068b9316a609dc14e938b152a3ca47b45395a70e1bfc9c98b690cee2efc0719379009204ac5bf814b005e0c8c8808117163e001c0078fef0db200d43938a9504f607c29c9c04902562dfc0a58111270a2cf41919101022e2c7c07a8fef035a01bc09a53878cee40549c34ee584960b2477253878cee2efc9bc812b16fe052c01786710cd23abc0228bbd270e10dc3575387805e19dc5df937902562dfc0a58eaf007e2aec0228bbd26aa129c5e08bc70b3a010c5a9812b16fe052c2d99387068a2cf49c081d6a70f044433f85b50cd23a2c1a05379883a10b42109387178119de9c98b1f01f204ac5bf86770632044433f86690682052c08b86fd0e364e149bc8b688cef04ac9c98b1f01f22dfc0a58677022e1c043b19389848e0d8a7b4c08701ba028a33bd393163e04ac5bf82470296044401786710cfa19fc33b85b30b7219a41918321167a2e4c01c9385003a08341a2829d16d209dc5a98a9501ba010c86c86e90dba40849c48bbd092e3da29c9c12b16fe052c088939301c2036c06a8b69152a2aec9c28035032a011c24d8fef16f62f1c57f938d1fa14e4e0958b7f029607340958b7f0e3a1c7c3a59381167a4e5418c9392a72b04ac5bf8111270a2da4121814b005e16cc2dc820d068a09dc5a9902105de2ef4158849715754e4e0958b7f02224e0459e938516d2090c38e871b0dfa052c0178117000e03dc36e938915fd4e0638e875f029608fc1918362825704ac5b4814926f24e0438e538389362aea9c0c12b16d209140708149270600bc38486dd27124e4a7a7c085014504ae7a7812b0dfa16cc2dc9381152a00d40488a43032a2cf45c983270292045c07a80f71db6012457f538182563ca406d938115760214051827726864e6c59e538181b64e040959395167a0524806939b84fe4e6a9c0c319212a2cf4193939a9e9f2c7c07c938302561bf40a481170632425459e8f4f04824e027a7cf4f00ba4e242129393177a1c2c37a84971fc62aea9c1c04327054e0658f80f902561bf40a481170632425459e832717264e049c8c3c716d14e060a48b1f005e038436e86f327022aec87982b127074d745a95381805e052407086dd0e3a3d3c24d8bc7039e167c9c14f4fa7022da49ae8b53005e010c11b8bbf0c9a3d3c9c1c6ad17813fc62d985b904ee09ec7f88b3ca7034e4455d9383152a0214095935d16a6405402190cd1e5200bc0a49381167a08d436e86f301754e0e1e385b90b66290c59e935d16a604ac39386fd17260c9c8718277273e02449c1539f8c2a18146f68483032e4e0e58f80f927054e4609590150dfa) (ReplayFast.packedGroup 6 0x255459d83ab075225ca4aac00f006616cc2da81d90b7e1b1c0b38a56920b19fc33486710cfa485447e8ee5009e003c01986170b6616d45af8b4716562c345e981d907a216fc2e991091236295c3c481b90d8e0e240b38a12802f23f40478047006a3b6c33e867f0246043c07a819d10523b9402c805d001e126c24b801716be2d541e885030ec73ffc09440178cfa19fc091810f01ea23f402c80d1120a42b40938763069e005c1298b8b0a062e02482c70b0e0a1e3438c890517a6166c0e84905a212003a414c12300b20174007849b092e20a45e7812907a23ffa47ec0e101c619f433f8aaf17822db4023808f006a3b6c47e8123120a2dc40cb819d021d24160708bc1155e038c5b688fd008e00d40478edb01ea241424d8b74920b166c0e887190e0a42b427b850316d22daa47ec047006a023c76d8acf15e212cc58a890511fa025437e92b291fb2bc4259867f0cd219c433e849b242a011c01a808f1db62b3c00784eb11f92416578849b16ea12cc33f86690ce219f490a859b11fb2dc423c857e8f43109469b46ed9e521bf499e80a48dcb03840eb44c3892e2a9a1fec4251d5d003e007919f17260ff4261823b26ba2d62261c00f12aa16cc2db90c9098513262d985b91692290c86844c387fa08ec2618b93001e255484886e516ae169c26446e5a6ba2e4a264c05f00b608cc2d985b9159a2a24868909504120c6413b900d2241130e1fe8b93218e2efa1fecb93001e255484893650b6616dc2618bd501c61b9447e90c907fa2a740c9845b164e44d437687a1099219341e68b6e91fb130c47e8bcd0dca003c4aa909117aa038c8708ae1005e40847a246e5801e16cc8418b9306b22f1c54684c3153a003c4aa909117ba2f5407193651fa2241422d909d16462c9c8a49135160e1ba437286dd1e6243848d38ac103763ed2591c00f12aa42449b284c3178e2a745c98359151a3f44482845b17aa038c2d985b900fe064c87086d91e5202a413b8209168609fc0cc90d289872e4c00789552122130c2d38b2301c20f345b64b2389862e4c007895521224d9447e8fd102a216cc2db8b23005e1b640318f290dfa1e441fe800f12aa424447e85a71796116c23e8a99014a002c00691a10a661012591c4c30b4e2e4c007895521224d9447e8fd102a20d642d985b721920ff45e18a8d1532116c55fd15f0db1130e00785b30b6e2cf44aa800f21224d945c988fd1fa205441ac800f212200ec2d985b7213a0ff4035847d21962a3436c80631e521e842618bcb153244d459180a522aa3a1c55f84ff1fde2c0a546c02f006200b45468a809fa34d745bf4bc7801e25542d985b721912f0e56e8193164523f647e800e951b2a1c8638a8c952b01245e34955801e2a544aa4bc181c2036c5454ad982a2050c58349558c1a003c56c8b93001e00ec02389551db6023c04b8bbd879206a25bfc04500862d524aad0a31726003c47e804700764d1c5bf8bbd26ca185c30285b517820f249ae8367079a06a41518fed12aa116c47c93631fbe05443914bc1808e19c430686150cfa3fbc0b8852b0b3212b24aac5b317b22d1485c8954920b24140074bbfa6ba43425dec6150b6616e42db82091f260ff25d5c0e321e12e4e33886690d5d2dfe03f909c96a714542564b3d88b60ff258fc3a926a12c060a08fd095ff05c49bf4ad98c2a23f425846df82821b7a55dc60d0c2a12c254ac439213924162d985b707f923f62d9908290870d2c898482997d22f3c2818b0890470eac9a84763a1261d8c27c84fd16011d8e5e68503160d12ce02481052641127e30a860d0965118621b935486bf13fc7a5412ba2fe1c6a007c00f15b200dc095849f06be1d8c230815501fa208c0c9819d1eca06ec09a4823801e2b6423080fd093e0d7c3b1803717864d1c47e4461893e0d7c3b186150c0a2bfc2308bbf17863d0485384828ec719c433e8049009a14aa1afc49f09ee04ac2da90990a2a2ef48558aff06be011c0258abb16a6050c06a84250ba608ec41188290d9e210c3828b1f01f604a21afc49f0256145457f8bbf08c22f0c0078ad909ee23f407a835f02864aa21afc00f15b2127c095851515fe11845e18bbf06be42645de86150c0a16d43b188f91e8224142458b7f033644a45c948fd806e3b6c9938f4086bf127c095851515fe2efc2308bc321322ef40078ad902ba00dc30a85b30c0a16d42dc85b711fa2e4c47c8f4109064c9c245843d005603bc05a80f5023a0204106835f120b4d742e98b5286bf08cc59e8b7f063e0d7a47ec4611786127c27b800f15b206440cd8b1f152a050c06d80fb010e049c7a487150e0e15d47fc48f994d228e42b98a5c893f127c0078ad902ba23e224fc00f15b22eac8dd8aff08c22f0c01b8bc1093e4d1c0268bbd09fe168c48248f9801e2b645d591bb15fe118401b88f9266e4d1a47cc00f15b22eac8dd8aff08c22f0c30a86050a9210f489f449f801e2b645d591bb15fe11845e08bc3025618142da85a311fa2434482857709fe23e424f8bbc88c3003c56c819308c12efe0078ad9006e16e42db9347211e11862308b1e975704ac0078ad9006e185433e8617175601240aa80fd1f9e06ec76d809f015a06745e1856d1e812eae57f8843177e2c7a421c12b001e2b6401b80ff1ed205cc0db8edb15762eac025937716a64df41a88842977f)))) (q (q (ReplayFast.packedGroup 6 0x21bc43188b7059a014441e835d118218e493d885686bb00dc01c8776859b0e2c460863900a249f441e4055807200ec02a42cb80821b7a0f8c6590fe1018e2d58f3480ab1a2c2e6405187420142029c0cd23064672028c2f923cd013e1e880630f22402c2024009808600fc6868c61009e014c0288c0b00aa07c43168e9d1a0a0a6468a827b107220dc00485bf1a7611cc698429981d2492a0f8c03f18c21d340f8805118161d34004887705960144605874d10ee117c8008d3080ab0144605804f0e9a18c402a8435059634ec004887680ab013c3178631007e31843a683f91a6207c4027863100a2302c004845f10ed0146027803f18c21d3424b8d3b00a218c414f862f1a0a002414c88a880a31d3401f8c61092e34ec027860b0c062c3c5868fed08b611bc6a0805100aa4532165c435086634ec22f8d30853316fc698828b88660fe2029c74d0086343401f8c6105aa34b41648d1500a619340f8c4971a75014e42f88bd075221ac1dc882a809f00fc63080431a1a1d345878b0d009e0b340f0805304510026004864d1a29014e3a680431a1a014c587803f18c2013c20c8b0d059a095c24b8d3b049634543268847110e217c34e88bd007e010c1d6864105823aec36140538e9a010c686804f161e00fc6308b0d25b60b32027c03f18c2010c686874d161e2c3416882cc8013010c686803f18c22c34587874d00124b8c16640098086343401f8c610592092c074830300120f3468f40098536302c01f8c6104ee00140278053200e1d340048b0f161a09dc14c82cd05160a240f8429984ee0a6414a81f19a4a341418f81f0852f3ff4880422b8c9a10bc17a41f39d723f24114405d96e2035c5614017806a16e42db8fb68027017400780db01aa23f400b90cb14fe3b945448497152e0f442e98013150607cc54280fb0456102425a90ac8457125c54b850309362a8a0f9c00f092e2a5c1e88f6909362a04551850300b3450c402401381b6005c47e90cb01aa29fc7728a89092e2a5c2e98059008e3fbc0094059801e16cc2da803903e62292009c01701b623f406a8a7f1dca2a248658497152e174c023800f0ce219f430b867f0b6616d45428013006e055402c8a91070e285c1b88a930372447424d85251e3a093c48d81f38b7e2a1a02cc013006e2a5400b80db11fa035453f8ee51512432c24b8a970ba6003c9a28a870b7e0ef430b867f0b6616d45498389142e246c0638823132d004e06d8017150a23f406a8a7f1dca2a248658497152e174c068800f0c2e19fc2d985b503464d1454385bf0026284c5498389142e2c7c4fa4013802e036c47e80d514fe3b945448a8703b2003c8658a8101f2125c54b83d1009e00cc04180130f22442200bc8fd01c6003c2d985b91486005c5a085bf01c616e447e85b31486005c5a08bab1dca2d5c0238035011e3b6c07a800f07c20a5c5cd80590c2e19fc1158baf070207cc392872b0dfe0b2c5818a95273a2b72165c05906a240ba0f9c1d900b616cc87b81f3071a2852115c8fd0782005c07188fd17563b945ab800f07c20a5c5cd85b90b66290c5a0805900b619fc2da866917060cf418f89cd21ee1c9c3ae835d21ce08645d782cb12cd088602e805b0f9a17aa00bc0d5002e088447e85b90b66290c55580350c1a185425b822b222200d400b85b911fa16cc52180d51556088411584b3157a003c2df86170cfe16d45c9935d078e2ab455c83872212174c3c48a170e4e43dc1c6918c8457035455e800f11fa16fc338867d0b6616d42dc8aa70e6a01ac21e8ac10a5613fc52385d3155a241c1158aff03811cd606a8aa7001e23f42df85b30b6a1cd456090a709fe291c2e9937515591cd606a8aa7001e16fc47e805b01a216cc2da9375155a44242e9878f114e1cd478d821f15651bee02c805d0ec5088600788fd01aa005c2dc85b314862aac2df80d116d210d42499027158e013400785b31586396c11084b326aa2aa4560854d09ca28c2110c0350ce219f42d98aa70a523c6c5599375155a0d3c47381c302e24c8200bc49711fa005c0cb800f008e226c33e849b096600d40478edb01ea3b942dc85b3148619c42da852f0df608845648ae715962b3456d85bf0ba6140c52346fb90522c22110c059001e16cc27581190df61e1c51b800f07c24cec8849352802f16e447e85b31486023c00b849701a20884772800f0c2e19fc2da8b1316222bac590910903b2284c2e9878f07122c7450b873526a20eac81a42218b7223f42d98a43011e011c01a8edb01ea005c24d8497120a19fc33486710cfa4854772805b01a2003c1f086170b6a25cc509838912aa4d4406782ad121e4d4c2df933b22122cec2e9878f142e1cd41d48220921f16cc48785851229284e0dc82cb019d25ce007867d0cfe16cc2da810f15da4d9c0ce85bf216e295a4aac0cd0b7223f42d98a43011e011c01a8edb01ea005c24d8497120a19fc33486710cfa48547728059001e0f8430b81c507124d4454a895515b62d5459f933b14261cac37f811722020c9c4b94a13a1ee0c9c1918973972e0f1c5c04955808e00d40478edb01ea23f477285b90b66290c027805900ba003c1f083d112aa2b349a989730df61e1c529840492e73b942dc85b314862cbc0238035011e3b6c07a811722020c9c5a583c7169d255600783d10b6a174c8848a170f12) (q (ReplayFast.packedGroup 6 0xe0a5d7c3b5242d18fe31f923c9757335c665834919792e0631d87ec96eb135422083e7138e41445b787dd0b3a1e642324b6f87ce3b544e34b6b8742068a5afc07d1f4114d607085370a6a3bfa5acc39f1cc12d5e184806296ab161c2c28a40933718f431c899a969f09ec86d496b87b20fea081c56d020604824b2c96b07520eb44b24b3f84a609441504b3d867a0c3c114421b8436443247ec0f721d5204e01680dd1d5d0f1e1a581d51e5a23f20a3c1470a82204c1e34b3b81be44d2595c5f50be649ba593d13708be40aa591c0fb02d52aa60c08aa8964316cc3458682963f18d42c28f86963b18d42c2923e9627161431a86bf0d821f0c7e64b118c5e462a586c02f02920384367422b848a08aa583c15d22712c0e07d84fd02512bfe0cb8e5a95e30eac7d849e7849e0cf2136c26d07660b724bac6970c6a1f0c2c286b10ae613542a885f50bf21b0c40088188c6b161440f86bf0b0a207c36089750b0a207c576930914ee1a7c31a91fb0d2a1a5c4f349758b0a207c98486410d2e25d24f3c9e70bbe23aa576c63d2659128614584a1244e1492566ce6722550e5e13480ab02e63582186c3970619219e72a84b090a302d48f48f92906b00c40168acd181e20d4433838d10a12bae23a80ad15452b9e1a790b095bb1a942e0439d8c5a1ae430f8273073a00aa564c02d006200cc0178cbb17f211f465b485587420e7c1ca838b005a00c4017886d10aa20ec12d830915ba0a1c39d875115920caa56ec62711692b6e62285d318412b1e3138ac6959f11047c04acd805a00c46098c1709fe2ffa565c0ed06052b26344887e8b8304048e74393806200cc34385c0861b0c341c98f708f3713543cd475386561d4c1434ac7805a00c49464879856621e2560c0e121611cae87183270e561bfc08b4abf828e05346584035806a2bfa54ac03515292ae601a8f1c956700d48b649ad806a26b2557c035268d0c4e01a831288b300d422c4aad806a452a555c0351c912aa601a91c0954f00d49584aa3806a4a3a54ec03520d92a5e01a8e5c952700d490c468f806a1a3a546c03523ad15a601a8568951300d47714a87806a46ba542c0351e252a0e01a8f14950300d478d4817806a205a53fc0351f11298e01a908e94af00d486a4a47806a4112518c0351ce9284e01a8f66939b00d478b4997806a3d824b9c0351ec90c0601a830088a300d42284967806a3b7a4aac0351db5203601a880c924700d4748402b806a00aa040c0350101245613e827917d9243e13e82791829241e09881c8920b00d421e8f0e91fb051409348c180fe11d4885820107fd22f63598f9084370d4410d46ed81b61bb2178c0db05e122de9ad800e915f1a547e548ab8d023a8a454c0311e3d076602181d887f301141fc45df8b2e177a453c2fd23e9229622490a4913f1a14986488b8c52413a42fc38d10bd11563148ee0822f050408b43c188aa0f02038c43700e1221e0748a1285330b2414c48818b2a4bca43cc0d521e521de26d92828ef71a34824433d8d1a0cf21a1c68d06850cfe346833e8013010400447378d0a1dea366c4250e6d07660ec86cc90df18b492b486b874646c2431d09d1d25217e34390ae90af46942d08f32822f03dc08b484b88be1d32423c14101ee140c00690c0907b0be49884839912615cc44248378c061824258452b8cca19ac295482f809a012426c917284370abc11b821a86831a341a0482b8a2a3e92414c02f2559208e7978540902b00d474243f9884a0fe23f8c43b210644ec1ea91150a2e393c3168ee722b11bd60168abe880b052c9c08ea6801b1bd43c680bb001a10123bbc62313ed1a8e1e8841f07d90ebe09391ed075d177e01a86470d4610642ef92d32652089c2288f67026614ba3b1c43d2051029e13f80a68e9b036c89a412d84720d3c1b0912f02591cd615982b11b451b5e6438c7b055e326a2e6c2f91f920b5c75a91788503189c12c82e5050113d601a86750d024cc4941802a89df0eac49143f98062298a1e3c14702510f0613780cb013d0ee627a865509dd0e4e1e18f9c871319148ec907923a90b1e01a8049058d01ce06c80be80e3145c8428027083501be1a590e880db328c15a8da880ab096c36b8f5880a31874243403b85ca3d7a01ac035118100e612f8f52806f1a1c7e2403587f200dc01c8035071221bc12f83b900e500d642b83c700a201b401a803900e21734181803b00da014403885cd060601544558687116e188c1e3806f07f2190401a803910c61a5c35e8725103a21bc3ed87a507260f042e0864f181e117c43c403b871600ea2e6c3c700de0fe401b8039196617346b383211aca0f0c43183ad1ad1173601c83bf1ad20eac39a43c7916e0fe417183c680e717341fc406f80a201b401a803900e201bc1718303079600ee8f488b707f2190401a803b00aa227c45580730c461fd432784b9097621e4318848680df22dc1fc806f078f0b941e3883c80df22dc03788ab0d1600e401d85ca80e70fe440a86bd10c501be440889f00de00ec03985e10b7e22bc6b7888b0a9214cc6e64735872a21ba392c3091fe91736320838910c6415c43743f980a2212a1e3c3a123cd0f0601a803904ce0e4c83943bd8d2a161c35d43b987161dda1c4c68d1ea90e06183806286bb1a2c2e542cd99e2169c67a405180a20e548cc882e80a3) (ReplayFast.packedGroup 6 0xc40168bf89b2f008c8354b65887a3012599c00f05422a2c5b289951665349e1238ea89a1334246f48d27069e367a684cd971a360d246844d9786960d446cb4d9986960d446cc4c97869642c2648c0250319322e2ba891098df182c98c4c5d8286053c68d4c55811a2cb2087c10f12a9050602d80e301aa32446458c9718de317462a832702813c562db8f5a9e27038c0208143229e3d4262cc04118b13c3e07192089a0f01046834c8381c2320a648c0e319212fc65f88682995705246554ee38286499c0e64ee180321a0a76fc3a11fd93b6e89e802903b6456276ac0851d4e4db438d82e5212d310e3268c429b9710ac2128dca9d93276c10685b90d053b0e11990891b193aee13c89589d6b19346604ba9847e0c8c5d443ef806216fc21583ee9a0f01140218d0698b3010c01f8c589d5309046bb4ea38096092c0404e97807e3d1a606d12b1fc6303265fc0d5197d3a4e2d085a71bb93a46305826b04c63eea743c24715d10f1e07d83c69d0b025c0d9818c9233011c48c4e67802a02da6e7c04b0101370e25d86f092f3304c4bc4db5849e094c19d43698d1a0da43574c2b81b6038c6154d0188a239ea5f9c0db01c603545f94cf99b6a0d2c6e143fd87fa373a655c14f028632aa678c04701ce0202641c0d501c6320a65fc14924920732658ccb1245a376a658c5a70b46375a657c0db01aa2fba5fdcbfb0de2314262dca4d0d85301695c84ce97bf181c30c848897af03140794bc984862ea60a5903706c52d3e6028d01169e33e213dc27b12b12e7601f8c5a919717844654b8da4721c625c2ccb119ca086c65f4b3b85ce3bfa596d36b01752c960a18151195d0ff602283fc961f03ac6964b01820a04e2574c4311d612a960a781cd1f7e1c7254dccef0b3633c24dec0ef099d1c5e0d78eee8e2b0d3c560411b8692046a384c51f0279046e0a5903902350c9631785c4800f1adc7338007064a167c2d08e8717ae2b7c0ce8193086e05742bf854915362c9422d84f70a2e1d3458286e901f61c248564325800e399c35b8bdf15d2038c2d385a517ce2fac21b815d03263a140ce8b2d0afe152455286ad08b6145c5c6874d0012053c69d86e8800f001c1928bdf0b4e1ab45f343258b3e16843568bd6800f001c5c685a11709001e19280070b423a1c38b81a103321c5238bc1110d6e19ec5ce833f064226e238ac5a11536036c35b8e87164a1c5499191348e2b05247544007864a05240178e6717be038c2d385a517ce2fac21b8007034206645528b2d0e2a1ba42a48159001234ea38ac84b16761c5c5e4400781c605240178ba906420734892871d000e34ea192c1491cce13dc4de8bdf01c6169c2d28be717d6145c58780f7064a2ea41909124864b03dc0a481a103322a94596808702521c545808707064a3ca437e884b16763b0c08c49bd89ee1adc2cf85a11d0e2f5c28b8b05100a2c0438383211e522e740d0819915362c942bf80db228d26e64dc89bc9d0f16842cd8bda9d0b00bc0168ae9033a2a9273acf4117b539be3028615090d39b632682f69ccf183c30c84ac9cbb1a3419986828b87170c1ff4e49852637b26c6c245048e08ec6c64d7186420c9c6b84e23a03202da351d0230d4537360a7934a9ac305645564d3b848e481a69bc4ff201212d42054d318e0a4022164c2c90eb7092c114470d847e0d2c87d875b0eba1c1439390e5024d05060a0834b0e1a01ba593cfaf005522ae18a88aa963f135458f431387060e1418986750c2647ea008c54309d2002c0088b26859713ac1654b8184be2e02595cb2b247534b621c84ce992303546484d2592ce3a5a68fc2631a1b16cc317861e9a0b1a349224cd7808e2ae2665c439205132f6210911e851f0a3c65dc1dd040d051e07d842d028d31ee123802f02964082636c60f0c3212c204ec097013a0b7229fc4ff01ee14fa03ac07b00e9318629992f10b0e397a610cd811bd60c8c6724bd58c8e4b92508c647142124c60108bd4925b24c44964c0b83c608b24a9cf6b1816106a4a5c0fb226125164a285850b0e252a4a2c9530b06253a496c92d128930561728038923303a4040490d9206243448c4c118892190c2584935875624d25f8c1e504ea2f5600f831694d70c1c34b923a942303347bb49f38d0a39b466949ef9cbe4c224edc1df0419272e0c68021062d06de0db85989387096c94449bf84b60dea4ddc6391edd26e64dd85850b0e26e24ddc9bf0b1226ea4dec9cb1386160c4de49d18d0a1a244e8490da4a624324cac27f0b7e25624bec0f7108525c603c807f060524d61d4896e922b2454636827b17e1244e066908c921727bc1d48a6a9207240c48985831215240e2c385851205237e0d681a291a3237c1d688d0925b24b41d6893492632f54498496d806600c40168c1092c7258c50889f3074e26524b1c96312fa0eb44ed496387560ea44b8492b92c624ac1c6896c98270ea446e48ef87560e9c4774c0fa0f2083c17d82d890bb1a5c1a9485390a64c0442e4c0b804e00a418b4bff80fe01ec2a44bed8b7e10ac2f649d98ba6388a4d4c9a9060e276249ec2d30922187a498c93d074e24c25eac3ab075224aa2aac4410aea15525e9c6350f863b225e5cd791bc20c8c66b4bc7861e08225e1c24320b111663238e6e88af115c22c4bc18b2a2a725dfc029004a138a0c1c3150306))) (q (q (ReplayFast.packedGroup 6 0x1bb483c8d8d1a0e11b47cb8bfd1b3e35ec77f46ed985632ac7a98bf9090233f47a08cd115ee1c7454d864d1d6104b6615839f0a5e04b43418f1f23a6420c2408f4115ee193478d8c011be904b65ef80071cea3d0489d8b0b19fa3c4c5e2409782ea05dc0ca86a9065e06b40c88cab012e06cc0da804709ee0e2c25c8ab901d608cc26780cd092e35bc22d852f09b6284c0968f531fc2172c12a8fc504221bb457b80e119a21c6438e8705204234d44028cea8ddb23e4820863712de25f4327859b0dda1fd44b1897b0e7e1ff2096c233032a0644655838b049207dc68391db17fa309409680e11dfe2e14215842518fa34ba612cbfd1a0e32ac47c863712de25f46e5859b1dfe258c06d8c24865f06440bb832e880b338461e8de9080a35f2197c3bf065d33f67618f46865f0cbc66acf4d0b2e12ba197c3bf0b2e10f48e381c91e9a1aa409885190a1e35bc19784cf00ee0344508822f1e821b5c1be8cd1a4aa07340a78cd486fb1c6438e8f31017e323462b8c7b193d0cbe08284cd0892020425b8e7b0c1e1834341837d0e8a0954197801887f30fe41238de2991330041fcc1cd1dc61c7c68c83f919f932066178d13190e331c8aa8f21100925be82082e512f625ba63ec8050e0a31ae38c9254908f34746468cd51be2211c6fe4b23811a2c8a618c0e10692300254dd0211c410d261a583491a1501be61885a11bea2a6c69c806f1c4d30c667b8dfd1a8201bc7174af79b6e30bc6e38d13130b091c06d8af692f7264c2b9898e92df25bc4c2927d12f511b680990250c0e11b2614cc8d1daa30d2611ccaf19a207347ff87191e6244ac3268ca29803090c6f14bfb995e308c1238b9d17f600bc6008c891902166c212905898031bc46188c011852211e212884698371bc405f82b30562306a60cc6f1017e309415a8c1898a33f846a58dcb0e0e1b6436786fd1e623f8c6288c7d220231aa6dcc0b51e8135de2d2938e9a2b2c440854cd1990e30bc6eb8dc30ddd33265aa8a6092fb25f46dc4a678c8e3ad23d0c42f0bd51c1e06a80e1190d1bb63d08a670b363edc66386ed0e0d299e0e889630e361bb46624a3f9aee37bc6fe85bf147d296e6b98cd08ddb1bf480886ed18010b461688e9a8f4333246188dd30f423452529cf8d232e3a748254a3f947e294c52d8a669fa33f446ac4fff8c9a312256fc6030c160b62568cad10c9a2b7a7fec64d198d3fe607080d5191125f668a8dc912fa33227fbc14f028634721e3c64d1b8e36dc6a58d13029e0f1a7faccaf1952377c6278dfd029e3b5258bc1750302166257bc34b1bc52ad657b8b17156a388e0a18c5497e32fc47114ff1a01e08c4187833c9fdf0e345004fdf80320c5c0f282a29fa319346a548679822219a7e6c14919a926c664d86f1188126be4d785e113612c465858bb910862e22100c20116211d9601787649f9718e45268ed79dae193a7e2c6230c4e2562485ca650bc2242c50b4fbf978e083a433c449204a219c2404ba9975233ba140c1e9050137461cf85c0825b344c6e88ddf1b6e364c0a1812c927b24f404d4caf81c232ba7dbccc71ba2377c68985031009330e4ac85e112b90cde19b906486770cec6614fb19a4e3bfa6b2c15f0a91232e2ba898e9193232c4644cc1861e2a8c5e349cb873e272a5d4cdf517523612271c3a103550f661ec84e2981b3b848c84bef83c208a23a6c1cd0e321c6c7988f29181a31943a68bee996711248c3433b9aca330418f8cb2815f0cec0578a829f5f18c415346118c0618427d3c36706790b2e11b82ca9f4315d44a8494b9a12252a687c143029e343a7b0c2431dfd322e0428b2c8e6b245c64588fa8daf1cd436b8f611b8d3e461978f8a9f1315cc4884c2398461bc463e4863a01e4562236c481109e112421d886307aa12b2147c62d0b8e411c147846c9f0f024405b40518c1601427b8d19f1ecd3dbe2ae857e9ed73d9c0ce8e6e889f32ac7d5409f889e027a469c0411a69231e46382e511a53d9e302861509053d96302861509152f1e19d833e964f41d40c18b2686772f1c19d4f61856a364a087c67f0cfa043a7afca83067d35966618327064235925cec04117393d6e21d83d69eab363468386dc984f00cc0168c269ea710ec1ec91909ea305645804b6596ca12027a3c247048a09046b2491b8bc6179c48d412d8a0604b239ac7350dad2aee84c8aba9e2f11248da4eb19e2e34e46fa8d7b06963aca474c14f1d61239e47485e111cd0aa6302861705513786146829b0c3d36563028617054d359e3048fa69a2f180c9304d1184aa0b640ee820c802b446c00a818c9987359c6d88323198533fe4d984bb139133e667c8d10975733fc5d58ba91a2e37841a88d94853f0a7c8a84eb585ba18742584eab805e38c60a48efe9af710ac2128e309ae705240a78eb499a305240a78cd099b749547558094997332e46b98cdb064635ea79ac3a106020f3a65ccd7306420c7c65c4f2f8c4e4af2796ca170bc228526f1c14f224d35ce6b98cd1064e378a63cc045008600fc63c4f1f87420e54770cec90b663b82648c02119213c3e1d083ce9b3f10bc6cf8f0e97fb00bc019802d17f93c761268c0a973b01145ce4f1ba116342278bc045008234ca754c233045e3632621cc5d0286053c3268d0e984f310c6134c2b81c230aa6cfc0e30b42002477f4bf9805e) (ReplayFast.packedGroup 6 0xc5c0f182d907f210bc6b981cd1dfe1c6c0228043000a3ca40528c1c87f3309c6158405125a296c0e6871f07fa0b9430c88411d5d04a6376839518561a842a284f70376142c2888513195604a456483f91e2a464467e86f7085e113c0e680450082001438d8c031a5e3ca489b46f798563c6c67c80f50ded0fe66558c2b07f104a665583a120f23c7c6c68d0701ea21540e68eff0e321c743828129085e30923a6d0170e3d025e04b83c787160e841ca88ed125223d494f88cc812f00540cc86a907160e7c1df83a1072a1bb4075849b019a35bc8819107038a2154238850f1cd204b404b85c1078e0c2c79645c19436258460a8a78878f1a848ef86bd12ba274c50b88b1057e29c2096c9f70bc227e204bc99d12fe2684497863724f901be5378a0f13921dbc5344015812e0054419806f21763dc404ecaaf1e8101be72d8395073e151c2a28015012e20cc35683bf1e6a1a84354893d181a1704668812d0e321c740ca870500de145428b809d01ce43747f6406f9fa2303427b8843078e3ff403788050a22347463d8d348b8317040908eb717f904b652d81a518464bd4168812c8e5303540e746f581c6215a02ec14900b91bbe7d18ff08cf315cc58f464b8aee27ca1d3c3a7182518be57f8e588c3b05445814235874220f210fc235043d0b460d692f681330264168449f9576127a30cc42f1af518460a48b248a5f10e48ad44ef8896496a236c63b23b911ae0128a92846300c4394422b87462a1a0d9c62f102d052e06d86f481370394115405d81b61bba027c61d150900562a280151cb6151c04b86ad077e24f4007803316e22e1c5db8245029e10ac0278013092e2e145e7404f96e2091400780330b6616d402e8ac3056600fc48d8fa8802b005407591030a8e335c11984970d521ab472d8545012e24f442a81b3073e0e841ca8eb725ee0694403847b011e411c04d8ae517a22e245b98bc5029603840228425009d06ce04b8e5b0a8e00540759103092e126c35486ad0d4214bc33c84dd1ba20e7c1d0839525ea0694403847b011e411c04d401589de35bc35486ad1cb6151404b84f7127a215404e8015100e26f40cd904719560e7c1d08cfd0e0e33440d98719198e344c38288048367038466887190e3a246c4648f310dba0b9405f804118bd02762a385170c320aac09a4015995e025c72d893d09de35bc35486ad0d42151400a84cf00ee02746e88aa1158a11ac5b9409d8a8a1a8454d8caf012e24f435483bf0d5a13dc2368cab073e0e841ca81a51852334467e8c910e3a081c3af822d06c630c46104015812e396c49e86a90d42116c00a8dd115421bc45624015872a13dc04b8e5b127a11b4356854708b60efc65584cd195e13bc6b786a90d4215140d289b11852324400a812d186206cc0c68495013a08c20d9c6a90742112422d8caf077e1ab472d86a1096e39ec29781b30c223d4c4b78249136230c442344ef8a8e35bc35486ad1cb612e42a280970a6213dc2c085110a2a192c0778807137a066c1ca84ef10660202277d047071624a41df839f032a33f43a6891d122e21dc4f785e111ae13bc50b474d99562e7415682d704921d3462888f910ee1784532474d995618e49bd80e1039a32241be927d10ee23c2325c3951ade396c2a2864b099e01dc7a085150d520efc35686a1073e1d346e88bfd239d1d363568515077e2bdc04b81a512f63244116464b995e126428a86a9077e1ab472d86a10716116c266897d032237441cf83a10c36473c16e8ab501ea053c588864b0e9925ee35483a10d5a14546558caf077e1a8404b82d712f625bc5ae8b0b04362ee24bec39f08b61454288850b0d520efc2a386ad0d42151404b83a1034a365c00a823313ea09245fc919117f62d945a7908d021625bc4be49f58d5a14546558caf0d520efc350809705ae25ec0e687191e6227d460c8ab093eb25bc60d8ac493973acc2f385e313e925f66938bf919562e746578eff085610946008e3292f70e540d285130216272a4b7d04105ca0a7249ec91710ef3e2447f446b9fee3b5204dc49d19ae441404d893d05a2344204bc3c9012d0fbe27583ee853b25ec4c1416f808a00fc64f409792fa066c4be8acd1dbe05bc7b8897d159a039c02385470a8a020435486a1011e165c04b83bf038a143c28b813308923bdc75284ad0c1e1a0c3a28255053a341476481df154505be4be843d1ade201c4de847b0d5239a4350854708d621dc0778597012e05bc1c583bf0dda4a040e2849d092e023c67880cd0a1e04cc1198017005609c41cf83a116ee2fc2325c64b12dd2dde5bb8ae5178a2dcc5e88149085601144144b7791f218dc4b78b7716ce166c4854c25995a34cc63d8d1a981b03840718dd698033c546064bfd81ea2c42469c04511a52b3604b8acc8c33183c30c84b697f72e746578dcb1a1e3bfa4bec97d012e165c1df839f24e12e16022804e969f181c30c848a959b0efc37648439a72389c6fa80fb10852ae641c88a295373e5c89d852e92fb025c0d246f79956073438c871b0e0a3ca48568b4e8ddb070428a81c68a1b035c05f86f705dd11b66178d13198e321c5668804865f32bc6178c8b190d06ce27b845b190232ac5fd412d81ea345204bc32f03661a942a385450d5206b40c88cab036a011c0b8819502ee05d479a8035073e025c615812d0a1a)) (q (ReplayFast.packedGroup 6 0x285c2f08940927323ac49c89a71396379249cc9590bc224e24d3c9a7185a09fc6b549e59bca36741a78d20934f09f413c8c168ad308c4059856911ab132c421d067102a410a2b4c231100e1adc24c84cb096e406413585688adb038406a8c848ad305dc0598a7f102a2c42165c17b1de646dc05a886f04ca10e40d582a1099a488c08f8842846349742298b5f0462069c16581028acf035459642cb8ada0d9c821423193d605ec22982cb0936127407584970ad2159c69684cf1efa107411883cd208508c61358b5f026e0f3c16c81db11aa0ab448f827712ca063c4d3859f0b36376c6c38cf30c2208c24d3c9a70b46350471e8cf71c7214fe274853e934f33d46ee8d89029208c6070832704610b2e4f58b5f02f60b2c8148ccb079a01fc25b89a717e22ddc187864704d60cf40ed82e0934f114c35b82f904ca269c0ed8b3d024206ac14d861f0c8608ba4d3c26508a61adc8d9812103560a4c14d81e70c3e1a0424c8566859727ac0bd83cf059623561b38bf0896f114c2b48a630ac64c7a165c9eb079e2d7c0bd813708a629fc13b8965100e26f40c7841d11aa10d42b485671cf612dc33586030c8645e48438f9b068a0b2c2cf8979134e1b5c6528dab1bb608ec28649a7a5762ff41d388e692f3167c2cd8e2a85972394165931717fa27946a083511b5d0b2e7228ddd19ea34fc71b8dad1ff20b2a46ac17b13d60f3c4b2849909263f2446a90711f4525960d58845054123564f584991f9209dc5af817b026e114c53f86b7031e0a7c4b2931717fa1b5c4bc88d492cb2ba42d18d811c0634ac6d1872b19c923464688965134d2ba66948da11c02338c3958d7e93d7114c5f68a7f0776191c22989eb237215a425b83c504d610d458f841a93d70f141e184930ac616045d68bf914fe0eec323817b17e20c641d28b5f026e114c4f58ae9059e39343198f991d162b32574cbf909720b6c1358a6316560f7c1ff85bb1f322ba24f5ca7b17fa3fdc6098c0293cb279429989ea982728f42998a5095b700b456d88ac980732bc6258ca51daa376a5fed2d114792ba652686bf103e1b4c6018b9d17fa32bc6c685a302a22ba42188db7185217b2601ca870b512ff601688ad0b462b6a0a9c1531d0d2fee4f4853313c52fe60778f8697e32d7c5688121137a06aa5d6c453175a2fb624d85670786410a5d6c45317120be4323826305b62eb45f68563092621ae1e1886b20e23a2a5f6c3c304552eb632382f904c60b6c22986b71a1a2d5c40389bd086a39ec2c0856307be298c1138bac976f293435f4bad874a24a452686bf10361e1447d890911fe392c48e4b8994fe0eea5c2c99b0d812dde4b8902896e738042d18e0296cb238c47a88cd11da0c1c4df4b5d8b4605447d842f5973a324c7058de51b7a30e42128247029e3b5417a4b5785f2098c1508d0d248d2d3e98e827503ca0cf2595c439086a0f7a049c61f01264c72592caf30b4a389258fc22705b52c461dd83ce960b056c74f836502412c0e05880f295ff09345f74af798763fec64a4af39c56169c7134ac586122b1242bc4530962104420a808114c609ac42b4ac59d424aac1bd4a9391b23d022acc63924e61562542ca8515250a2e14592ea95771ad45ab4ab1897615e463049a395622aea48fc9a31589239671685a31c5d233e47b891f11ca217c4674ad180f201f40908996959b47fc19e4ac59c2a167c70c4abb9c2a169c7084a939526167c2d08e3e950b166c54249a38b36268a55ac2450bd92ac62d185a51c1d2a861208bec9537169c6244a9984ca00aa549ce430b4e3912543c8fb0af223fa542c5a30b4a390252dc0d518a927d64fa8d5b194a388c69e49f582a2169c6ac8c55194527ce78487c30c6925f65aa897d14a1268e2d18e1692fb160c664497b8b421694717495d93423cac50d491b92360abc1598c629237319c1588d4692170ed40e248f1801e118c22e8a9891b3003c1f080b51ec9232e2c2857309aa2caa458c8cb1301229e8ba9356912f339487a8d2a90fb28ac2ba8a5e86ef4b742b98377141921ce07080db185d215e11182da90ab10ac007484790fa225c1f38872908707fc040484185b60eea41ec55d105d20862be8aae895f011c02684ae902f23cc1d588d88f9f283c4c9916713e11dbe7c787ce8e170c2c18489a28deb0e7c1d083950e16001c37a470b800e29ea37aca1913aa257c37b904d1e1a208437a46f794320ea44fd46f59dd235bc53b461994320eac4cf44898ae6297a225c44b0911183e209802a8a27112498d444b889647ba285c34b05bd025e2f28efe800f0f2c00340158856109470d4007802a066400380970cd2181400a919f002643341e4800f006619c430a867d0cfe142c28a85112156310c1cf8cfd1dfd142e90a931b0afd0e9e1d383ad11a912162108058889f023437a44058b42073a1fece590afd0fe63c38408801b2014006870a878f1c6c99c43bf86320832094c0fb2159001e1e380150332396400a83bf03321bb49408395073e025c0d08c2b033e1aa435685470d4215142b884f70afe116c09486070c1e186c56892550e321c7c382879f100a0fe40dd8517000e175c1fe8963114e0b640408ee712150ff60038bb122322eb21fccb050c9a2bca094c45b072a0e8461586a10a8a04a40e292950a1e145c60086830032309c028848519fa) (ReplayFast.packedGroup 6 0x1a0c18b81e503c60d1456f8aa683bb04dc542856502fe05dc0bd89a314fe07747cf82fd078a08c418d862d1546487c2418029031e0fd49108f5f02c24b7c4e6931686370bf453f813703ba0d9417d81770c8e0f141188f9f0d6e24a44d183f106362f1c0c7884f0902458c8388f2d075223b218dcec706350fc647583a911e50c6e35888cd07e226ac5058a15140a1a5497884d30a6607bc40d8063063635d21f8c38d11c50bf60ee8137150a05dc2b1817f02f629fc1e782fd0c5a2a8c1dd826b154d0bf61e783a5026e07747cf8a8502ee160453f82fd12524c2440c876702c62d9434688cd07e21a7c35743f1a61220643b388f5138604b217ec17712490bd616d838d1e590b6e4e785e113a50b3e16788190d7e1b0434a86411311077609b8a8502ee16044d18a7f03ba0b6c1b282f905fa0bd496f838907e2249217ad2a105e90fc617c8f2f05c63f2c25d88fa86cb0f14118817706890b6e09b81dd078a0b8c54281770ac615940bf8581134629fc35b836505f218cc55382c504d6461c16d8a63081e273495092df124a0b2c25d8cff1fde330a1b2c13703ba0f14118817714fe0d1698b895c85b7191c8c3841514c609ac11382e084632c942d18af283bb04dc1e781dd04620d1416d856903562f5c08f82f5959a07f41018a6301020fc4207843e85b71adc54285650c8e347c38b868b02ee05ec4d182f503560e24568812100f60b6c543833a85b72a1415682db094e0b5425b42db8c8e461c74691d319760b6a1a2c6b7150a159411886471a3e268c1b292bb068a15a60c791ff067d0d9611886b7150a15943238d1f13460bd495d834592be0cee7ed844d04fa2a6a17ac6470d163fb47c391870712395474782db0c1639a2179c18f0162058404041dd879e04dc54281770ac605fc0b189a314fe07740c791bb0462191c5eb82f5023e0bcc19d8633154e095c16988571986239c226433b826e2a140bb81dd237608c417a82f3023e1a341e7818f17ae191c15685630d6e09dc15081ff03f20ccc0408a630d06103c34f886b096d0bce08f83cf031e2f5c3238c2b150a158c0bf817702c629fc95d8ff71fb60bcc3198aa704ae0b4c42b836485e7047c34683cf0c8e0ab40c786b704ee0a840ff82f303f20ccc040874914c61a0c20e840f0d3e21ac56d8f5485eb0f3c118817703ba46ec0c78137150a158c2b2817f13461adc19d83450c662a9c169826b230e298c106841505ea330a1a2c647055a2a1413b82a116ae0d142539071096f36346838c2b096e10c465881510b462b6c7ba44b798560fec0168cb1188619347ba84251c750cee1e7823102ee07740c783a5026e2a142b1856502fe058c53f86b7067618cc553825705a609ac1b29187082a298a19dc6470b022d5c25390710675022e04580890c0111361fd827d19610fee62385a518950bd64d38cb10b4e243a0eec137150a05dc2b1856502fe058c53f81ab05ea3fb44cb863300f201dc1ff8fbf178e2c44553918704ae09ac531841503ba0d964ac88ea85eb09dc09b8231079e1c5c17a433b86762edc494433b90361e145158a3b149e392c53942f599560ab4658825d848a4dea118c3cf02ee2e220eec1dd0976193419d89ae83bb32e40d989af0af226da0d9ce3f1c6a2ea42748cee826f08c409b8e65034e06a427080b30366056c0908365099602020d9d0431cc904de1188137093603ac46a413784ba0f3411881dd026e06ac12e80f102f608c424c84cb05ea12dc1fd844d0d6e18b40d9861f024209ac03a44b7861e047c19e8473849e02021fdc3c5089a05dc2658029093216040d5811105c605ec0b184b914fe0fec09091b7091601d430582e1044e233c1658a771e0620643b386f712810bd612e8a7f046204dc0bf81770926158c53184ef096e11cc22684990d6e187c12b84cb0b0206ac08882e302c612e4838856904ea273408f88cf059629dc475863d05e915a612b82e31f5a15a22e4c5c90c43237447788f68b930e9c40b87771f9515a62c08929133615a47e5877710123cb22b4c99b11d60bd640488f2826f09740bf817702f608c453f86b7100e063c25b80291ebe04dc0eed04320cd04de23d818f016a201c07882e30972160424c8493203209ac0ee81e1060601d42e48c790bb608cc09b83c505ea2574165881685eb32ac7f088e3184200542d18eff01aa3262177d2df170a2064167c76712710b2e7e28fca84bb08c426584cd108608c426684cb0ad206ac165817702f6058c22684b914fe160424c8493059e122c25b860b0c4218b440a91bb173a044465783cf074a21040ed81e312da41c419e8121027e0eec46782ad176e20643b389411f96091417a88e708621b3c36e8f310e920bbc48a825d01790bd617a89a711912506475895f1386286249cc9d5158a286241aca731ca62752167c4930932158c2c08231099a132c2b482cb089a12e435b84730c3e06ac0bd8b0504ae05dc0d5817b02c629fc1e782cf077609ac53184ef106a176c473cbfb12b2304c31c88e7101228242998a0291cf18e449c4835877646ec6578835041a294c47389e5128225647e2895b04fa3f2c494495b9866301c1a78c1e92b329dc53d863d101228624a0c95912be25844ad893990124cd2473c8e711d520d656691bb173a048441a813f20e2363449c89e525be269c4ad89591012))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0db8b17031e02cc00680a9031a0f340368141083a103c2198f5f235a3b1c14a81b2828332ac0b080811d4608cc1278c59159205040ee8efe80db32ac0b0823119662e744b883031d4608cc1278ac90282334477f837d085e01b20c6c231134632c41e78c8304f20d9c40a86ab05fe3dfc83283d6815308c405483cd02c232ac4968cb30c8e2734207841d08663d7c63791ad181e0a32006c0b3031e16640da81b1036e2c5c2c081630926126426588070136063466f8c951c2a383469180d5084613fc00641e7820616640da81b102e206dc029800905a2079c812884f09022f7c8b1886683cf06ac2cc90410136132c266845b05de0f3417081e685df168c61c86f11925079e22d81e685c3047c040824f1599079e090807b027e01d416f85a303ce1bc413f8c7085bf41e465d919c83cf2fd460381e701aa0b7c9b442d1889216640da81b102e606dc58b8581031e02cc16889a30462410417783cd02c20bf44b88cb30c8e100474c8411081e182c47c8f5f05c24b7c10887de85fb02044e68db5053a4b7c1d683ab13bd0bbe4d18cb1079e09e41b3836b0d5620547bf820f0b4a168c6c142d18166063c2cc81b1036e2c5c2c081630972124c24c84cb100e026c17183cd031a05845b98081139a3a8c8d6824f053a176c1bb8a3d126a2eac16589dc831b0b8c25c83cd02c202044e68ea3235a36d42ed92df05961864177409b87ea0f3a029c0090206026c48f8a8517f206ac07f829b0676014c0ba817d120606340758491019e0ecc7b990750d0200ac59584ce831b39140a880db150a32a4197808504fa4db41fd82ad16ed014e04d8009150a2fe414d833b035603fc48f8103031a4bd474282d1092e0fc417e827d07f60a640298b7687f7377c2cf8dda85fb25147228d411c7a036c27f894f127e0ea4771418d813600245428bf9053606ac07f891f0206063483d82fc865f25147228ca901b6054404290bd03990bf619d81c907860f147fb82fd04fa0cba19dcc4f0b3e312a17ec873128a37f46ef8ff5114d0636481818d1c8a313c654808301b60bce0a88b2c8537040c7a040f38b46313204dc0090206166458b81b7036206d417e8231013603cc1e68f4105e503ce11889a3079e03cc14d833b06d620544968a670c8e10447bb43dd8286073214dc29b0b46113204dc103036e002417e8231134616640da81b102e205cc58b818f1bda3e1c65883cf190601e403b8f4105fe2afc1b386a70d5602a413c809b22763b6c1ebc5a71b09026e13c92df173a299c04d8643045e1b5c49583a912fd026e5338c6d0962175c1ee83d7045e3b8436b8fe10136361217fcca50c2207341598b8c84d709ac32382dc85fb16640da81b1036e2c5c2c08bf90926126417e83cd0932124c2cc8171036e2fc4665902916ee01fc56690711d163a448ce42fd879e0d9c1e782fd0d4e0dac2eb8f77045e1b5c49782ff07bf05440a18d3c85ff32bc19781cd0e323cc457b80bf04fa2fda17ec3cf097221f4353836b1e5e175c7bb88b105360b947e592df0b8227fa14dcfa1128d00260818009150a16640db81b1036a0a6c9178f40853708c414d829f079a0bce7fb8bf3039a1c6479882f30b4e34e4651850b1be90bce1fd912b19490a7e2b183ce853708c413b818f01520bfc1e6829305e63fdc20e828d851a0a560a085a719a237e469e874d1b0d0a3665c82fc82df37e467988fd1a7902a61188cb11906091430881cd26f61c7c159874b1cda328a004c103001205bc05480b508b609dc2658301027e25f41458c4f0b460a2c62640a9820600240b780f1016a06ac7d6845b0b32126c249848f093206c42658301087e02a2145d1811f8d079e6198c3f0696301a054c13f173a09dc0a99071253a3a240f38adb1a4e02a42188eff0513036c06a8bf68153312c06d80a883cf168c05480db01aa2fd2054c1cd0e361c74794875f015230cc4ad824706c105be05a81ab01fe18c477a8ef31ace158c134826509160f3c01581b71d0a0f548c140098972040c7a08b5f00120b8c17c8ccb2052107421a81e7079a0f1419291ff02a60fc47ce816f035603fc090907b0d1a0cf43578289052a1a7c88281c9120617220b7c3cd02a6063c149828d05363f84882897d02de32a472280d516b9079e0049029086a332c0818599091e12640b98171079a0be48ff904307be00ac1328153253a41c474481e682a7199c33786ae80132d7c0818f41053e00242b1818f100e26f4580841d086a234c4be8ddf1c8a33dc71c8d4101c213a412286de80133d0448f8b5f0a1a06ac6b38d1710e603fc09083191f660a2c83d897d0012054a286c18f100e25f46ef8e451bfa33dc71c832109d22f2214fcb5f1e8209dc2cc849b092606dc24784991f9e4a9c1e785630d4e063c40389bd0bae10747d186d70aca143414f8bc516162f44572853f17c514362868d93198e36fc689872b1ad91436122850c8acb32746528c5f18ae14fc64f4563835603fc4b241539bfa391471c803302a512de1d58ea08907054477f443f831e2cfc74f43f5899a132c40a43f192f223921b2c43909150c6e1f8892685fb34e46c2870d1be9077621784311c7d05ee83d81c0826f293435d4103826e069c87c84532086056c1b38102826f04dc0ee83c3046205dc542856302fe05ec1e183cd14fe1adc1b386a70d56) (q (ReplayFast.packedGroup 6 0x24e0058092828f126c0df84a71c4e354c7158d2b1c4213fc0a341b794aa291451a8a6f14da28944f8869d1375002e04d8599001201b4953800b035202d4004800c831b354462a8c948133124c04c400d94de264c320818c8017166458b81b7001a06d44b18e2b1a56326c0a881d101aa2cb438c800b010a1c146209009031e02d4710889719ca13a493f418d94aa29145378acf144901b603681a7031a1ae453f8f050b3241ec1da91c51d020e640c181c10cea1a0406181dd82420ce403d8303079d063603681a9034e160400480a920f6026c9628f41016a29bc5078963053a097c5228a6d13e21a544b7881102a7084410c814194d204ae32191d8820729bc0798957141e29b494f89f081371654054406d80da024e0048b1702c602464ab8a0f04b6283c5378a6d13e218e4404406d80da06ac048811f017e06dc7a0829f1e2e11247c984390601024658b8163001202fc2cc92a7053a01be50789c914de0c241d5810280db024458b818f013602fc2cc81b502e236e40378f4106ce2d640368cc080df00246dc80f31e8201bc659809301ce28d2049d08307123952037cf41016603cc14e8a3501ce01bc3218449096210cc049881502a5040e52a88af148903ce07989c8812711fc8418093231503ce4ab838d141d039e66e84e509ce336204dc18f162e002424d80ef017e06dc0068493173a201c7a084cb013628d407383f501e6058423940e78136132c07383f502c227344b140f389ca139c1fa8c53196e33a466780d508463732073d1e51c3902fe0bb80a98012245a029c24720410026029800920f6069a04cc3df017d014e00481030352039c48f8053078a0f341f881c5120624f47fb8d5f1a8237f41b880fb06960ebc85882ad01aa437c6544053801206a40738a8501de069c079808f092e127402981c5079e026c067815b1fda098c16c824d06ce1a9c7c6822d004a0482029c0e7078600240d480f3150a040c24b812b121602641fd80e707863fdc004810301c2073438c870512fa357c7228d4100a638f204cc0f301ce2a1424e80090352040c14d80b512fa063405490190132168c0708dfb1aba34fc5738dac82572a1424e808f01de240c06782d505a604ac6af83fb1a8237f438a8dae82572a140c690191e8103ce00480e7150a040c0e1890301e6026c39a8d5f1c8a32a40468ff905e503ce1e180f2823700cc77f40f3838621dc6af8ca91fee02347fc8b2c81cf00240d481030b3203cc0e0849b094e12ac251823101ce0f3408d812b053205042d38d591a72252c6fa41419c7e34f46ad814102df038c858412b8532176c2d185a51c76369c2e988f8823702d46f08f411cea169c5f140e782060024079859903824b0c24d84a70956039c1e78cb104621a9c2eb8fa30256050408d412b981a04aa0a0cd3d06a236aa095c5a702a234e410d8da8823734f45608d5a81cf069c1e7815b196208c44d181a901ce3d0405a83670d561a9c40a8f7f0bae0cdc7d1812120820a740808279055e2cc2079c1030b3200240df80f307860f1464189f50b4a31742d18d5718aa3282079c1030236132c00481a90b324a4c24c848f09260edc0df83b5074a069c1e183c50256050407940bf8e0e073438c8f310e0a02fc5968fe30016356c6aa900919f504ae05a80ef023e04aa0a0c4cb016a124c5ce8499091e16042d1856d02de01ec09f81cd20820a7438c8f310282353c7f18c928283168c96f86410d8220743ed847b08ea054c2e29019012641c45f7814105ea20d40d9c031154105be077812b825602020a0cd031aea358c5738d42825711ec0a99019012609d40f082548237002408184930b3206fc1e183c51e8203ce7fb8b9d0e0e073438c871d1e621c1405f8b2d1fc600046a691851ab502fe6348ca518be327c029c0fb201100360d885988013040c004805308b6003448f8a85017e03cc4be8e4502a2046c0c791bb067606b4753812b1951046e0d58717149611d423d811b079e077467b8e4517d637f471c82c5064213a465f8ca881e7247c22d80f3031e0cec0a083f102de0f344be8d41130a37f20b7c09b1509050619d83c3078a3fdc1fd827d051503ce54281ab016611d407983f1150a247c265809b079a3fdc0b080811d4646b4119824f147e0d241b0875d0dfa05bc2cf8cf711fa3502079ca850356247c1e283c30a1902fe05f81ab20f602fc00680530012040c07981ab150a1334265809b079a0b8407f893d246a01d409040f3817e06ac00680530206166c0a080f301fe116c74286f10b46329a08dc157160102fe00680bf07e20024081818f150a014c059891f0996026c40a81b303ba191c4be8475031a406416185a31bf633d46d68e3709d60c8411c811a83bb01d458041b387e2247c0b0814105f902fe38b80be831b168c5f340bf801a014c54284cb07860024081818f01660584040806d017e05060ba8876817f0f141d29041123e058c43b83b7053a25f496f82cf05ca02a62d18ddc80db398433a8368801b014c22d8009020616640db8171036206d40f3800d2456169c0368c490de2328a036c45b0b3202fc91581510512073438c8f31136206ac24984cd0996026c1fa82e1015201b205fcc3b0de23252054c12100f601d415682df017e2fdc13f8c7280db05441458c09188a30d41a584ff126d00362cc81b50362) (ReplayFast.packedGroup 6 0x5c86290c721a23c04007803307c2004c9af8237152a4c9c7a0848317c108de00783e126be004c862803315b23bfa035c01100d6006c75b90a70011029e008806b033a431c0cf85b3079a2ccc122935d046e2b64053423781fa08da053c013014d08de338867d009241ec7da8973092e0b3a053c00f00660cba035c011218e056c00783e10b6616d42dc85b700d6064407f91c9063241f411b8f672146063c4238aaf00563d040418bd9168a2a7c5d28b5b08be029a11bc011032601ae008800f07c2185430282c5090e01ac8518f0103520cd475b8ad91e82003c5ec8b29153e117c859406b858a0044863800f0b6601ac877819f21a60aa44ca823680d7004486382c5033e004c15486170cfe0e1c9b2836726ba0f340798899071201aa162d3650022431c007803307c216cc00982c51ece428c7808f4117c22d140a882410b7e225482c42c5833a004211bcb430b4e2d02008c3cd21c200441628013001e00cc11b836d26ba295c197d0a706960cba032c5b90b6e15fc0328a62865f2da41978efe858b0b141e481a6858b004487083c903460f3423c80ef0c2e0d9c84a836b26ba0db400780330c0a0a8c7338fed083a431486880131dfd004600783e126ca00447b390a3058a0dc41b088f1143a13942758ae086e3003c2d98847155e4c8407a8f4106fa2f82162c0111e02003c1f08f671e820b12008c37100222f747b78197028d00461b3800f07c218542d986050332065c243801116a2211c55980f286e30f349b290e1001e00cc30b867f0b66004c1b3935d07920f0c84a8b49070e0ddc8698bb521862df477f8cdb06e222dc434437791320dda128c00f07c218142dc82511f750ebe1b391c8865f0cbc00741d7838201b2035c00f0066075c82c871b00d63ca45458b6d10962c521c4c151174100469b2800f17422e6c548801115ad0df62a18ae286ef4384007803320b10d461a89359047a2cd21b4c045007e2af21b0c00f17c22f645718011153d0d7e79182311e750d469ac8b608697010c0208aee846f4d745a4406b847a08dc597406580d6019426743498286053c57a433b8d1a19d481e43378a4241ea197c41f08522f3218fccbb1d9e083a14dc2f921bd0616593818500550a5614d829485ff33146d983231ad10bf66cc83491a390bce0a78fcc85370abc14d42ef9b3636ec1588c8e85173f9c2cf828a85c3125c0e441cb83962c9c1c2841323050b560158a1325fd0b4e332866b0a510b464cd8ee90d2648ca167c6770a490b160078ae3165242fc5f042c38a8e1514040429f9ae232d418f8ccc85370acc63b4299885a150214acd8f18fd0a360f7862b050d0a2e2d38e128513397c781427f8d163dfa13ecb670c9a2ec213dc4d70ab109e634e838084eb191483842319e4a2572116c643082241c20abc1572079088e35a83090d123a0a10dc81b10323ee445e4187830e072c54e42078616414c42e41ff8d3e1a2c35741e78382126c0e241e1876e48d20eec3b50731074634e830b100506fe5788e57096d06de3e78a6e831b088c16b409f813e36ea0a3c00f07c239ba081c4891475039e6ca8e5d054102fe1288206815333bc6fa83211c21027e6ff8d7904f630da036c06d11c5026e137809e813322142bc887a8043392414980212329024e59190631fc501be595902680db23341c688f48017004c7b4889b15863d3c54f40098016002400783e1135a01b40378035034e06a404c80931ece4c9c5b48955152a047400980f317422e5c57d835f1635026600780330b6a16e454980ab17c22a5400984291612445c119822d099101be007890d0b322fa45f284e5146901b6004800b00da00d40d381a900de024c00783e11ece19a433883f50d5d024e7a08fed17c22ca4561801302a23152037ca9301562f844aa8a950026428c0a881cd01ea2c245b487191a622f3a036c90d0b322fa42d18be480172abc004c06d0016002403781a720f6242c48b406f80da0024942406d80da0024005806f24223cf2048ca89067d01be036800b0012069c0d4806f0122386470b815101260c6408f891703a21c743af80991e8202cc1b38de706c608cc121907b0102370496289708133002c908409380de0024081409180de002c00480f306320d9c0488e451bfa05440e8871d0ebe4e22048c00b00da06a4037800901e6484478581a7023a3d048208a0f015a096c5228a6f14aa29b434a863901220dc42a786c3103a49343478a6480df024c004800b00da48440d480b51e8201bc48b409380da002c00481a7122e48440d480b51d6e07141d281b680db00240b1809100da024c05a81ab023e18c405a901309961334180808103fe4b3a049c06d015202fc00580091e823cf4037c3191c8a05440e8871d06ce1d7c11a8dfd06c608e411f8daf201e362a036c0a9017e058c004806f254e264a030c0e70bed003638589a8801701b4004809b0b32002c04981a720f64b1400680c3037e051c4b186b9238a0e640c186750d020772006c093034e41ec005809b0b3201b400481c1076a0034030836701e5018670a815100c1003604d85990126069c83d81c1078a0032030cc9501aa0632006c06d0126069c83d8ff7013616640e083b50016002404c8c83031a03cc18c800d08b6074438c8f3103c22a9403082430e46375a0f0cd4d1fc63232006d2c50019))) (q (q (ReplayFast.packedGroup 6 0x9dc8668aaf03523d047b48b871586002c5f9814f048e3a5a009c09d0c0a005c008801d02ba006c00783e10c2e19fc86b8aaf002610f40788763180a063c1c393270ff62a541e289cd03ce033c0eb893d1749004e00d8017003a2abc86b80a7001e0f847b390cd00663adc7a080131612349c88b4017802200740ae80a700360274007803307c219fc0c9819d006a0cf43bd824f12e6241477280e9219a0b0c556907b002e004c1a48eff00cb091c11d8b4a806b00740088eb70036029c9ba834b21ae43441a491cf003e02740ce8b510c2e19fc0c9838702ba00d421e80f10ec6116c03283c5139a079c06781d680cb003c5488b1b0856052a01ac01b014e4dd41a590d721a20d24009811a803b029c00d93850cfe0d0404e801d00ca069c30b80110ec61fec4d6845b001e0f847b284b300260d249ba90d10696019c01a806c80cf003c56b8b3907de2e92032c0a700364e14008809d003a1d8c23c80f1087a2dec33f8341001e26b40d18035078a01942a38ea3139a3df44688a57218a10ac57e4065813a006c0538011003a1d8c23c93850cfe0d045bd81a3006a15f407885b50b6e4bec5ff89b90b32005c5a3824101550076053801b270a02745bd800f07c2185c30285b50b72433400e8f67155e2a34549827706fe2d141798b5b002622a200ec00f07c218543028065090e029c00d9385013a004430686170afa1fec00e846116a618545ff8bd515950196008801b013a19c433e867f0b7216dc334857f03a6298c90a849f0b2a0a6c7f6401d815a065c087401b813a19fc00d8065014e007419f833d001e0f842d985b911b24c9c08e820900d2255200ec0a7003a019400d800f07c23d9c9938a950cd233f42158146803b019400d85b30b72007446c820c803b027400d8065014e003c1f08669002233f49a883cf074a2dec00e8f671eca03bc22d80330b6a16e42db801303364c9c0d384b300ce0844025802b104203d447c8ee90d2618f440e842b0fc2214c2ea88e907d22b4a033c013001e0f843348cfd04aa0d2c033859b10b602ae009800f0066208401a82c30b322e2c42a88e880cb006c04e800f07c2183430b867f0c0a16e40328479054e029c055833f067a064c7dd838700d204744b98955092e0f3c24d932901960eea055c0a700ca003c1f0866919fa02ac75b8855028f01ac020803f098642aa055c01b00ca11e404e8013014e004400783e10cd233f42dc86170c0a0a9c2d9820d16f6068c2be819b097215c429883cf074a4d4442c8067015627bc4ea40aba6a219c433e858113721614998803511c1019e00780330b6626d41f289c480cb006c04e800f07c219fc03280671ed60cfa033c0650036051c03380b504a1019e04e800f07c219fc7b5834280cb006c0a385b30b72019405a820c80cb029c04e801b00ce2dec0324067801e0f847b54065801e0f84053866919fa21644ea800f07c24334009803311d208da00ec6170c0a0a8c00783e10b662e945b88b45267e3aea00dc09d00ca0044356867f003a019c00d833d087a185c2d986050b72440c4de80772681006e007803307c219a467e8eb70036004c5578f41161210ac88b4067813a0044356867f067e10f42d99103137a01dc1528e7f1cb6083c7a082a91749007604e860500ca0044356800f00660f8433f85b90026433400e806706320cf405591f11f762d240348195155e06a47a08f69170e43144744195801e00cc7f68aaf218a3d044748b868157004c13b8d95031e3c047a08b71170e42ec12282f7029e3f02033c01d0022003c1f090cd0026019435680330cd233f475b801b155e3d0488b8b08803b004404e80650d5a19fc2d985b9067e019c106820b003a092413b8d95001e0f84334867f067e33f486680130066069c55784b31e820d241a58b7121763af2033c09d002218140cf806580ce00442bf910300ca396473f40678022003c1f0809d0d5a185c30285b900ce064c0ce857f054e02ac7dd8e5917fd02ae33f86690cfa19c490a9099001e0f84866801300660cf41a88eb7069242ac77f4067813a19fc00886ad067e19c433e85b30b7216dc334857f00ce0834105801d1b2a02ac5ff8a63021e145490a4067802202742bf86050c2e0a8c033862f0afe02740e9883d0345019e033819503a50aa600785b3168a265454f41d38b7216dc2bf8a630345067e0d58617054606567f6849e813b0f2c00886f503a610f4162809c80d7004c1a4806a813b0aa400881d3087a067c37a80670a9205640ca809c858b05742a44195801e0f847b28195264e043a154c19f0b6a16dc00886f525f6003c0198bcf0026011420f86ad25de2e1a0e9c1d3033e004400783e11ece1bd4033809c83a7003c1f090cd0026067c2da85b700221bd497d80330b6616e45e78b712176011412286ad170e053c7578aa121521d845a28277077e0d8a0cfc19f0796004c2da85b700220aa437a92fb10aa10f4053800f07c219a40e98cfd033615240ac90ab00d50aa61e5800f07c21854302931b0342004c2da85b7002219a405386f525f616cc2dc81d3074233f410682a9008a4d2499d88748553066c08dc00f07c2433408d4237970619345b0419b8292053c56940a78d5a00460088b9280d7046c007401786d23b945bf40118022056c1d780a7177a16d42dc80a70022066c035907d023a) (ReplayFast.packedGroup 6 0x1b6479490d9014602243e24061947a275c194801d145a110477885bf03d616f4018830904ee1a1c2d586b309aa15dc3f58cd30dc605940b380610a0213ec370836309da1e9c3cb846901be4364461920e80c3275c194801d145a3bc4669816702ca0c2434385ab0d6613543718577088216fc0f585bd006209dc030836309da10bc3d3879708d2037c86c88c30dd21e2c36486e10ba2102a030c9d7061200742de85bf065228b477887eb0d0e16ac35984d50dc61a442c08577088216ec2a58531019611943ca8785113e04441938a51094215fc1d0806081971674537401d945a12bc06585ff0be2275c184832904ee1a1c51e85ab0d6613541f38577003a11544e3888b20a21b8c24f87dd09f61e643d48465029a037c24882988197032c26a8a3c8197275c18486870b561acc25780cb0dc512be3ec8a2d138e28f2065ca2d0b561acc22086290fda28f41f38577003a271c445905100261f7421884fb0f32119406f864901950ca62578a2c850f096c1c6830903de18ac26a86870dba1ba42588379050e1cec39c8751157639e4194904d069a1d921bcc379014912c612d838d061207bc315868710be1d4c0b380a486f30e34043844706f112be51e89d712c207bc314801d14dd053626a857707ce227c0a684ec86f3135412d830910be0de43b5876d0fb61f0c72984eb0aad09ce2c284bb008d05f6139817d070900f626c92590079128e32192d8893f1a1476584ec8203040408581a2892b391c31a4491a02a1eca247c97b1c510b4e16984930a5512260808120890705dc17b44818eae2172101c203231511ee0ac844e88e70c2c1ba437f8202487201ec03d06fd013e01e804e85ef00f417b4269807a09a2154c03d05510a3e01e828e815700f40554091807a0242007c03d001d0b0e01e82c285ab00f416a446f807a4a1a1fac03d07e9002601e800880cf00f4033446d807a2c9a235c03d1e69118601e8bc088af00f46804035807a00d2228c03d1551082601e8208889f00f4482444d807a177a21fc03d155510ce01e886e883300f45514411807a2a5a1fdc03d0d1d08ae01e822a87f300f453f43ef807a298a1f4c03d148d0f9601e8a3087bf00f450943d7807a2732180c03d06010f4601e8450877f00f44b343b3807a20321cec03d1d3d00ae01e802a810300f40404289807a2052106ce931ba905e67498dd8813305e41068df6809b013471685a71c5101362cf8e06809725ec71340499e1212ec3dd40478c723b5a01ec0491146011c01e88c509722ae44428c6111750126026888e808f012c48b8047009205dc2ca81c28097231414485870d2a00f402584b9116618f44428533075e0264735883285130134144839d104d0a260268595104d025e2c2876f0b51013604b882f1146013402480970a4e14c4462803d0972224c2c2804b11662ae414443af9cbe1aea025c643009a012c2ed43638c520d8a01ec8a3117612bc4628639110a00f404c887b0c4a12ec630888f075e164c41943af90f6228c04c8885118a12bc2c08047009215fc4498ca31a724ba426a880f0d2e034c771403d895e01340238c11116600f42ca8832807b22144518839007a025e2cb8832807b224c46285811e06207c40d87ad0d26228c412803d111e3bac73e8c6105e6100c2608125012d0e76023804925950e2634d863e870f06a494d81aa86ff1a34541811c86fb37042cf8dbc86ef10647cc437184321bbc6d243698d121a621b1c4d508823e0a1b0c30b0d2e06fa0f8c5850f8220740f88550813702b404d406b888201aa1a0c0fd068204e208cc6a302310d4637c8fe2869712d4094406589f201921a4c71322450cc6198811c86870d3c0a18fe4868314642878184867b0524227420d8b4e37ea0bcc5a10b3e37ca027c39b009e3bd41e29074809f0e6c05a863102f2099c7f9804f041a0cf40be802b07e6121c1a1866b06810d0e1f986311cd10d0624a84ee867b3bd41e28e7282f30c540bc8f7883b73a2c0ed8eb920e10cee159936e86731b54331433584960b3a197ca0d12a20e344e0431f81ee13ac08c41d78d42075a17bc4d908ae3b62179c5330ae605ba16fc2df20f2093c920416f8f861b4c3d7909f0b5205bc77d41f9861e07e2167d00f16790b1634a8f5d0b12135c282426984d22a62140c73d05024752155cf9716410aa6228931500550a9e92781c483f307e419e42a58c8611b2151d07b067d0a6e1d08d16851f0e541d98f051f2a41d40bc817d0c1e22aa13dc7eb0f86207c984400b80160c7a12ac00b0675055e005815684a3002c72e4237801641ba118c00b051d083e005903c841b002c692420b80162b72104c00b0739075e00591f283a7002c365419f801611aa085c00b0215066e0059104832b002c155418580160ce20a5c00b20fd04260058108828f002c23741018016040208ec00b0d05046e10c8da0821f0f4420440cb8b1e131a057c7e70f6d02ae83a8184814f316c576864111ad02765268ed080d7162413d406986de08c200ec5730039019e057833e80cb0544411403588fa2baa00ec68516e9006e5438916802f108c69b40138d0a2dba008c3f90d9d003e078843d1501002e053800b0096019442a803d009201aa005c011014e006c04e800f00660f8430a867f0b6618142dc801d02ba005c009833d1486093c9a1848b120a)) (q (ReplayFast.packedGroup 6 0x29f40ac80431632001456a80fd20f63adc84291930a2a143c1a08251172a2e9c5bc8b37008a10842d08dcc808702ac5cc805d16c616bc0828e091ea206b48428b8f09ee2adc5ca82b3226612340394005805e10ec0ac805d16c602ac5cc80e5009e010c002808d010e2adc5478cf104663bfc21087f11729010e07c802f087605640558b99009e16c42d780bd156e06ec5d381130e321b140228043172a2d343f880c31b9d02f60558b9900ba2d8c027833d06762e9c0de8b8e815702ac5cf815914fa041c05e80cb832a04e205ec0bd00ba2d8c07080ab173e16b428a8519174e166c5d18471244e1aa412285dd115a032a083c05d16c603840558b9f02b2013c53e85b10b56041c56a80fd20f6464c28783411d6e2de418c82510486073c8bb8b36820f02f45ca804500ba2d8c07080ab173e0564027802f039e1c643c3810702722c040f58027163214bc0438a8e820f16bc2d684f7081902f60558b9f02b2145c8d5401184860384022842300223abc5e184f70dfe14cc09e80f5234102ae21c80ab020e02f2008c5af0b5a108c0084107805e00b456a8a8f02aa03bc04040bd886201745b1824501c202f45ca8493174e167c0278497156e00fc82c40bd808a038402785af0b5a3abc367871f0f0e102427b907b24aa2b52055c05d16c602ac11980e1009e10c405e8b4d049a2de409f87d7221902f6070804f0b6216b405e8ab7037606e45d38b8f0b3e0abc10e873303a902f602185b10b5a0ac410e872f0e621b3c3798001017902ae119807b00ee10e402e8b630b6216bc75f813502763ed458c801f01ea041c27b8ad5015600bc5bc8923169a10c40218151161a2adc04686c482a316c424b86cd172902ae1198ad5003e13dc58c843914fa16bc2d68431027e1f8c3f287870dfa1c9c2048fdd02922e545d18b37033e11c42e14089827e2de202ec05d02a22de4044907b15aa02ac5cf847b1ea208cc1278b1902ce2cda055c05d02a22de4044822103ea2e8c055907b15aa013c39087010e523f7455b8b19035a3bba0f6c497156d022602e815116f202245cf81ed0443168c5d181f588e2332a044c47b0466093c0448b3682a3094c0a841ed89ee02bc2188169809e1502057c7b901571f3409f408f89ee03c4027815508de02045bc8233049e2cdc0448b9f00cb10c4057813e80bb05a402e84f717322e7c2d3842d01c62e7c027882280bb017455b803f20f62b540178b9902d22e7c2d380e3079a2de402791851e89017602e8a8f20f62b545cc8169173e169c21680e3079a2de40478887171e07b409e8065172a0f5405580cd12c507b6017802505922d3402182391c61017683d8b9902d2028402e8ab703da3bbc0d141eda0f6237a02ed07b15aa2e7c2d3805c83d716c42d7813901ea498a0b4c3cd16f22e6421d815901c6013c2d885af048e10bc0b48b37049e020448c80ed156e2a3c01f802d205a021406586c501ea04e20b4c2470062032c7a8907b16322b540b3c2970291022601885ad0b56022406582210f1d01965cf8b990b4e038c0dd8065174d054621c80f1058d05362148114829316c42d5832303e904fe2d685ab048e10c42f541158b5e16ac27483ec8227038c20240df887a1522065c517172a01140278089084a4512051c0e301c22e645b1824b089d02262d785ad09ee145c2068b9480d310ac1f6404f82862be40a48ad5029e2de40a88b9f027e29f41a0403b8dce35da01bc1830155007601d8037003a013c50d403b92c201a401d934d14f500ee4eb896100d216ec51e801d08b629ec4d0934f0c5629ec31d825903de00ec39d8741050604ac10882ba80771354359803b13fd01a64eb8a3d14f627fc8e6864709aa16ac3598d6f20e22944200869d10021eac53785831cf900ee13c8d6f14a100de4eb8a7b00d20dbc51e85bb13a2007422d92df12c20c2426a85ab0d66022473c86e3209a00ec39d8751006e0d344ff403b811239e482684d50b560c2435986e304b607bc311828d007643fc1bc86eb0ee60ec4830869b259a2942044c25b03de188c18487d90e721d3c1c990ff0656230c2f385e9022a0a1a034c01d147a13542d586b31252275c1848fad1342097c537857300d21d0c044816301461da43b688bd0f86427c5288f392599028e7d689a10fe627fa044ca6f14f60e844eb80b50b7627442d581a3022202242cb8a511fa61e8c83089fe811302d41d081a31d6e3eb44d0863b0b760a9c0e183a501720af42f082e314f20a8414d869f20ed01a651e8a6f0ae60e8400e8fad13ae0c2405a863109aa16ec4e8876b0f4e1f0403481a302223adc7e984f309e229441f085310b2e48c48bd918880d3058c03490a0803b0224194801d140e39c448040898196275c26a8a2d0aee1a1c1f383290112028c27981130f3618a4220801d0b561acc53c88c313fe190c6b783070d3e175c528840120c209e434e87d90f261efc3bc89c708d2334c1e981eb010e05a2065c5e114f5028e1cd82670aee0f9c314844109aa1a1c2d586b30f4e1e8c3ed87971eda3bc44e384690c06334c0f480a102c60a847bc8e7320760c1433a86e31d5a176453c85e10d3627f2044c01d1435018622284470d89007651680610f461e4c00e85bf13ae07b42de803106120ca413b8687088228f426a857708d2227c0a684ed08ca037c19384311186) (ReplayFast.packedGroup 6 0x2b5407b805b010a2a3c0cb8ba3000a2be407b8b99002e2e440278a7d1aee1c6438d87870e0a1bf4856811709ee0c6404a8b951caa44ec8418e4f22ca1294095847f1dce08c201dcb99009e063c0c98a8f174600ec8ab40599732001457c8b1901f6016455b808d00b501660028af916322e64071804f0be617ec0478087151e022437e871300b216946bb8f490e321f240518b95094e2e9c2a6858d20ae05b2051cb99009e35dc38c8787012b16bc2d68421080d01660028af91732038c00b8b9100662e7c21d85f90ca619745d1847d033a44ec56a8b95012a108403484ed00b2140c3d18ef11cf215446b2816d16f2325c32f408f800a2be407d80410b6216bc36380898e36001457c8b9901c60f72034c5af0b5a121202dc0d9000a2be402080438b6216bc7a140339732169c071842d002e2e440028af9009e073c38c878700422e5489d845b0e4500862d785ad09fe102200bc5af0b5600840198b9f085205341f58ad500b600840198b9f029a2b542d785ab08520fb42728ba3000a2be40c98b1901f616b400b8b95092e124c55b8ba709fa3c9a019c0330d5a2de2019c04315aa00842d785ab00662e8c2758068806716bc2d5802101462a3c019845b07d6107c5ca80891732010c56a800515f203dc055403381b602245cc800515f2010c56a80f70066023c20f8b950157125c55b83e3078d028e0448b99087a409a047c00515f201040278f610ec62d8a044c033000a2be4020804f0b5a16ac0448b7901c6091c8e84059800a2be407185af0b5a13dc02c8f4b172a16842888ba68113038c0af85af0b56008421383eb08be2a3c019800515f2010402785ad23a208cc11d824504822d345b18b3701da2ab40ed4043804200cc2d785ab08560fac0218b7900b6001457c8041009e16b42d5800f16c60914070909a808716bc2d5802108560fac22d803301122d8c021876317310226121800515f2038488b405d83262c6202dcb990087117c22e8a8f033a2e8a010c77d0e0a001457c8043173e008456a815d00b6038407180a300ba2d8c5cc8b4d1632003c1a18b7880b71dfc38d800507ba2be2010c043173e1dfc38d92550eea1c0c3c1872d000a2be4027805b01c2036c0718b63151e2e640078117063e2de418c8ba3029211e40108b3680871dd4381800515f2010c56a80f709d2468202ec0db031e2a3a021c0330efa017458c87810f8e010c0c9818f17462a3c2d184630af50176382800515f201042d885af025203ec30e84ff0d8a2e9c5ca808d094e2ada021c77d0066001457c80410b6216bc2728ba303262c6407d86c5010e0674547403f969a2de410f8b36800b00145c880330b6216bc02e808915aa010c5d381bb03622adc58c803f01aa023407c86c518d5010e047804314fa167c5cf81590195023e0448ad5008601740028b910b5e16b42d584f70266023c5d385a10b3e2e645cf9085172a011420f810f0f121e1c3bf83eb08b61d8c5b182451619023e0448ad500ba00145c8804f0b5614540d8851f173e2c645ca84e901f20462044c05d000a2e4453e85ad01fa41ec27b8089174e14540dd81bd03620cdc28d851f173e2adc5c78b19172a10a406a808d021e1e2c37990f310f2443c1568b63169a3adc0c28334811341ec27b80fd008600145c88033009e29f42d6859f0b362e7c5d190852326143c5ca8185033a011420f810f16f22a3c3c3824700e7036c367404380862c640398ad520f6023c27b8089172901ce02e8043163206b455b8005172201cc5cf8429009e04543bf871b0e51010e0028b9100e62e7c214804315aa13a408a90230129010e0028b9100e62e7c214804f0b5a41ec27b808f172a010c087408fa0f602ac07080e316c62e6421a808e815741ec28e8523009e29f42d885ab1d6e0c64346825102962cdc1968b79047e45dc0ea407380ba00145c88033009e05640398b01163202ac5d381bb156e00fc06a808d03d502ae0ac8073000a2e440558b95086e1522055c04f0b5e16b420f80df173243b40894073800a2e442d785ad0b5613dc28a8517174e2e5420f810f0f121e2c3bf87cb07d6022458c858b0a9a01cc5d14089800a2e4420f85ad021e1e2c02e804f035a45ac55b407388b6058c1fe405d922e3ed456a8005172216b402e8b9f0852167c2748115174e1df43ba87870e0602548d08b1901ea3bbc38484f7021e2e5202eca7d0023065479f400581562e6400280110b4e16845cf882b174d004602e8b63009e004438f86e4802300140558b990b5e1e340088fa509ee145c8998b9480231e340028fb515aa00bc0558b9900ba2d8c02785af0b5a2e7c2168073172a00442048b7909ee4172039c0ab17322e7c21687e700e600147da80af09ee417404440af973e2b5458c853d174644ec23e81a280e700140558b991ef643f47778b79173e13dc2d3842d015e05a2002c05d16c602ac5cc80e5009e001405d81ad035e06c455b8b8f05160acc7998072817700145cf805d16c602ac5cc80e5009e2c6405d8ba7037606f455b8b8f0b4e3ccc43c40bb963202f45ca80ab173200145cf859d0b0210b402e8b6301ca013c08281b9156e0cf40468ad5017641ec37984f70f6a1502082c3d5171e11b49368962817b02ac5cc8005173e1674216804f0b5e463c27c80438f0e1ec42a0400580ba2d8c0558b9901ca)))) (q (q (ReplayFast.packedGroup 6 0x190c99740b18cba196472840af823a421c7c585ca814f2d3c153407989a6287a037c3b7142101b600c86ae80d30f5c0c680f480cb41ec19f806902b247fa02bcbfd14dd01067138e1f1a56371c6f58d8101ca01040a2864d036500b658380ae803f286418589fa80330d9c1e486b70a961a9c35586ad07860f341b6836b0032007c0e98453022e00242ae855b046e0194308802d06de41d40c4818b1df208a401581a300de437c64188db01960d240b6402d86da019435b836d03a6045c004855d0b020d642be81a300f20094182858106d60d6401682111816417c13a84a703e601b4476892900ae23d2016c12b005a437c7f68263017900b616b802c80f30c1418b908b03ca04ac05e90df005b236c07f802d11da24a4053881b0eae478c42e40658d6e1222016c06d0b9a0d1200fc59500330f341e186a70d56007c0bb81870d6e07140e3810902ae075c76c9055003240747f682a6803f0db41e186b70d4e1aac35681d31fd6002400f86810ac20e0c01688ed12520ea447a402d8d6e0db435581d30d5a1a9c7f5801f001215841e1868107060dfc01682ad122e18440d1855f009a01e48138479086a39ec7f6827704b900b61e189170d5a18440d1800921be02ec8138435083a2e741a2802d00ca01e61e683c31b8a167c6e44065848a20a2016cce30b3e339a00fc6ad0d4e1adc1b686ab03a60dac1e683c3046e019405880791fd60024228857d24b2033c016801f122e02ee1a2804c803f1adc2298435003e44b47ef402d9f1602dc48b80bb1a5a172c036802c818b02dc08040b188a2052c11692b71e3a0fbc0f291ca80cb1adc11b86a70d560dac1e683c30512019406280b0817701b414540b18d6e0b5c0f180bb08a6007c18b406585121adc11b86ad0d4e0db435581d31fd600241b583cd00ca077c7c5900f227a444c0588b0308a6409c2388d17207d02c686f80eb1a2e359c256406585121adc35686a706da1aac0e983cd07863fac00484510afa052c8c885cb00ca02c4150806c816302c40364065805a26f41458916805b0a84032831b12c600b4463837c82971adc26f8f148293268c2ae828a827f06d49b0413d882a00aa09dc1790b3e0832024c5730a66160c02441358f561eb43de881b0ffe17d41de41338c8641c2094c0450082142208cc5970551045e2c8920c81ef0564107408789a61a1404340cb81ee032a08ac69f0945042e978881f09ae1a5431c85850d1215cc53582f281b30ea48b78e570fa9031e31280d8813705cc063809a803f009400f810b076501ce2c0807282270a4c565410f816a0e840d441078d420bda082c63b097903fe14a82ee81fb1dec1fd40fb8d1a0cc207cc227005502be0c880ae81ef246c6a282b518c903d6099864708ae0b7428b852304de0f92034c069054503be25c85a1059903b608f8080813f027c2c3898681bf094c4f340d9888215d425d921b03e1034e15583fe8197246c6a440bd85ae12a416c40bb84523ae413640af83260022055c15b2391012e025859b091d003e68485a5001d028e1eb83ce813f26442c1898c812b14cc34a85851cfa0b143d585f525ad023e2ad83b281130d7c4ae402f816a00ba043c6b503a100f635b803c810b1ad45c04073a54a0a3a02bc69700ad01a633d825480cb0a8404f405d8b2e072a02dc5cf05a1016626a821a80af0ea4103404f8d66232a021c3bf041100fe1e884f480671aa4105403194ea0074530402f8c620efc1b28f92805b0e9c310400f85fa003a013c29f1795008631d86371339005e05a82a110a248a421c8300801f368c17e8d2b069e37aa002c033002e2adc0138b95000a2be40078ad50b5e16b424d8ba70a0610343c8870f1009005e00b8a8f000a2be40078ad501ee00b40208020804f005c547800515f2003c56a80f7005a00cc0208497156e008606980850085005e0198017100e2e42007c017172200cc21c802102ba003c547847501de14bc1ff8081004e442c7d991ce801f003c00b8b910066001457c8425172a401489d8ba30926116c5d3802f1e521c6c178402f806645540f6400f805e00b40028af90082013c018872f001e2d8c06e86db0f9a00bc2d685ab0bd5003e010815d002e2e440198439000a2be42d6800f01e2113c751824f007d00c6017802d000a2be4020804f00e500be010815d006608cc227824516c5008601980171722001457c8b9f005e015c5478031174640145ca842300421e44387812900b9015e0178033002e2e440028af922e2063c5ca8b1908460d2c01040318ae202840188b3700ae2de4017804f0b46019202bc845007703fc0d44031802e2e440198439006208f411f8b6316f203c423740318b4600bc027843100ca2de43db802d002e2e440198439000a2be4020804f1d5e204c068846f16c500be019800515f213f427f8ba709262e52016c017172200cc0178ad500622cdc0168a8f007603bc23a85ad115a10e446083ff073a07fa01dc0ef0872057446080808067013c2d685ab173200cc017802d00ae2b54547819d174635dc38e87d70f4100ce5cc80e3002e2e440028af9009e16bc0198ba70b42073c38c871f0f0e1e7c65e805a806700ec02c81b51732245c2d28ba30326157456a859900662e7c5cc800515f213dc28880691729016e5ca913b08b6480a01dc0591732001457c8ab70076) (q (ReplayFast.packedGroup 6 0x18410b880a810700441db89a100d629bc1d28011076a286c35a83b7078a25844ff8a3d06160324041806314c213546b78a790b5a1a6c19c91f8810703244ff830b147a097c35a8a510d3a134c0418a750b5617843bc8a790d3e0a92041ca3d14a20324008839f06ce031c041839f06ce49740678a60810728f426989ff0d3a18ec0088083147a14cc26981770afa165451680912582044492f87f8819327fc1858627147a097c35a863b06ce00441cf86550ca2194c3428a7501ba020c2a5857d145a4b043fc87f70fea1d5c3b387ef0e7e1fcc221930701aa159c049814f06a9020e4ff830b04be29842bf862d0406034452885830106084410c812b14f1020e31d80110eb21ff43a080fd23fa1eb404180c9201e3c642b38c7481a322fc461868d063235bc07f8a790bca178c47492f901a20b0a06eca3d0d0a29d406389ff073e0d9c92e8a61019e35bc53c86ef0432364a067ca3d14a20124516929301f9031e1cf85710ae62ff453092ed04fe4abc80f8008813f49f44f840738b0e41a440d8757103a1f8434b8219071219341ab84ff13dd01ae9a68960806b05cc992401b8d2a14cc09a8efa802324a435888ed00d623d41d4801f0c72245c01a88fb0c4a006c12f801112223d5c22080b117a500460358035125223b434b801f11ea0ea4769881d0f4a245c47d801b055a0eec40c87670022238c82688cd074218e496082e302f1006e49488ed0d2e01ac00f88f507523b4c40e87a5122e00d447d86392582091425d862510321d9c00888e3209a1e5c185807306f617fc13087470036119a039c92911da1a5c035801f11ea0ea4769881d0f4a245c01a88fb0c724b0412284bb0c4a20643b3801111c641343cb816326e24b8448888ff15623964484403591da24a403588f507520044471891711fe25d44888697003e3b4c40c8767209a23347d6857d021e4a6446d401191fe0d9c346892911da1a5c00f89170c7200d447d92e91562244448486b70d42075c97c830f0622004472c859102fe0b5201ac07311b601ac49488ed0d2e007c47a83a91da6206440d830b0d6200d448e85ab0d0a178404388032386248448484d1122209d48de8417044e03aa01ac07311b601ac1b3868d125223b434b801f11ea0ea476988190ece18b41028fbd0b8e23340fe916f13860e2c0b1877b01fa00d41e0407380d623d449488ed0d2e007c1d48ed3103a0ab4039881b1f6624742f08087124235bc484406b803e027c488892911da1a5c48b806b11c60c1c47f8689009d01ae49488ed013e3d5c776881d00d623ec35c839100e6099c318830d123a178474a8920813f01ac21f88fa80e724a447688db075a1d0c46680f50ff901ae00f8917097601cc0358625125218e422d88ed0d2e20c441683951e0e104446d88ff003616041d78047086214ec1748b3a80e7007c31289290c72116c4768697106220b44888441122e1cd47ab84bb03e2031c07383af0f2e10a497080dd25cd01ae49488ed0d2e058c0c0891100d6236c1d6923710321ef466988fe80d723b400f8163030224a4488806b121218e434b88ff00e63b7202ec3b5242e0e548e283050cea0c540bd801f013e0ed40ba827102fa0e1430986b900ba0f9408c80c30066033c881409f9326027c14e898f134225dc4b489830d2e016477640958ae6025200bc3a1002d039e312827281b31894082408f8ac2023a02dc6391dd220743d28743057217c415b80b9055a489402d40a781f6039a031c177020d007e49280a714f627ec0b683a5076e267c320930f10361d5c40e87e11032061450c814514be0d840b28a6d0c6a1f0c34b801f00c613dc51d810309aa15442fc844523861a14539837714ee08641c4880b06ae109437d8350814f29ec0c286f700c629ec4928185143229b40b6814514be18d43e180a70dea151c2a286ad1476040c1e784d51f862c4c17183d70aa2058c40e899f0bea1bb43a180b91fad029e53d816d01b224940318a7b14da051452f86350f8606140b68a3b02063f0c58e81631456165c7318bbb07e2013408081c709960fd423b84790192066c23580a6830b2494536814514be05d44fd8f05175e267c4ea8a7b075a25d451d416d828a4b2453d4145924a49dc031c9fb14f605b449292a502da24940ba8a4f030a297c2c484d70d621a744cf8641075a1b0c40d83b503ba0e548e289d5060a018c5398313028a29da0c2c16d124a05ee1da846082f300641e7416d949e29ec50c83a902da28ac53689f314be24940bc881b0f5a161c34e88b5117228ec7758e7d010e04942008a7311023e644cf8a7704324c4c201880b01ae2ad20bcca7b14da161c7888a1882e7021c40d416d94da29ec527845b1432007c0b68a3b0d3a161c1d486bf103e1b4c40d87ad0eae22d445c8533010e3bac73e85a914e6049420080e308423e6453b84c5048e08541a9416d924a39ac08140ef859a03bc2cf8cec82d303f45e34167832605ea0afca0d131e0cbc39289c082b705745564113849e044a0aac56b1e8105461348fae829b1a5c34a89e8828b0da451d40d993f60e2c1d0839512be036450c41318d1600c2084d279141d040609881c481ff29e44ff89a1237e286a07ac2110256478a075c3ef0f3903962bf8386819f068c23c81a68197132c902402380463d8a05ed11706a9021e2d580868177) (ReplayFast.packedGroup 6 0x1e433584d10ce6137c2b880f707ee4b2c05c801f000e1ac431c806315621a54507899313e23b44185881d0e6e1d0c5329307064a255a031c6b113d2282c4c5906906161a5c40e87370e8629249838325129900ae1cb8291005605c40d140578b2a0042025c09f12ad012626a85850ae61252007c9c9001e269201ece6b00f1006602e897e800f012400c80070d1a04c2003c07914de001c00c80110b2e1a8453084410afe35bc50d862514f218dc01e92c105c61abc083836b142202241f8403d8c6e16b435a87f70fea1fbc04280d68033001c93b801916be396475f8116803329bc003859124ee1a8400c84d923c202642928fb501de114c2b7924302920c844eb84130079001e537804900ae15142a386a1000e01e425d86ad0d52012c4eb806301ca15fc4de8bdb091202a2031c0630b02012c35480490d4213640a583f700ee29d42f0905b14f101de92c86b7015e172c2e281f70c120fbc1d94063809629bc3548049147a015c35080070a6201e425d85a90fa2020c3de87eb14c21adc26c81d7029624c41fb8325015e172c03b80c51dc1012e5378049147a015c350853100f212ec0418fb3009616a43e887bd0fd6298424180108097012453785810d5a15142a380070022018403180a3079e15fc04487630095020e6b7934e8093023c0088a51009205dc4ff869d14360c2c53786b500f2015c51e853309a61cdc53a80831fb216544d0806b0ce6137c0758a7901fe00e41ac838b25be019403081c481d708b47cc886323a9023e537801114a201240bb89ff0d3a286c18586b500f2015c51e853309a615ac7ec8453072e1cdc335808f206629d2024c07914de012453040d784b6268495389608093012451e407980f228b201fc1750d720e5407391c51ce20ed4485903b0cda19d418a817d070a071c075803f0c262c3c15440739e22206c3ab881d0fc20ea434b821907120d5c405931306a6109409280d7048601cc2f6407980f2289205ecbaf002101e64f080fd003e01e405e8a23020a26ca083c3c30d5d04164ba8a1e81fb03441d48a0080f3007c03c92d501fa1a2c2f08a2681fb01e4350810480f302f44d98a2100f228a407e8a1e80f31a7c03c868b020b04140364079944a4bc440d80bd136627843588a2700f209e2082c531144a02f44d986b1143e041451481071442161c34a92f109a6206c3d68ec1080227847cc8279144d041e4d98a1f0d12289431c905b1e82288c26a858514d62782082c0bd1366287c3448a250d2603f451089e1060e013c511810389b23f6400840fd8d2616b451286b125e2134c40c880113c102f64f08367073e1a3407e89810d7a0eb440e874302063ecc51385e1017a28a2081c9470ffa47e4108812b145103f61b3839f0722280418583a9264a20643b380fd128e26fc0b1810300ca004403092c282070d9c1cf868d25f2151c2a283d7262223ea07ec367046a004207dd3110021037e06f901a81f328f494f8a0481eb1aec781869713f103b617c83b702f103461ca801f074a41d40688e73073203b405fc0bf232a0f3a076c3a520ea039c0688383002201741c286130c1619d433685c701ea1d6c2ec80ed269d03d61d280d1070a182c1c1866d0b8e039c1cc801100ba05ec3098675079e2bfc2ec803101db0eb409640eb841e055c03a83ce81cf4a9400840dd8d4a1aa408e40d583f61062068c1750021033e7388010819328dc5028abb136d028e1db80a2814f186c05340ad815a3a32063c0af177e44f2056c41501f102560e28010812312e44ab89490976251c8fb9205196625442cb8401012a2532041c0cd0c8e16548408fd908a63b645af84e10272070a030c011074a0f141db83b5010602441e180ad073e018449d89df04b627c43138639018e27e42f08ee913ee207439e87430f4a4c1c96089e10de249948fe40c78d1a02f634f8d6f02561abc5ff82ce80c300441d283c5076e0ed40418091078602b4834881d0e8601844a187fd23f208440958a1680c30e940419069103a1d0c00883c5076e0ed404883c3015a18e47668211043202f4030812b147102f631c9069103a1d0c0a98ecc811b08440a0406180220e941e283b7076a020c04883c3015a41a440e87430c723b3410988190ece3d647eb830b22ce480440d87ad0eae1e9439e8697063201842a58063011a0e3c4a687710b0e1c445918eea811b0c643138ac70c9e12fc26080bc80c341a440e87430c723b3410c821100c204ac52e40618c7241a440e87a52582459c3a18fd7011a3b3410c821304be480440c87bd0e7a1a5c2c2927509aa15cc0b28551012e1a1437885ef088a193c0ec85eb09820a0c03087e2815b18e41cf897f125e25dc4c1862704b641a44c98809103a058c3d292c10c9e260425c8e6b131e49d434289990c5a09fc07e8203015a068c96380ec8123020c31c8011076a0edc1d28319012225fc49789771306212442682ed05d6096c34b90690616264c404881b02c61d5c3d680c70192262c031898f017a025e26a8539097e025a05ec8e9017903262c38c611dd612fc88b40c78ae215ac14e409180220ed41728943074a020c00882e5127641a440c87670f7a206c3ab869705d20c648b3830b1eb24ad44a48957071e1dc40308063129a2ac4735894680c33cc441d895712921a5c4a890410b0a13540b285511fc6))) (q (q (ReplayFast.packedGroup 6 0x18e41c5839f0796116412b804120ae03e4505810b135501064f489e30216269201ac54b006900a6017836d00f601f4018803300261614953854b005200d63139041008100a631c8033026e207439e806f05c6293422480cd0c8e4a9c1db8047097232cc746841b1caa467401482570c16014463780a102ce00d2020c6390bde189c7c0894c806b0f2c171809b01ce011c04882851cee05a417a402f806200cc06692a7076e039c01a83cb05f60f5c116827f099600bc65984370012059c00485710026161431c813710321d9c40f8a4d1e5a330c12d803b07522024826816305b60d9c033403b93d22fec0b74035876e00d403f822d142100d60188035076e116412b9241122600cc0098585254e039c31c8081051208941249311231604dc1c5839f10321d9c7968ec519860b6c4308865057e27da01ac0b3099a47d2019c0cd0c8e0edc2cb8907039222940658069010100c631c807900621134731801302c616142aa86d101e900c603c8441254e3cbc0738639002615d47c080311416096c4a6403188821ac42c2857501623e045e989e90752282a017c4cb081e32ca016c57102aa00ae05a83a10ae200ac01d81aa805702d41d08571035206ac00b83871d6e0484055800900fa00ac16992f8805718c405a844b10a24a4406a4017805615c47a080b509c60e8c1b381f90ef600bc7d98631016a0efc245896b0d1a047c00b830106663bcc30d811d03521a84016402b88a615c41b380570455008e1c583cf02f20d9c1974013803e008c5078011076a0e540ba83850c262ebc00985bb1ce247144ed907501ce017406889c912ae07bc17285e11ad229a43ad91d88047008c52a8a3513e229bc34b80231e16135418580130d0a16ac401881b264a007a011c01f146a040c011801314de291401a89f0804b005403c4023941e05ec00840159cd60042009ca6500263ecc4ab8013073e1a3453789f10d2e02f4507810904b6007c1b386391da6202440e81630e86004403083cf002a01940e080b9260e03344c94015a5f21bb42a3854501720f5c9838992802729bc4f88697003e18e40098957002a03440738ed31326207417282590e860ae48fc808c80430e541da8175062500565378a0f01e6012a009c01100260d644e489f1060e007c5378e71254e283c084899301764c94534881b04321202009c9c913e20c1c537801f0c7222740088e71046a283c0848993036e4c9412f881d10361d0c3f08757017629a410c83891d9a217416082e906b6014c8ae400f84b6097c497400b80c61ab45ff8e7f0046004c015801101060c0c1e7839f004a04cc3568bff1cfe008c0318013005600440418303079e0e7c012808501121a943548021001610f40f3816302e206640db800f002a46b403b8030801f2d9c4b78bb880171ab45ff8025010a022473f83030d4a1aa413e80330016180c289843b001e02540b8801587b23002007c43b095607043f481711801002e13e822f1a0e3aa4224800b23fa010400791db12d63c52007c27d1a0e3f84289860b001e051c00a808e8083107421d8fe1011e0684007c00f008225bc17f408f995630ac77f4085889205642a4843b087a144c301883703764cca012ce7f17fe0c0c73f8bff1ac21a943548089010a190c8ec8229004a078c04783db04fa0372042c43712a6023c13e408388921ab45ff8e7f00461a943548647019a026c0418085258605c404c815b086e02b48be813f20060f2c30d816912a502662248bff1cfe020c2c086ad0d4a2f547c684b9087a15240ae809b019a191c7bb82e3079605a416f91fd059600c2042ce7f17fe35848888bd481074b4c6b081e0805700443568bff1cfe008c00986311f5a02d478784490d4a1aa4031802b0106121c23d81e702c6023c0428499093a0722042c5d7004202149a7408f89260b82042c5d7011201dc0db40838d5a2ffc73f802300263eb405a8063160e476c5b58163011204540db8021269e01de04e8679103629045068a59010e27b2015c0b523fa46b48198b0707e600aa011c0e7072a0f3c0088e710605004e73f910300c615fc35686a50d52004c21d8f5b244e0fdc89d8b07010a3e5c5ea80231e1e40c408984e2804719ec4cb839f1e29004e0038e7f2206018c7a0857f00f21ab435286a917fe008c0098681010601dc1ae8325015e0ccc7c8899681070f9c6f78e35048e179c0a784bb113a22848b040238c0e2f1473483e700ed004e009800700c63d042bf80790d5a1a943548e7f17fe3c2c29880dd09a2008c041808f02c6026403b835d064a031c18192fc81331cdc32586951481023e04780b707423c3c14981a71f4e00ca047c1a9034a0e7c019408389a2004c0038e7f2206018c7a080790d4a1aa4785853101062f547c68609149a39a439b8076810739fc5ff8d6107b6043404a92c30b31004e0038e7f2206018c7a0857f00f21ab435286a917fe14c43308305010607a40098077010a0c9473486070c120374063839f0ef60f3c1ed8bd5060502167a0857f08763d6c89d80d317aa02245dc4083860a020c8c5835d0c0e10ec06940838d5a349c3308e7f220601e4298922700ee0f9c0098def1c3e38d4071831d068e12ec77e40638d6e018c35486a5002216540bb80f7038901de5248ab114c9018e00883a50d6e14c41db859523363f640bb83b52422) (ReplayFast.packedGroup 6 0x34ec327400d800229d405e839501a2039c00089d7001a0f1483a80111ce2060c03a80bf079a0484013400d8002039c00680cf00d50036008800101ce26844ff80d1076a471401087451b2229e2001c367073e03ea000c011001a05dc0008e59002d0006008800d0002000c73580790c4a05dc00d80130c721a542c38ab1008e220c43f898305ce00b429a83ae802f00440068001000639ac03c86251ce205dc00d8013141628bc4c5857907560534928881f0da601942c08017256d000e1d080ec80030004008800d00063f6451780178cd619cc031806c8007004493b800c8003004400680230c72005c009801b001a00440bd92f110361eb42c38695008e091401482ed000200640bb9269130500062c3869509a63bac094814307ba009438c8001000621b4382871102d6096c40481268053004400c892f257e003200cc01325e2206c3d685870d2a006417282e905ce20fc41d8949004b3bac73e84252655008e7358f2e8033004c978881d0f4a00340088639258200f2006c01b0026005c0068b5514821a54011898f0032254431382e5008d0066011804b002e263c4f68013001a2904978881b0eae20743d2869516aa006c0088e71141a0c2c1b0801900f203640148a5d02560844012880a8033004c00b802b0031008e00892a7002e039c5068011076e27b40068a410d2a004c5aa801b0c722544313927d008e0b8c011400d802e27b43508011002618e42cb800d00f200fc5069325103a1e9496082e31ade2974014898f076e0334323929724da09ac060910307c900a699288190ece206c3ab881d0f4a1d0c18583a90d2e005c31c80d90fe6097c10c82c1004b024c1ab400d8022165c00b89ed0d4200cc6b7898f0096297410c85e100b6296417291fd12a207ec73883971f660f7c00691de803700440098017097601e4012801b0b2e00cc6b7898f14ba27b402582190c9a016a00dc017004a27b40128017003603441d48a0c8037004c012801714824bc440d87ad103a1d0c34a8b55112200a4008863914663fa400583b7076a263c506825f00362022012c01309760092014c013097601e40088e6b002612ec03c84b9002200a42cb8033005e193409d402f878a012c02640298026005c52092f110361eb43c2881d0e861a545aa84bb00f2112444884b9002228cc7f48e7d08022f544c7802912a239c405a863100562834918825f07560f8400d930b0cae06fa014c0170026290429992f110321a5400886b104ee00a44e0815f01a20ed44f68bb3100100a60088367073e01848ff8009079e037c5ac816700ea25c448c401998c228ca00bc0110c7200a40258017175e39c41da8175238a0e5402e9075006e0e140be81830cda0c1408a861300261614984881d0e861e9400c827b009201e42f78043006204640208a4d12ea013c34289ce8033278c4a491f91471005e014804b00a201e400985852612207440c87430ece00644c189e3140a3d64185838b002e1a842cb8d6f1472477c8fc821909b613744a4805b05c6019a00bc0290096006450289e306161a5c02880790026161498488190ece260c7ac887f1106206c3588053145e005c18c838d070203244a480bb005601cc51c4017803200a40258a2f130628140098585261220643b389e30fe6097c34b887f110626dc02980130b0a4c2440e87a50e8618d43d7854b0c72006c017801712de00d4327402f8b0a4c2440e87a50c6a1b4c31c8f810bde193c2d4843101c20b9c29b8efe8037130425f85a70a0e050c0229116803300a4025805100f2004c2c29309103a1d0c2b980490cf217fc0b1803b13be006443688710d2e25d404b89ab005e282c00d8c6102863eac022ca5b05ce45a2017c39f0032165c6b7802f06e2285a01dc079002600a4025867902c601242f785ff0ae6161498488190ece206c3ab86350da618e402b805900ca130425f867906e60e2c0b18049088a15cc26a86350f52161403c85a7008a00ec02f81cd0e361dfc034811103464c0c05a838d12ea24ea034c4f107721a141f5403b8b4e15cc26a87a91d5601a4278814f028619441aa803a808b0114162888c80d3073438f8eab229e0ee2032d309103a1e9431c864f0b52318412284310a76222444692ac80b3004c014804b0cf2161431a930910321d9c2b980490bfe058c02b8373071617bc2cb8d6f00b249d44ba868500ca01a44e98a71005e18b413f820302020202034c6971ade165c025930910361d5c40e87a50e86004c31c8069006249ac026812300e227641ab40698d420f14017896923be47e426d84dd1266019e05a815080cb02cc06184cd258e0f140e3405980b21a4c4fc40598ae6161402c804f134a1a141b3802f13ee0f3c0e381010c5a09fc101891880af004c23983750cb63cdc01d839f0b2e00bc70240518052012c31c862500a2004a029c54b1fd21354517405188821ac42c28b1d17a6260c502825f0161012e0688088801f3cdc0078374806312e41fa852d0c9d00be35083c506ce01843bd80b50c620fa47d781a309b6029a014c0310066004c95383b701ce18e4014838b073e0f2c025804108b24a8c4a14029805200bc1b683b7254e00c42a58033010607fc01a869f00f6004c2c2809b019a0f3c00482e302ce05845e3812f00821a5c02384b91966482c09e404b806200cc00983b701ce)) (q (ReplayFast.packedGroup 4 0x4c18584d30d6a1a7437187a3010e1f4c3df85330632160c2b985530b524c147e9400b817a0026000800514a2000c4eb800914c2002c1fc843f13fe15c403c8a3d00261a7418384bb09a614cc7c285fd0e6d002e000800914c2005400340098002007400140058002000c6b791cc8007004400183c5000200340038a750d160f34002915325f2093c16180e901e23352002c001001a001c00183cb078a29d40028a3d001600240098a510a6629e42248e6b0d16454c8238fd51d1611c44ff8bd51342012c08d40058002000c1e28a751ade28f400583cd03fd000e000800d000e29d4316918b00020014007800313ad003e0028001001a001c7d6831900220edc16f4005800a00041d0806b12c20e7c1c589a1001a286c53a89ff0096003c01c876b050229e2002c00114ea0034003827f000a0d9c144804b0166005c03592df2281005e0258001001a001c53a80171de500160008a75001a001c1e783a5000a3bcc05a8017886628f430982650542298426a800114ea3ecc4eb800d000e28f43448a1b061200ac10089a10d6a1a2c4ff932f14f216b479c87550dc6088c19087a323d644f2002c3cf074a00040068a1b1342097c31d86b5000e116c46188bf12c201ac313806113fe4b7c2398055000a36c43b5808b01b602940a787a50dd2) (ReplayFast.packedGroup 1 0x7c000800b000e27fc00880031cd62982001c009000616ac0008a3d0016286c342800514a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26888 : (runProg 6 (evenMask 217) (s26888,get4 s26888 0) p26888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h16 h52 h62 h64 h78 h91 h96 h103 h106 h124 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s26888 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,(R (R Z5530 u62 62) u126 126),Z903,Z903⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z7736,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1098,Z5958,Z1098,Z1098⟩,⟨Z1970,Z6975,Z1970,Z1970⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5020 u15 15) u106 106) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),Z6206,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2206,Z7209,Z2206,Z2206⟩,Z3418⟩,⟨⟨(R u78 Z635 78),(R (R Z5256 u62 62) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,Z6506,Z1495,Z1495⟩,⟨Z2401,Z7535,Z2401,Z2401⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R (R Z5678 u62 62) u126 126),Z942,Z942⟩,⟨(R u4 Z1825 4),Z6814,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z7778,Z2753,Z2753⟩⟩,⟨⟨Z228,(R (R (R Z4667 u62 62) u112 112) u126 126),Z228,Z228⟩,⟨Z1123,Z6016,Z1123,Z1123⟩,⟨(R u103 Z2016 103),Z7022,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5049 u15 15) u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1300,Z6266,Z1300,Z1300⟩,⟨Z2234,Z7252,Z2234,Z2234⟩,Z3473⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5312 u62 62) u126 126) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6550,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u16 Z2463 16),Z7600,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4195 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5794 u62 62) u126 126),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u53 Z1879 53),Z6852,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z7834,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z315,(R (R (R Z4730 u62 62) u126 126) u127 127),Z315,Z315⟩,⟨Z1155,Z6082,Z1155,Z1155⟩,⟨Z2050,Z7107,Z2050,Z2050⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5111 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,Z6378,Z1338,Z1338⟩,⟨(R Z2267 u60 60),Z7287,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3539⟩,⟨⟨(R Z752 u80 80),(R (R Z5395 u62 62) u126 126),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u96 Z1637 96),Z6610,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2585,Z7649,Z2585,Z2585⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5837 u62 62) u126 126) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,Z6914,Z1939,Z1939⟩,(R u57 Z2928 57)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4944 u15 15),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1181,Z6150,Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z7139,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5192 u62 62) u126 126) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6450,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2328,Z7491,Z2328,Z2328⟩,Z3585⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6674,Z1712,Z1712⟩,⟨(R u52 Z2667 52),Z7688,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z5553,Z913,Z913⟩,⟨Z1789,Z6760,Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z7744,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4613 u62 62) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1103,Z5978,Z1103,Z1103⟩,⟨Z1974,Z6979,Z1974,Z1974⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5027 u15 15) u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z7221,Z2215,Z2215⟩,Z3425⟩,⟨⟨Z644,(R Z5281 u120 120),Z644,Z644⟩,⟨Z1499,Z6520,Z1499,Z1499⟩,⟨Z2413,Z7558,Z2413,Z2413⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4104 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R (R Z5700 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z6822,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z7784,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4679 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1127,Z6038,Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z7031,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z5056 u15 15) u62 62) u126 126) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1310,Z6278,Z1310,Z1310⟩,⟨Z2238,Z7260,Z2238,Z2238⟩,Z3491⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5332,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1566,Z6560,Z1566,Z1566⟩,⟨(R Z2475 u64 64),Z7619,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4245 u62 62) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5805 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6870,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u52 Z2865 52)⟩,⟨⟨(R u103 Z322 103),(R Z4915 u15 15),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1161,Z6102,Z1161,Z1161⟩,⟨Z2056,Z7115,Z2056,Z2056⟩,Z3321⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1346,Z6402,Z1346,Z1346⟩,⟨(R (R Z2290 u106 106) u112 112),Z7334,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3547⟩,⟨⟨(R Z756 u80 80),(R (R (R Z5401 u62 62) u112 112) u126 126),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6620,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2609 u116 116),Z7657,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4399,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z6928,Z1949,Z1949⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4961 u15 15) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1192,Z6160,Z1192,Z1192⟩,⟨Z2151,Z7145,Z2151,Z2151⟩,Z3375⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5206 u62 62) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1435 124),Z6462,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2344,Z7503,Z2344,Z2344⟩,Z3593⟩,⟨⟨Z864,(R (R (R Z5479 u62 62) u91 91) u126 126),Z864,Z864⟩,⟨Z1734,Z6690,Z1734,Z1734⟩,⟨(R u52 Z2679 52),Z7699,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5571 u112 112) u127 127),Z917,Z917⟩,⟨(R u103 Z1797 103),Z6798,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2744 117),Z7755,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4641 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,Z5990,Z1113,Z1113⟩,⟨(R u103 Z2007 103),Z6995,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2999⟩,⟨⟨Z440,(R (R (R Z5034 u15 15) u62 62) u126 126),Z440,Z440⟩,⟨(R u121 Z1271 121),Z6238,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z7232,Z2220,Z2220⟩,Z3441⟩,⟨⟨(R u78 Z684 78),(R Z5291 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1527 96),Z6537,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 Z2438 103),Z7569,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4115 u15 15) u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R Z5762 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6826,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2789 117),Z7797,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4703 u62 62) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1135,Z6056,Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z7049,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z526,(R Z5072 u127 127),Z526,Z526⟩,⟨Z1320,Z6352,Z1320,Z1320⟩,⟨Z2242,Z7269,Z2242,Z2242⟩,Z3501⟩,⟨⟨Z744,Z5358,Z744,Z744⟩,⟨(R (R Z1578 u15 15) u32 32),Z6580,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7633,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4277,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6889,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2914 57)⟩,⟨⟨Z334,(R Z4921 u15 15),Z334,Z334⟩,⟨Z1167,Z6124,Z1167,Z1167⟩,⟨Z2083,Z7122,Z2083,Z2083⟩,Z3331⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z5170 u62 62) u126 126),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1358,Z6414,Z1358,Z1358⟩,⟨Z2316,Z7358,Z2316,Z2316⟩,Z3566⟩,⟨⟨(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32),(R Z5407 u127 127),(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32)⟩,⟨(R u1 Z1663 1),Z6640,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2621 52),Z7669,(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4415 u62 62) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5855 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6954,Z1961,Z1961⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4972 u15 15) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1205,Z6186,Z1205,Z1205⟩,⟨Z2159,Z7160,Z2159,Z2159⟩,Z3384⟩,⟨⟨(R u78 Z626 78),(R (R Z5215 u91 91) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1450,Z6478,Z1450,Z1450⟩,⟨Z2348,Z7513,Z2348,Z2348⟩,Z3598⟩,⟨⟨Z885,(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),Z885,Z885⟩,⟨Z1741,Z6721,Z1741,Z1741⟩,⟨(R u53 Z2725 53),Z7714,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z5582 u62 62) u120 120) u126 126),Z935,Z935⟩,⟨(R u103 Z1808 103),Z6806,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2749 117),Z7763,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4655 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,Z6006,Z1117,Z1117⟩,⟨(R u103 Z2011 103),Z7004,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5041 u15 15) u112 112) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1288,Z6253,Z1288,Z1288⟩,⟨Z2225,Z7241,Z2225,Z2225⟩,Z3469⟩,⟨⟨(R u78 Z688 78),(R (R Z5301 u62 62) u126 126),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1532 78),Z6545,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7584,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4175 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6843,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z7812,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R (R (R Z4715 u62 62) u120 120) u126 126),Z281,Z281⟩,⟨Z1151,Z6062,Z1151,Z1151⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z543 u91 91),(R Z5097 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1330,Z6362,Z1330,Z1330⟩,⟨Z2253,Z7279,Z2253,Z2253⟩,Z3527⟩,⟨⟨Z748,Z5382,Z748,Z748⟩,⟨Z1593,Z6588,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7640,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4307 u62 62) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z5826 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z6904,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4933 u15 15) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,Z6138,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z7129,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R u68 Z581 68),(R (R Z5181 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z6430,Z1394,Z1394⟩,⟨Z2321,Z7384,Z2321,Z2321⟩,Z3577⟩,⟨⟨(R u1 Z814 1),(R Z5423 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6658,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z7675,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4506 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1087,(R (R (R Z5868 u62 62) u126 126) u127 127),Z1087,Z1087⟩,⟨Z1965,Z6964,Z1965,Z1965⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4995 u15 15) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),Z6193,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2194,Z7182,Z2194,Z2194⟩,Z3390⟩,⟨⟨(R u78 Z631 78),(R (R Z5221 u91 91) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1472,Z6493,Z1472,Z1472⟩,⟨Z2359,Z7522,Z2359,Z2359⟩,Z3621⟩,⟨⟨Z895,(R (R (R Z5501 u62 62) u91 91) u126 126),Z895,Z895⟩,⟨Z1761,Z6734,Z1761,Z1761⟩,⟨(R u53 Z2731 53),Z7723,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,(R Z5545 u106 106),Z905,Z905⟩,⟨Z1773,Z6757,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z7737,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,(R (R (R Z4583 u62 62) u106 106) u126 126),Z175,Z175⟩,⟨Z1099,Z5962,Z1099,Z1099⟩,⟨Z1971,Z6976,Z1971,Z1971⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z422 65),(R Z5021 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u120 120),Z6210,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,Z7210,Z2207,Z2207⟩,Z3420⟩,⟨⟨Z637,(R (R (R Z5275 u62 62) u106 106) u126 126),Z637,Z637⟩,⟨Z1496,Z6510,Z1496,Z1496⟩,⟨Z2402,Z7552,Z2402,Z2402⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z944,(R (R Z5685 u62 62) u126 126),Z944,Z944⟩,⟨(R u4 Z1827 4),Z6818,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z7779,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4668 u62 62) u112 112) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,Z6018,Z1124,Z1124⟩,⟨(R u103 Z2018 103),Z7023,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,(R (R Z5050 u15 15) u127 127),Z493,Z493⟩,⟨Z1302,Z6270,Z1302,Z1302⟩,⟨Z2235,Z7253,Z2235,Z2235⟩,Z3475⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5319 u91 91),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u78 Z1543 78),Z6553,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u16 Z2467 16),Z7601,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z5796 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z6857,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7837,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z316 103),(R (R (R Z4731 u62 62) u126 126) u127 127),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1156,Z6086,Z1156,Z1156⟩,⟨(R Z2052 u39 39),Z7108,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3237⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z5113 u62 62) u126 126),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1339,Z6382,Z1339,Z1339⟩,⟨(R Z2268 u60 60),Z7315,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3540⟩,⟨⟨(R Z753 u80 80),(R Z5396 u127 127),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6614,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2606,Z7654,Z2606,Z2606⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5839 u112 112) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z6919,Z1942,Z1942⟩,(R u57 Z2929 57)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4950 u15 15) u62 62) u126 126),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1182,Z6154,Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z7140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3359⟩,⟨⟨Z599,(R Z5193 u91 91),Z599,Z599⟩,⟨(R (R Z1420 u32 32) u60 60),Z6453,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2334,Z7496,Z2334,Z2334⟩,Z3586⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z6676,Z1723,Z1723⟩,⟨(R u52 Z2672 52),Z7691,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R (R Z5557 u62 62) u126 126),Z914,Z914⟩,⟨(R Z1790 u39 39),Z6761,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2741 117),Z7749,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4614 u62 62) u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1104,Z5982,Z1104,Z1104⟩,⟨Z1975,Z6986,Z1975,Z1975⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z5028 u15 15) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z7223,Z2216,Z2216⟩,Z3427⟩,⟨⟨Z645,(R (R Z5283 u62 62) u126 126),Z645,Z645⟩,⟨Z1500,Z6522,Z1500,Z1500⟩,⟨(R (R Z2423 u15 15) u39 39),Z7561,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4107 u15 15) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R (R Z5703 u62 62) u120 120) u126 126),Z966,Z966⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6823,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2760 53),Z7787,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4686 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1128,Z6046,Z1128,Z1128⟩,⟨(R u103 Z2023 103),Z7042,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z517,(R Z5058 u91 91),Z517,Z517⟩,⟨Z1313,Z6282,Z1313,Z1313⟩,⟨Z2239,Z7261,Z2239,Z2239⟩,Z3493⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5338 u62 62) u126 126),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1568,Z6570,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7623,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4246 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5806 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z6874,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u52 Z2866 52)⟩,⟨⟨(R u103 Z323 103),(R Z4916 u15 15),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1163,Z6114,Z1163,Z1163⟩,⟨(R u103 Z2057 103),Z7118,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3323⟩,⟨⟨(R u4 Z560 4),Z5157,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,Z6406,Z1347,Z1347⟩,⟨Z2295,Z7339,Z2295,Z2295⟩,Z3548⟩,⟨⟨Z757,(R (R Z5402 u112 112) u127 127),Z757,Z757⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6630,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2610 u116 116),Z7660,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4407 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5846 u112 112) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6947,Z1954,Z1954⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1195,Z6170,Z1195,Z1195⟩,⟨Z2154,Z7154,Z2154,Z2154⟩,Z3378⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5207 u127 127),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6466,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2345,Z7507,Z2345,Z2345⟩,Z3594⟩,⟨⟨Z873,(R (R Z5480 u91 91) u127 127),Z873,Z873⟩,⟨Z1735,Z6692,Z1735,Z1735⟩,⟨(R (R u52 Z2690 52) u60 60),Z7701,(R (R u52 Z2690 52) u60 60),(R (R u52 Z2690 52) u60 60)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,Z5572,Z922,Z922⟩,⟨(R u103 Z1802 103),Z6799,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2745 117),Z7756,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4644 u62 62) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨(R u103 Z2008 103),Z6996,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z3010 57)⟩,⟨⟨Z450,(R (R Z5035 u15 15) u127 127),Z450,Z450⟩,⟨(R u121 Z1279 121),Z6242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z7234,Z2221,Z2221⟩,Z3443⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5296 u62 62) u112 112) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1528 96),Z6538,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2440,Z7574,Z2440,Z2440⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4116 u15 15) u62 62) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R (R Z5766 u62 62) u106 106) u126 126),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6834,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7799,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4704 u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1137,Z6058,Z1137,Z1137⟩,⟨(R u103 Z2027 103),Z7083,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z532,(R (R Z5086 u62 62) u126 126),Z532,Z532⟩,⟨Z1322,Z6354,Z1322,Z1322⟩,⟨Z2243,Z7272,Z2243,Z2243⟩,Z3503⟩,⟨⟨Z745,(R (R Z5361 u62 62) u126 126),Z745,Z745⟩,⟨(R u96 Z1581 96),Z6581,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4295,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1013 68),(R Z5817 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6893,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4922 u15 15) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,Z6126,Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z7123,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R Z5171 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,Z6418,Z1363,Z1363⟩,⟨Z2318,Z7366,Z2318,Z2318⟩,Z3568⟩,⟨⟨(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32),(R (R Z5410 u62 62) u126 126),(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32)⟩,⟨Z1680,Z6642,Z1680,Z1680⟩,⟨(R u52 Z2623 52),Z7670,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4488 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z6955,Z1962,Z1962⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z384 u80 80),(R (R Z4975 u15 15) u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1206 u32 32),Z6188,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2161,Z7163,Z2161,Z2161⟩,Z3385⟩,⟨⟨(R u78 Z627 78),(R Z5217 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1453,Z6480,Z1453,Z1453⟩,⟨Z2349,Z7516,Z2349,Z2349⟩,Z3611⟩,⟨⟨Z887,(R (R (R Z5493 u91 91) u112 112) u127 127),Z887,Z887⟩,⟨Z1744,Z6725,Z1744,Z1744⟩,⟨(R u53 Z2726 53),Z7718,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z5586 u62 62) u126 126) u127 127),Z938,Z938⟩,⟨Z1815,Z6809,Z1815,Z1815⟩,⟨(R u117 Z2750 117),Z7769,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4659 u112 112) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,Z6008,Z1118,Z1118⟩,⟨(R u103 Z2012 103),Z7005,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z466 u14 14),(R Z5042 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1289,Z6254,Z1289,Z1289⟩,⟨Z2228,Z7242,Z2228,Z2228⟩,Z3470⟩,⟨⟨(R u78 Z695 78),(R Z5303 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),Z6546,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u16 Z2458 16),Z7588,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4181 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R (R Z5784 u62 62) u106 106) u120 120) u126 126),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u68 Z1859 68),Z6844,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z7818,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4716 u62 62) u120 120) u126 126),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1152,Z6070,Z1152,Z1152⟩,⟨Z2044,Z7091,Z2044,Z2044⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5100 u62 62) u91 91) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1335,Z6366,Z1335,Z1335⟩,⟨Z2255,Z7280,Z2255,Z2255⟩,Z3530⟩,⟨⟨Z749,(R Z5383 u112 112),Z749,Z749⟩,⟨(R (R Z1605 u91 91) u127 127),Z6592,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2560,Z7643,Z2560,Z2560⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4308 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5827 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,(R u57 Z2922 57)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4935 u15 15) u62 62) u126 126),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1178,Z6142,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z7131,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨(R u68 Z586 68),(R Z5183 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1397,Z6434,Z1397,Z1397⟩,⟨Z2322,Z7388,Z2322,Z2322⟩,Z3581⟩,⟨⟨(R u65 Z840 65),(R (R Z5424 u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6660,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z7678,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4508 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,(R (R (R (R Z5871 u62 62) u120 120) u126 126) u127 127),Z1088,Z1088⟩,⟨Z1966,Z6967,Z1966,Z1966⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5000 u15 15) u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),Z6194,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2195,Z7184,Z2195,Z2195⟩,Z3412⟩,⟨⟨(R u78 Z632 78),(R Z5225 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1473,Z6494,Z1473,Z1473⟩,⟨(R (R Z2374 u14 14) u62 62),Z7525,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,Z3627⟩,⟨⟨Z897,(R (R (R (R Z5504 u62 62) u91 91) u120 120) u126 126),Z897,Z897⟩,⟨(R Z1762 u106 106),Z6736,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),Z7724,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z908,(R (R (R Z5549 u62 62) u106 106) u126 126),Z908,Z908⟩,⟨(R Z1787 u39 39),Z6758,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),Z7738,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,Z5966,Z1100,Z1100⟩,⟨Z1972,Z6977,Z1972,Z1972⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5022 u15 15) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6212,Z1235,Z1235⟩,⟨Z2210,Z7212,Z2210,Z2210⟩,Z3422⟩,⟨⟨Z639,(R (R Z5276 u106 106) u127 127),Z639,Z639⟩,⟨Z1497,Z6512,Z1497,Z1497⟩,⟨Z2404,Z7553,Z2404,Z2404⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3966 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R (R (R Z5691 u62 62) u112 112) u126 126),Z950,Z950⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6820,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2756 53),Z7782,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4674,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,Z6020,Z1125,Z1125⟩,⟨(R u103 Z2020 103),Z7027,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z503,(R (R (R (R Z5052 u15 15) u62 62) u120 120) u126 126),Z503,Z503⟩,⟨Z1304,Z6272,Z1304,Z1304⟩,⟨Z2236,Z7254,Z2236,Z2236⟩,Z3488⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5325 u62 62) u91 91) u126 126),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1553,Z6554,Z1553,Z1553⟩,⟨(R u16 Z2469 16),Z7602,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4199,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z5800 u62 62) u112 112) u126 126),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u53 Z1888 53),Z6865,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),Z7843,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4732 u62 62) u126 126) u127 127),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1158,Z6088,Z1158,Z1158⟩,⟨(R Z2053 u39 39),Z7109,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3317⟩,⟨⟨(R u4 Z554 4),(R Z5114 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,Z6386,Z1340,Z1340⟩,⟨(R u124 Z2276 124),Z7320,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3543⟩,⟨⟨(R Z754 u80 80),(R Z5397 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6616,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2607 u116 116),Z7655,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5841 u62 62) u112 112) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6920,Z1945,Z1945⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z4951 u15 15) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1186,Z6156,Z1186,Z1186⟩,⟨Z2147,Z7141,Z2147,Z2147⟩,Z3372⟩,⟨⟨Z618,Z5194,Z618,Z618⟩,⟨(R u96 Z1431 96),Z6454,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2336,Z7501,Z2336,Z2336⟩,Z3589⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6678,Z1726,Z1726⟩,⟨(R u52 Z2673 52),Z7692,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5564 u62 62) u126 126),Z915,Z915⟩,⟨(R Z1791 u39 39),Z6767,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2742 117),Z7750,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4615 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,⟨Z1976,Z6988,Z1976,Z1976⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5029 u15 15) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z6222,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z7224,Z2217,Z2217⟩,Z3428⟩,⟨⟨Z651,(R Z5284 u127 127),Z651,Z651⟩,⟨Z1505,Z6524,Z1505,Z1505⟩,⟨(R (R Z2425 u15 15) u39 39),Z7567,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4113 u15 15) u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R (R (R Z5707 u62 62) u126 126) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z6824,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),Z7788,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4701 u62 62) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1129,Z6050,Z1129,Z1129⟩,⟨(R u103 Z2024 103),Z7047,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z518 u15 15),Z5059,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1317,Z6284,Z1317,Z1317⟩,⟨Z2240,Z7262,Z2240,Z2240⟩,Z3495⟩,⟨⟨Z742,(R Z5339 u127 127),Z742,Z742⟩,⟨Z1571,Z6576,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7624,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4247 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5809 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z6875,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u52 Z2878 52)⟩,⟨⟨(R u103 Z327 103),(R (R (R Z4919 u15 15) u62 62) u126 126),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1165,Z6118,Z1165,Z1165⟩,⟨(R u103 Z2060 103),Z7119,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3325⟩,⟨⟨(R u4 Z561 4),(R (R Z5163 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1348,Z6409,Z1348,Z1348⟩,⟨Z2299,Z7349,Z2299,Z2299⟩,Z3550⟩,⟨⟨(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32),Z5403,(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6634,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2611,Z7662,Z2611,Z2611⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4413 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5848 u62 62) u112 112) u120 120) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6949,Z1957,Z1957⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,Z6178,Z1198,Z1198⟩,⟨Z2157,Z7158,Z2157,Z2157⟩,Z3380⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5208 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6470,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2346,Z7508,Z2346,Z2346⟩,Z3595⟩,⟨⟨Z879,(R (R (R Z5486 u62 62) u91 91) u126 126),Z879,Z879⟩,⟨Z1736,Z6717,Z1736,Z1736⟩,⟨(R (R u52 Z2692 52) u60 60),Z7707,(R (R u52 Z2692 52) u60 60),(R (R u52 Z2692 52) u60 60)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5575 u62 62) u126 126),Z926,Z926⟩,⟨(R u103 Z1803 103),Z6800,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2747 117),Z7759,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4651 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,Z5998,Z1115,Z1115⟩,⟨(R u103 Z2009 103),Z6997,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z3011 57)⟩,⟨⟨Z456,(R (R Z5036 u15 15) u112 112),Z456,Z456⟩,⟨(R u121 Z1280 121),Z6246,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z7235,Z2222,Z2222⟩,Z3445⟩,⟨⟨(R u78 Z686 78),(R (R Z5297 u112 112) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6541,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u103 Z2442 103),Z7578,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4153,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5772 u62 62) u106 106) u112 112) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z6835,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z7804,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4713 u62 62) u120 120) u126 126),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1146,Z6060,Z1146,Z1146⟩,⟨(R u103 Z2028 103),Z7086,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z540 u91 91),(R Z5088 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1326,Z6358,Z1326,Z1326⟩,⟨Z2247,Z7274,Z2247,Z2247⟩,Z3505⟩,⟨⟨Z746,(R (R Z5375 u106 106) u112 112),Z746,Z746⟩,⟨(R u96 Z1582 96),Z6582,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7637,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4305 u62 62) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1018 u116 116),(R (R (R Z5821 u62 62) u112 112) u126 126),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6895,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4923 u15 15),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1172,Z6129,Z1172,Z1172⟩,⟨(R u57 Z2089 57),Z7124,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339⟩,⟨⟨(R u68 Z574 68),(R (R Z5174 u112 112) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,Z6422,Z1364,Z1364⟩,⟨Z2319,Z7379,Z2319,Z2319⟩,Z3574⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R (R Z5413 u62 62) u120 120) u126 126),(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨(R u65 Z1689 65),Z6654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z7673,Z2639,Z2639⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4491,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1070,Z1070⟩,⟨Z1963,Z6959,Z1963,Z1963⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R (R (R Z4977 u15 15) u62 62) u126 126),Z387,Z387⟩,⟨(R Z1207 u32 32),Z6190,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2162,Z7164,Z2162,Z2162⟩,Z3386⟩,⟨⟨(R u78 Z628 78),(R (R Z5218 u91 91) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,Z6482,Z1469,Z1469⟩,⟨Z2350,Z7517,Z2350,Z2350⟩,Z3613⟩,⟨⟨Z888,(R Z5494 u91 91),Z888,Z888⟩,⟨Z1750,Z6726,Z1750,Z1750⟩,⟨(R u53 Z2728 53),Z7719,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5665 u106 106) u112 112),Z940,Z940⟩,⟨Z1818,Z6811,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7771,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4665 u62 62) u112 112) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,Z6010,Z1119,Z1119⟩,⟨(R u103 Z2013 103),Z7012,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5045 u15 15) u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1290,Z6258,Z1290,Z1290⟩,⟨Z2230,Z7244,Z2230,Z2230⟩,Z3471⟩,⟨⟨(R u78 Z696 78),(R (R Z5305 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1537 96),Z6548,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2459,Z7592,Z2459,Z2459⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R (R Z4182 u62 62) u126 126),Z88,Z88⟩,⟨(R u4 Z982 4),(R (R (R (R Z5788 u62 62) u106 106) u126 126) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z6850,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z7827,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4719 u120 120) u127 127),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1153,Z6074,Z1153,Z1153⟩,⟨Z2046,Z7097,Z2046,Z2046⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z545 u91 91),(R (R Z5101 u91 91) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1336,Z6370,Z1336,Z1336⟩,⟨Z2264,Z7283,Z2264,Z2264⟩,Z3531⟩,⟨⟨Z750,(R Z5389 u127 127),Z750,Z750⟩,⟨(R u96 Z1634 96),Z6602,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u52 Z2573 52),Z7647,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4311 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1033 53),(R (R Z5830 u62 62) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1935,Z6911,Z1935,Z1935⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4936 u15 15) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,Z6146,Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z7132,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨(R u68 Z587 68),(R (R Z5185 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),Z6436,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2325,Z7389,Z2325,Z2325⟩,Z3582⟩,⟨⟨(R u65 Z843 65),(R (R Z5427 u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z7679,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4564 u106 106) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1090,Z5914,Z1090,Z1090⟩,⟨Z1968,Z6971,Z1968,Z1968⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1216 96),Z6198,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2196,Z7204,Z2196,Z2196⟩,Z3413⟩,⟨⟨(R u78 Z633 78),(R Z5228 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1479,Z6498,Z1479,Z1479⟩,⟨(R u78 Z2383 78),Z7533,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3632⟩,⟨⟨Z899,(R (R (R Z5505 u91 91) u120 120) u127 127),Z899,Z899⟩,⟨(R Z1763 u106 106),Z6740,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2733 53),Z7727,(R u53 Z2733 53),(R u53 Z2733 53)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R Z5550 u106 106) u127 127),Z911,Z911⟩,⟨(R Z1788 u39 39),Z6759,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),Z7743,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4607 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,Z5974,Z1101,Z1101⟩,⟨Z1973,Z6978,Z1973,Z1973⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z427 65),(R Z5023 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6214,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z7220,Z2212,Z2212⟩,Z3424⟩,⟨⟨Z641,Z5277,Z641,Z641⟩,⟨Z1498,Z6518,Z1498,Z1498⟩,⟨Z2407,Z7557,Z2407,Z2407⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4088 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R (R Z5696 u62 62) u126 126),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6821,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z7783,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4676,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1126,Z6034,Z1126,Z1126⟩,⟨(R u103 Z2021 103),Z7028,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5053 u15 15) u120 120) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1305,Z6274,Z1305,Z1305⟩,⟨Z2237,Z7259,Z2237,Z2237⟩,Z3489⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5326 u91 91) u127 127),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1564,Z6557,Z1564,Z1564⟩,⟨(R u16 Z2472 16),Z7618,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4239 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5802,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u53 Z1891 53),Z6869,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z321,(R (R Z4906 u15 15) u91 91),Z321,Z321⟩,⟨Z1160,Z6090,Z1160,Z1160⟩,⟨(R Z2055 u39 39),Z7114,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3319⟩,⟨⟨(R u4 Z555 4),(R (R Z5136 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1342,Z6390,Z1342,Z1342⟩,⟨(R u124 Z2278 124),Z7323,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3546⟩,⟨⟨(R Z755 u80 80),(R (R Z5399 u112 112) u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u96 Z1643 96),Z6618,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2608 u116 116),Z7656,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4385,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z5842 u112 112) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z6923,Z1948,Z1948⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4960 u15 15) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1189,Z6158,Z1189,Z1189⟩,⟨Z2149,Z7142,Z2149,Z2149⟩,Z3373⟩,⟨⟨Z619,Z5202,Z619,Z619⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6460,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2342,Z7502,Z2342,Z2342⟩,Z3591⟩,⟨⟨Z859,(R (R Z5477 u91 91) u120 120),Z859,Z859⟩,⟨Z1729,Z6680,Z1729,Z1729⟩,⟨(R u52 Z2678 52),Z7694,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R (R (R Z5570 u62 62) u112 112) u126 126),Z916,Z916⟩,⟨(R u103 Z1792 103),Z6796,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u117 Z2743 117),Z7754,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4616 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z5989,Z1108,Z1108⟩,⟨(R u103 Z2005 103),Z6992,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z2981 121)⟩,⟨⟨Z436,(R Z5030 u15 15),Z436,Z436⟩,⟨(R u121 Z1270 121),Z6224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z7227,Z2219,Z2219⟩,Z3430⟩,⟨⟨(R u78 Z683 78),(R (R Z5290 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6533,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R (R Z2426 u15 15) u39 39),Z7568,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4114 u15 15) u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6825,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2786 117),Z7791,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,(R (R Z4702 u62 62) u126 126),Z264,Z264⟩,⟨Z1134,Z6054,Z1134,Z1134⟩,⟨(R u103 Z2025 103),Z7048,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z520,(R (R Z5071 u62 62) u126 126),Z520,Z520⟩,⟨Z1319,Z6350,Z1319,Z1319⟩,⟨Z2241,Z7265,Z2241,Z2241⟩,Z3498⟩,⟨⟨Z743,Z5357,Z743,Z743⟩,⟨(R (R Z1574 u15 15) u32 32),Z6578,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7627,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4251 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6878,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2883 u64 64)⟩,⟨⟨Z328,(R (R Z4920 u15 15) u127 127),Z328,Z328⟩,⟨Z1166,Z6122,Z1166,Z1166⟩,⟨(R (R Z2082 u112 112) u120 120),Z7120,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3327⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5164 u127 127),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1349,Z6410,Z1349,Z1349⟩,⟨Z2304,Z7357,Z2304,Z2304⟩,Z3563⟩,⟨⟨(R u16 (R (R Z780 u14 14) u15 15) 16),(R (R Z5406 u62 62) u126 126),(R u16 (R (R Z780 u14 14) u15 15) 16),(R u16 (R (R Z780 u14 14) u15 15) 16)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6638,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2613,Z7667,Z2613,Z2613⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4414 u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5852 u62 62) u112 112) u126 126) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,Z6953,Z1959,Z1959⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4965 u15 15) u91 91) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z6182,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2158,Z7159,Z2158,Z2158⟩,Z3382⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5212 u91 91) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,Z6474,Z1447,Z1447⟩,⟨Z2347,Z7512,Z2347,Z2347⟩,Z3596⟩,⟨⟨Z882,(R (R Z5489 u91 91) u112 112),Z882,Z882⟩,⟨Z1738,Z6719,Z1738,Z1738⟩,⟨(R u53 Z2724 53),Z7708,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R (R Z5579 u62 62) u126 126),Z928,Z928⟩,⟨Z1805,Z6801,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z7760,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4652 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z6002,Z1116,Z1116⟩,⟨(R u103 Z2010 103),Z7003,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z461 u14 14),(R (R (R (R Z5040 u15 15) u62 62) u112 112) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1282 u91 91),Z6252,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z7238,Z2224,Z2224⟩,Z3446⟩,⟨⟨(R u78 Z687 78),Z5298,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1531,Z6542,Z1531,Z1531⟩,⟨(R u103 Z2445 103),Z7582,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4167,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6839,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z7809,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R (R (R Z4714 u62 62) u120 120) u126 126),Z277,Z277⟩,⟨Z1150,Z6061,Z1150,Z1150⟩,⟨(R u103 Z2029 103),Z7087,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z541,(R Z5093 u91 91),Z541,Z541⟩,⟨Z1328,Z6361,Z1328,Z1328⟩,⟨Z2249,Z7275,Z2249,Z2249⟩,Z3506⟩,⟨⟨Z747,(R (R (R Z5380 u62 62) u106 106) u126 126),Z747,Z747⟩,⟨(R u96 Z1587 96),Z6586,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7639,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4306 u62 62) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1023,Z5823,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6897,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z340 4),(R Z4932 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1176,Z6130,Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z7128,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5176 u62 62) u112 112) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z6426,Z1367,Z1367⟩,⟨Z2320,Z7383,Z2320,Z2320⟩,Z3575⟩,⟨⟨(R (R u16 (R Z784 u14 14) 16) u32 32),(R (R (R Z5417 u62 62) u126 126) u127 127),(R (R u16 (R Z784 u14 14) 16) u32 32),(R (R u16 (R Z784 u14 14) 16) u32 32)⟩,⟨(R u65 Z1692 65),Z6656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z7674,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4499 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1076,Z1076⟩,⟨Z1964,Z6961,Z1964,Z1964⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4978 u15 15) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),Z6192,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,Z7167,Z2189,Z2189⟩,Z3388⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1471,Z6484,Z1471,Z1471⟩,⟨Z2353,Z7518,Z2353,Z2353⟩,Z3620⟩,⟨⟨Z894,(R (R (R Z5497 u62 62) u91 91) u126 126),Z894,Z894⟩,⟨(R Z1760 u106 106),Z6727,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2729 53),Z7720,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z5670 u62 62) u106 106) u126 126),Z941,Z941⟩,⟨(R u4 Z1822 4),Z6813,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z7772,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,(R (R (R Z4666 u62 62) u112 112) u126 126),Z225,Z225⟩,⟨Z1121,Z6014,Z1121,Z1121⟩,⟨(R u103 Z2014 103),Z7018,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u78 Z478 78),(R (R Z5046 u15 15) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1299,Z6262,Z1299,Z1299⟩,⟨Z2233,Z7245,Z2233,Z2233⟩,Z3472⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5308 u62 62) u120 120) u126 126),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6549,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u16 Z2461 16),Z7599,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4183 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z5790,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1865 u116 116),Z6851,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2819 53),Z7833,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R Z4729 u62 62) u126 126) u127 127),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1154,Z6078,Z1154,Z1154⟩,⟨Z2047,Z7103,Z2047,Z2047⟩,(R Z3234 u64 64)⟩,⟨⟨Z546,Z5106,Z546,Z546⟩,⟨Z1337,Z6374,Z1337,Z1337⟩,⟨(R Z2266 u60 60),Z7284,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3536⟩,⟨⟨Z751,(R Z5390 u112 112),Z751,Z751⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6606,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u52 Z2576 52),Z7648,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4355 u91 91) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5833 u62 62) u120 120) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z6913,Z1937,Z1937⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4937 u15 15) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,Z6148,Z1180,Z1180⟩,⟨(R u121 Z2126 121),Z7133,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1418 u60 60),Z6438,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2326,Z7392,Z2326,Z2326⟩,Z3583⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6664,Z1706,Z1706⟩,⟨Z2665,Z7682,Z2665,Z2665⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1093,Z5954,Z1093,Z1093⟩,⟨Z1969,Z6972,Z1969,Z1969⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1219 96),Z6202,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2198,Z7205,Z2198,Z2198⟩,Z3417⟩,⟨⟨(R u78 Z634 78),(R (R Z5233 u62 62) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1487,Z6502,Z1487,Z1487⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z7534,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3633⟩,⟨⟨Z901,(R (R (R (R Z5508 u62 62) u91 91) u126 126) u127 127),Z901,Z901⟩,⟨(R Z1764 u106 106),Z6750,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),Z7733,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26888 ok26888)
