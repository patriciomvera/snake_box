import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30549 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 100617059360931) (lf 9371954895824997842998) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289283) (lf 1153009474932572172) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056395) (lf 140749837140024) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 100063611633671) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 15033368672) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040648847) (lf 1153030365788028942) (lf 16040648847) (lf 16040648847)) (lf 7852564533)) (node (node (lf 18522472472) (lf 14631026778) (lf 18522472472) (lf 18522472472)) (node (lf 12550856883) (lf 1022424876948422668) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 7674638252865355120666) (lf 53332287348809) (lf 53332287348809)) (lf 17249042656)) (node (node (lf 103364831690892) (lf 14228504622) (lf 103364831690892) (lf 103364831690892)) (node (lf 1531963) (lf 1022420481317765168) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1153024869706203172) (lf 141302345375905) (lf 141302345375905)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 335909) (lf 138550948364346) (lf 335909) (lf 335909)) (node (lf 4899528773) (lf 7969822179145682452492) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 7969930297422576746566) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 1089636) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 139654889193596) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432081) (lf 6125039690877872898070) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 7896026205551489900678) (lf 1144031963700510806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571364) (lf 1022424877619511318) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52233044189211) (lf 7674593220167616217120) (lf 52233044189211) (lf 52233044189211)) (lf 3293453)) (node (node (lf 855771900802187406) (lf 981880384332185646) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548349) (lf 1022424880169648188) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 140748629196838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 13691027532) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 6493929531958414721038) (lf 14698520779) (lf 14698520779)) (lf 974965)) (node (node (lf 3288473615) (lf 14228185200) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 1135030265627770976) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 7231916392896497319958) (lf 14698569875) (lf 14698569875)) (lf 68727329366109)) (node (node (lf 12416458905) (lf 954862088592195628) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091735) (lf 1022413883174158368) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555817037) (lf 7674692299359418548256) (lf 53332555817037) (lf 53332555817037)) (lf 3227927)) (node (node (lf 2617548835) (lf 12080578612) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 124807858061382) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8121098341) (lf 1153024870511509552) (lf 8121098341) (lf 8121098341)) (lf 3178833))) (node (node (node (lf 1187973) (lf 10604306532) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 14362116182) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 6789140487533087719438) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 14027071633) (lf 7517011975) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 1035951067114553440) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 7969930271034297679894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544365527102)) (node (node (lf 12550627467) (lf 139649520484396) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 1022408385884373028) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690051105) (lf 936836689732173856) (lf 53332690051105) (lf 53332690051105)) (lf 3260709)) (node (node (lf 99517145063587) (lf 9371783759039157452854) (lf 99517145063587) (lf 99517145063587)) (node (lf 860289795624386718) (lf 7674485122781442850828) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 909355) (lf 972874282844225584) (lf 909355) (lf 909355)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3260777) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 1135007169977909302) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561924366468) (lf 1153011673955860492) (lf 116561924366468) (lf 116561924366468)) (node (lf 1941613) (lf 1153030368875036732) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 102262634921991) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 917604) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855844003982) (lf 1153035863346249742) (lf 130855844003982) (lf 130855844003982)) (lf 138554908508340)) (node (node (lf 84023517546404981246148614) (lf 1294456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 140754333827084) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 1153022670011826202) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3514795)) (node (node (lf 88521357615247) (lf 11677761582) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178115550791936065562) (lf 1022431476434206768) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140752589553824) (lf 6789194543922755797030) (lf 140752589553824) (lf 140752589553824)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 8043744288718243676218) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1153024868095590412) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 140750776664134) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215997189164187654) (lf 917511) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91277957943850287122169894) (lf 1135023668021133388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 7010483406417541988374) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 2214797335) (lf 1144034162723766362) (lf 2214797335) (lf 2214797335)) (node (lf 1098981675319574692) (lf 124804636852246) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232909840411) (lf 7231916398394055458848) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 158331889188880) (lf 100067638165556) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570810925) (lf 103360737542204) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 7674674293757002055728) (lf 131407143297191) (lf 131407143297191)) (lf 3178821))) (node (node (node (lf 335879) (lf 3383707) (lf 335879) (lf 335879)) (node (lf 11745452195) (lf 139651667968076) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 1153003977508569102) (lf 1663115) (lf 1663115)) (lf 974947)) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 126458065256550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109380) (lf 792716004097916950) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14020088513050138345532)) (node (node (lf 50031738707987) (lf 100067101294636) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 1022421579755667488) (lf 105015642841255) (lf 105015642841255)) (node (lf 1567305453124927564) (lf 7674701306558673305632) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3162395)) (node (node (lf 12013838499) (lf 963869283820683316) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 124808529166416) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121098313) (lf 1153025970023153712) (lf 8121098313) (lf 8121098313)) (lf 3424599))) (node (node (node (lf 1384593) (lf 94565516541959) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 138552827412566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1153012773601722382) (lf 130305886822541) (lf 130305886822541)) (lf 2056403)) (node (node (lf 188435) (lf 1144040758115811430) (lf 188435) (lf 188435)) (node (lf 97318457376912) (lf 1135033558256894052) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415303) (lf 82469681070102) (lf 135804250415303) (lf 135804250415303)) (lf 141304358887615)) (node (node (lf 120407194820755) (lf 1008900882047959084) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119897) (lf 1022424878559035428) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800657) (lf 1153040262600785952) (lf 53332555800657) (lf 53332555800657)) (lf 3227943)) (node (node (lf 774711505958748292) (lf 119858981978166) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1597507) (lf 6493929530858903093260) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 140749300285488) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277151)))) (node (node (node (node (lf 9518817198302440800262) (lf 3391851) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 8486322024707295297670) (lf 14228602938) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7231916387398939181068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 972880879779774524) (lf 7584194605) (lf 7584194605))) (node (node (lf 1207006484530044938) (lf 14362386518) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8707709976289488486540) (lf 15435956326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 140747018584078) (lf 62127843418185) (lf 62127843418185)) (lf 8121147447)) (node (node (lf 118208171548823) (lf 981896879556739148) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094107701) (lf 124804099964942) (lf 4094107701) (lf 4094107701)) (node (lf 123709622493337) (lf 6125057710773940551712) (lf 123709622493337) (lf 123709622493337)) (lf 3227913)) (node (node (lf 105014166282383) (lf 138550143057966) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276715) (lf 1022424879901212728) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 1153018272770555942) (lf 843875) (lf 843875)) (lf 3277113))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 9371927876426256826426) (lf 12416524453) (lf 12416524453)) (node (lf 663625) (lf 936825694481678348) (lf 663625) (lf 663625)) (node (lf 1958119) (lf 1153040265822011472) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 1106040) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 117661972168790) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 1153009475603660822) (lf 14430150867) (lf 14430150867)) (lf 1040507)) (node (node (lf 466969) (lf 10604183652) (lf 466969) (lf 466969)) (node (lf 34638441930775) (lf 846761398985261082) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357895706) (lf 792721501656055840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178773)) (node (node (lf 1297089471455625232) (lf 112162266251316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 1130517868430622782) (lf 12685107381) (lf 12685107381)) (node (lf 1071983720075411622) (lf 1153022671488221232) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342661))) (node (node (node (lf 598033) (lf 3506559) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 1736804) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 6125039686479826386958) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 9731956877) (lf 1135024762902249558) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 8486511197877514797142) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154714497220) (lf 7674674279463350894614) (lf 134154714497220) (lf 134154714497220)) (lf 1153060609606975724)) (node (node (lf 1270064576834265106) (lf 117659287601196) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 135801968320663) (lf 1130517866417356832) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 882793494069411872) (lf 69825498701911) (lf 69825498701911)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 1008905280094470196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 15234482268) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282196226605658472488) (lf 1153029268558086192) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3227993))) (node (node (node (lf 1006739467) (lf 963865986829303854) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 126458467762266) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 7969786151448175050766) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1728691)) (node (node (lf 12013723795) (lf 11544018988) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 138001326563388) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 7231844337501482516506) (lf 135804116066455) (lf 135804116066455)) (lf 1153061709118554302)) (node (node (lf 8043618172539877081226) (lf 98967723868206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511308765289616048152) (lf 1022424878693253158) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12986944728738600517712) (lf 6789194542823244169252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440941)) (node (node (lf 1368103) (lf 12214730806) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 6493947545257412608012) (lf 14161584323) (lf 14161584323)) (node (lf 1941707) (lf 7674737348549831868472) (lf 1941707) (lf 1941707)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 12483067962) (lf 3825541159) (lf 3825541159)) (node (lf 15503777987) (lf 792710506405560332) (lf 15503777987) (lf 15503777987)) (node (lf 8389500973) (lf 891817185998585918) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611021453) (lf 14630838362) (lf 11611021453) (lf 11611021453)) (node (lf 26941189349415) (lf 16912449648) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 6789095455934860443670) (lf 62128917192721) (lf 62128917192721)) (lf 7986798679)) (node (node (lf 118209782210711) (lf 14228373616) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447603) (lf 1022401787874983958) (lf 103916265447603) (lf 103916265447603)) (node (lf 123159866687640) (lf 7674584212968361459744) (lf 123159866687640) (lf 123159866687640)) (lf 3178765)) (node (node (lf 105014031999119) (lf 8043744282121173909550) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029082) (lf 101161714303032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 7969849215037097885734) (lf 1859779) (lf 1859779)) (lf 3440955))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 14228750412) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 140746884366348) (lf 6107521091) (lf 6107521091)) (node (lf 1958063) (lf 118753564786776) (lf 1958063) (lf 1958063))) (node (node (lf 6420178585566483398790) (lf 119860995596378) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 119860995489882) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 738672808435154966) (lf 14698602707) (lf 14698602707)) (lf 2089211)) (node (node (lf 5973155865) (lf 783720900679024684) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 124804905287706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 137453652033690) (lf 7969822190140798730272) (lf 137453652033690) (lf 137453652033690)) (lf 3293461)) (node (node (lf 123705863954577) (lf 123157382692916) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980091067) (lf 124807723843652) (lf 16980091067) (lf 16980091067)) (node (lf 8121016421) (lf 7674692308155511570480) (lf 8121016421) (lf 8121016421)) (lf 3260743))) (node (node (node (lf 9740205152083657228294) (lf 1294469) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 26941055131661) (lf 16913170556) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 7674566188674247294990) (lf 51132458639373) (lf 51132458639373)) (lf 2007267)) (node (node (lf 10805715085) (lf 119855828041818) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 9372081016405773746266) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 1153024868766679062) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 12550660251) (lf 126455380754476) (lf 12550660251) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 87967574769696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576329145255452758) (lf 891800693324169248) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3293473)) (node (node (lf 10773348923201055662114) (lf 1144013269855240244) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105015642808479) (lf 17181925470) (lf 105015642808479) (lf 105015642808479)) (node (lf 892971) (lf 936845485690978352) (lf 892971) (lf 892971)) (lf 3359067))) (node (node (node (lf 10403029131) (lf 116560312565767) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 139652607492186) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730823) (lf 1153022669206519822) (lf 16040730823) (lf 16040730823)) (lf 8121131109)) (node (node (lf 945853788618670227) (lf 12483543098) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282405043) (lf 1022413881831981068) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1153011674895384602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249059068)) (node (node (lf 12684894349) (lf 102266258800686) (lf 12684894349) (lf 12684894349)) (node (lf 101717040857240) (lf 124805710577702) (lf 101717040857240) (lf 101717040857240)) (node (lf 12986944728738332016672) (lf 792723700545093668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457327)) (node (node (lf 88859811120682653817520134) (lf 963870383869182006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 6789122472035066576908) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 936849883871707192) (lf 1958091) (lf 1958091)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 100063075139638) (lf 127005338427555) (lf 127005338427555)) (node (lf 112163408068740) (lf 6493992581253686394892) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056363) (lf 140749837156408) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 1135007170716205110) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 130855844004038) (lf 7969930266636251168782) (lf 130855844004038) (lf 130855844004038)) (lf 16980549845)) (node (node (lf 1237015) (lf 15033679968) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1022425976460066828) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 7969786158045244817434) (lf 66526963769431) (lf 66526963769431)) (lf 3162371)) (node (node (lf 12617728140) (lf 117659421818926) (lf 12617728140) (lf 12617728140)) (node (lf 34638710399003) (lf 1130506872374657072) (lf 34638710399003) (lf 34638710399003)) (node (lf 140752589619408) (lf 7674728330355460833316) (lf 140752589619408) (lf 140752589619408)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 139650460008506) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 828739303424589836) (lf 5436416071) (lf 5436416071)) (node (lf 138554371571884) (lf 936857580318883910) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1215980696489771014) (lf 1106020) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34637904994319) (lf 981901280690257996) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 6493974572352735019030) (lf 15101206673) (lf 15101206673)) (lf 17114783927)) (node (node (lf 7896026205551422750854) (lf 1008926173902405722) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 1022431474689376278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 1153012774809681952) (lf 51133398278171) (lf 51133398278171)) (lf 3326221)) (node (node (lf 855771900802154638) (lf 1008901981559586862) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064504365) (lf 891816086956720188) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 6936804530807277813808) (lf 1892455) (lf 1892455)) (lf 3309885))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 13691125836) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 6789077437138304417806) (lf 13758980235) (lf 13758980235)) (lf 958563)) (node (node (lf 5435957263) (lf 14228062215) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 126458065109092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8043744303020015894674) (lf 7674638250666331865110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020088513050675347548)) (node (node (lf 14563942553) (lf 810742497637990444) (lf 14563942553) (lf 14563942553)) (node (lf 135802505339063) (lf 1022418281220735008) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057755) (lf 7969840204539308245024) (lf 68725987057755) (lf 68725987057755)) (lf 3277079)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 124807858077766) (lf 1564735) (lf 1564735)) (node (lf 7584129097) (lf 7969849220534656024624) (lf 7584129097) (lf 7584129097)) (lf 3211601))) (node (node (node (lf 1253509) (lf 10604306544) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 738668410522861582) (lf 130306155323589) (lf 130306155323589)) (lf 2023635)) (node (node (lf 14027202705) (lf 139646903238756) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 1144037459111051360) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151126) (lf 936831192039817238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457101795695841518534718)) (node (node (lf 14698111115) (lf 8265060173910305767468) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 1022418281489170468) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690018385) (lf 1153035864554209312) (lf 53332690018385) (lf 53332690018385)) (lf 3309861)) (node (node (lf 99517413499043) (lf 112162400469046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298398) (lf 1152999579327774732) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 811083) (lf 1153040263674527792) (lf 811083) (lf 811083)) (lf 3342685)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1135007169977974838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 6494001588452941152268) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 7969930291925018607676) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 13691314252) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 983140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855843971214) (lf 1153040261392826382) (lf 130855843971214) (lf 130855843971214)) (lf 2023543)) (node (node (lf 10256777044238889312262) (lf 16912728188) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 6863008549520194945170) (lf 1022405085873045518) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987383320) (lf 1153024869035114522) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3383707)) (node (node (lf 105014166282395) (lf 126455514972206) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 140754334122032) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214162190496) (lf 6936768496512700645414) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8265105217603160948794) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 855760901188861964) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 140750776680518) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938927759) (lf 1106032) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 1008918474234003532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151171) (lf 7674566193072293806102) (lf 5839151171) (lf 5839151171)) (lf 8120901689)) (node (node (lf 3825410071) (lf 1135030262003892320) (lf 3825410071) (lf 3825410071)) (node (lf 1098981675520925860) (lf 140754333909014) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033349713947) (lf 7305703374689027883040) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 1297089471455625232) (lf 8486322028001467220020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 103360737558588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 135805189808295) (lf 7969822198936891752496) (lf 135805189808295) (lf 135805189808295)) (lf 3195205))) (node (node (node (lf 598023) (lf 3408255) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 14363033686) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 6493947546356924235790) (lf 14698504387) (lf 14698504387)) (lf 974931)) (node (node (lf 3288604689) (lf 1008923973335646294) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1135033564162654310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118761551708356) (lf 1153018271696814102) (lf 118761551708356) (lf 118761551708356)) (lf 114852565098911132447113276)) (node (node (lf 50031738707979) (lf 102266124582956) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015642841239) (lf 1022424878290599968) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567320846489067596) (lf 855771896305139744) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3195163)) (node (node (lf 11476983971) (lf 8486484157588052852788) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 138002668699728) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098281) (lf 7305793455477668479024) (lf 8121098281) (lf 8121098281)) (lf 3490135))) (node (node (node (lf 1384601) (lf 819750798753185838) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 139652339056726) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 6789194530728616263694) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056371)) (node (node (lf 221203) (lf 139646903238768) (lf 221203) (lf 221203)) (node (lf 97318323159184) (lf 138546787582052) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311441649815) (lf 140747555438614) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118619886)) (node (node (lf 102815008776331) (lf 94565517000748) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511025036863824265240) (lf 140754334023716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800609) (lf 87967239208992) (lf 53332555800609) (lf 53332555800609)) (lf 3309863)) (node (node (lf 810740302977712260) (lf 123157516910646) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4765294659) (lf 6789077436038792790028) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 7674692312553558081592) (lf 1958125) (lf 1958125)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858438) (lf 7305703363693911605260) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389501029) (lf 1153040264479834172) (lf 8389501029) (lf 8389501029))) (node (node (lf 1207006484530069517) (lf 14362402902) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8707709974640019669132) (lf 15436021862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 5903651740395191353366) (lf 62128917192781) (lf 62128917192781)) (lf 8523800679)) (node (node (lf 100615985488019) (lf 1008918477321011276) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639461) (lf 124804099981326) (lf 3825639461) (lf 3825639461)) (node (lf 123159866687700) (lf 6493992592248802672672) (lf 123159866687700) (lf 123159866687700)) (lf 3260681)) (node (node (lf 87421577519247) (lf 139649654702126) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 1130517868027969592) (lf 105015911276699) (lf 105015911276699)) (node (lf 811075) (lf 7674674288259443916838) (lf 811075) (lf 811075)) (lf 3309881))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 1008908578629353530) (lf 12416589993) (lf 12416589993)) (node (lf 729161) (lf 1153035863212032012) (lf 729161) (lf 729161)) (node (lf 16040911023) (lf 114355518275664) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 16912449543) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155303) (lf 1135024768069632086) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698586323) (lf 6789140491931134230550) (lf 14698586323) (lf 14698586323)) (lf 1007707)) (node (node (lf 729113) (lf 126454441377894) (lf 729113) (lf 729113)) (node (lf 31339772698647) (lf 1022424877887946778) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584816600607743361050) (lf 1153018272367902752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 10805829785) (lf 14228553780) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021045) (lf 1022425980218163268) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108012517094375590) (lf 7010609521500759752752) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162439))) (node (node (node (lf 335897) (lf 3539327) (lf 335897) (lf 335897)) (node (lf 6862972516324592599178) (lf 15436775526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 6493974567954688507918) (lf 51132727140421) (lf 51132727140421)) (lf 679987)) (node (node (lf 10805715087) (lf 1008926172358901850) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688745) (lf 9371954915616207143002) (lf 62125695688745) (lf 62125695688745)) (node (lf 134154915848388) (lf 828744800982728726) (lf 134154915848388) (lf 134154915848388)) (lf 1153060609606975676)) (node (node (lf 1270064576834265098) (lf 119858310889516) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7010591510958326464662) (lf 1022435873407041568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 882793494203629600) (lf 69825364451415) (lf 69825364451415)) (lf 3211553)) (node (node (lf 1351717) (lf 98963563511860) (lf 1351717) (lf 1351717)) (node (lf 105015911243935) (lf 16845095004) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 7674737344151785357360) (lf 909421) (lf 909421)) (lf 3277145))) (node (node (node (lf 1812045835) (lf 1135002772669693998) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 14630649946) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 792711605917188110) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 12080889908) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 124807724097604) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 7674566195271317061658) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1148555360443678910)) (node (node (lf 10805797005) (lf 100067235512366) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974313) (lf 1022425978204897318) (lf 101717107974313) (lf 101717107974313)) (node (lf 106389051217826615441096736) (lf 6936768495413189017636) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3457325)) (node (node (lf 56628540203047) (lf 12214796342) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 7674539165976971395084) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 1153030368606601272) (lf 1941675) (lf 1941675)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 335911) (lf 126456320278586) (lf 335911) (lf 335911)) (node (lf 127008023044291) (lf 792710506539778060) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 1153035866567475262) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758505101) (lf 15033475168) (lf 13758505101) (lf 13758505101)) (node (lf 26941189349391) (lf 17046683760) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396644407632368042000) (lf 7674539171474529533974) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798647)) (node (node (lf 6715326495144419672198) (lf 138552693473404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 1022405086409916438) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866671256) (lf 1153011675298037792) (lf 123159866671256) (lf 123159866671256)) (lf 3195149)) (node (node (lf 7010483411371519295630) (lf 963865985822670894) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150619963546) (lf 140754334187576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 1153035864956862502) (lf 1859747) (lf 1859747)) (lf 3473723))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 5903633721598635327502) (lf 6107521035) (lf 6107521035)) (node (lf 7584210993) (lf 140751984623704) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187857) (lf 123159530479712) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 1135026967092887642) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 7305658333195195957270) (lf 14430134467) (lf 14430134467)) (lf 2056411)) (node (node (lf 10805780631) (lf 783720901215895596) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 140754333941786) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 137453651968154) (lf 828750298540867616) (lf 137453651968154) (lf 137453651968154)) (lf 3326229)) (node (node (lf 15100813465) (lf 12080414772) (lf 15100813465) (lf 15100813465)) (node (lf 12685058221) (lf 124807723860036) (lf 12685058221) (lf 12685058221)) (node (lf 8121098343) (lf 7969840213335401267248) (lf 8121098343) (lf 8121098343)) (lf 3293511))) (node (node (node (lf 1187975) (lf 1294471) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 17047388286) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 7969714093854136991758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007251)) (node (node (lf 11879456909) (lf 119855828107354) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1035951066443448416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 855766398747000854) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 14698143899) (lf 11543642156) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 124805307940896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1153030366995988512) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 10773348927599102173218) (lf 102266795671606) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 140200551833775) (lf 5534662810227242549260) (lf 140200551833775) (lf 140200551833775)) (node (lf 909411) (lf 936845485825196080) (lf 909411) (lf 909411)) (lf 3391835))) (node (node (node (lf 11476770955) (lf 98962757812231) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 15033204832) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027382927) (lf 1153024868229808142) (lf 14027382927) (lf 14027382927)) (lf 8121131061)) (node (node (lf 18522243090) (lf 1008908581716361274) (lf 18522243090) (lf 18522243090)) (node (lf 12550840499) (lf 792710508485935116) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 6494001596149522546714) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304291885280)) (node (node (lf 103364831690892) (lf 8043618181331607306286) (lf 103364831690892) (lf 103364831690892)) (node (lf 833265998702641304) (lf 140754334040102) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345441489) (lf 1153018272636338212) (lf 141302345441489) (lf 141302345441489)) (lf 3211569)) (node (node (lf 88859811120685952419553286) (lf 8265123229802647207990) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1459208065542299714) (lf 7010483400919983849484) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1958059) (lf 1153035866164822072) (lf 1958059) (lf 1958059)) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 100063612010550) (lf 127005875298467) (lf 127005875298467)) (node (lf 116561454579844) (lf 7674584201973245181964) (lf 116561454579844) (lf 116561454579844)) (node (lf 1663147) (lf 1153025970828460092) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 12482723847) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 139653010145376) (lf 130304812884133) (lf 130304812884133)) (node (lf 114362766901390) (lf 936826793993306126) (lf 114362766901390) (lf 114362766901390)) (lf 16980549813)) (node (node (lf 10256632912558071889926) (lf 1294436) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 124803965747212) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 792718202986954778) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 12617777292) (lf 119858445107246) (lf 12617777292) (lf 12617777292)) (node (lf 94905178124558541550665770) (lf 1022424879364341808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709555343520) (lf 7969930278730879074340) (lf 123709555343520) (lf 123709555343520)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 401449) (lf 116560715776058) (lf 401449) (lf 401449)) (node (lf 5973286983) (lf 1153022669072302092) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 936857580453101638) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 15436144742) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1008922878454530124) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329734800) (lf 6789122477532624715798) (lf 123159329734800) (lf 123159329734800)) (lf 16577781975)) (node (node (lf 1253401) (lf 119857371545690) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925874) (lf 1130517865746268182) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398212635) (lf 6789194540624220913696) (lf 51133398212635) (lf 51133398212635)) (lf 3162383)) (node (node (lf 855771350710796430) (lf 9371954891426951331886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860085) (lf 936852083230507068) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 7231952435987167510576) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 139271) (lf 3539325) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 13691191372) (lf 12550774955) (lf 12550774955)) (node (lf 1663171) (lf 7674521152677973508110) (lf 1663171) (lf 1663171)) (lf 958547)) (node (node (lf 2214731789) (lf 138552693194759) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 14228062308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 7969786155846221561878) (lf 119311307530437) (lf 119311307530437)) (lf 14020088513050675347516)) (node (node (lf 14564139161) (lf 8486313016404165951532) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 846764697520144416) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 846764697050382368) (lf 68725718605901) (lf 68725718605901)) (lf 3293463)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 124808529150032) (lf 34638576148527) (lf 34638576148527)) (node (lf 7584129065) (lf 855780692398161968) (lf 7584129065) (lf 7584129065)) (lf 3244369))) (node (node (node (lf 1384581) (lf 10604306552) (lf 1384581) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 14362214486) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 1153011674090078222) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 126451354222599) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318457409704) (lf 126451354222692) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038389123694614) (lf 1153035863883120662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304358953199)) (node (node (lf 14698373275) (lf 918828889500385324) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 846766896543399972) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690018337) (lf 972865486616985632) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 99517413531813) (lf 14228570166) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196232862) (lf 5903633720499123699724) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811051) (lf 96763332231216) (lf 811051) (lf 811051)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 9372080996614564446262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027664485213765386246) (lf 6789194529629104635916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389533805) (lf 936852082760745020) (lf 8389533805) (lf 8389533805))) (node (node (lf 1206988890464952330) (lf 1736837) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488486564) (lf 16912449636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855441318030) (lf 78071634558990) (lf 130855441318030) (lf 130855441318030)) (lf 8523817079)) (node (node (lf 10256777044238822162438) (lf 17046945918) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482805) (lf 846754801915494414) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1153030366593335322) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 88521357582479) (lf 11677859886) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559987) (lf 846777891659677752) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214162190496) (lf 792724800056721446) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 9371909862027747311674) (lf 12416524455) (lf 12416524455)) (node (lf 598085) (lf 1153030365653811212) (lf 598085) (lf 598085)) (node (lf 8523735087) (lf 972891874896052304) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671497359) (lf 1089656) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122137102) (lf 1135019264605716556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107586627) (lf 7969714098252183502870) (lf 6107586627) (lf 6107586627)) (lf 13872496543863466033208)) (node (node (lf 5972893719) (lf 1144037461258649696) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 1022405086678351898) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 7674638256163890004000) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293455)) (node (node (lf 158336117121048) (lf 819754096281436212) (lf 158336117121048) (lf 158336117121048)) (node (lf 1423205656064114732) (lf 140754334220348) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1108016365720846534) (lf 828759094633889840) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227973))) (node (node (node (lf 204817) (lf 3441023) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 14631469146) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 7674539167076483022862) (lf 14698504331) (lf 14698504331)) (lf 974899)) (node (node (lf 5436088337) (lf 117656804786262) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 138552693194872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154915848402) (lf 6936804516513626652694) (lf 134154915848402) (lf 134154915848402)) (lf 141304224653501)) (node (node (lf 1270046982567772170) (lf 112161729380396) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 100617327796375) (lf 1022425977802244128) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 7305793446681575456800) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 12013854883) (lf 981883682330198068) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 140754334384208) (lf 105015911309487) (lf 105015911309487)) (node (lf 13282160192310947151912) (lf 7674728336952530599984) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3178841))) (node (node (node (lf 756688309946728580) (lf 11677319175) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 103915728511147) (lf 123159932829786) (lf 103915728511147) (lf 103915728511147)) (node (lf 936861435992506508) (lf 6936768483318561112078) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795)) (node (node (lf 1812127763) (lf 138547525812344) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1135033558257041510) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 140747555454998) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099734106302)) (node (node (lf 120407194820747) (lf 1035922479812231212) (lf 120407194820747) (lf 120407194820747)) (node (lf 94300641405253634983526424) (lf 1022413883576811558) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555735073) (lf 140748226527264) (lf 53332555735073) (lf 53332555735073)) (lf 3326247)) (node (node (lf 810742502000967812) (lf 12214632502) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13356277955) (lf 7674521151578461880332) (lf 13356277955) (lf 13356277955)) (node (lf 1941731) (lf 1153024871048380472) (lf 1941731) (lf 1941731)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 119859250413626) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504384708614) (lf 7674638245168773726220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693613) (lf 140750105575484) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988683) (lf 14630821978) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 139653412798566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 6051225692985136201750) (lf 62127843418129) (lf 62127843418129)) (lf 8523800663)) (node (node (lf 118208171532435) (lf 1135019266887614540) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074917) (lf 140752723230734) (lf 4094074917) (lf 4094074917)) (node (lf 1008925627905638552) (lf 6789140497428692369440) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293449)) (node (node (lf 105014032031895) (lf 963886880167477294) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911211163) (lf 101161714286648) (lf 105015911211163) (lf 105015911211163)) (node (lf 811043) (lf 1153022670817132582) (lf 811043) (lf 811043)) (lf 3359035))) (node (node (node (lf 122887) (lf 3187075) (lf 122887) (lf 122887)) (node (lf 828759099802173604) (lf 9371954898024021098554) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663051) (lf 1153040261258608652) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 140751447752784) (lf 2089199) (lf 2089199))) (node (node (lf 11745222795) (lf 16912539772) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 1008926177526284378) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916739) (lf 6936714444521079078934) (lf 14295916739) (lf 14295916739)) (lf 1007675)) (node (node (lf 3825475609) (lf 1144052854421438588) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 1022431474957811738) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 6936804522011184791584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227925)) (node (node (lf 10805829777) (lf 117659824472116) (lf 10805829777) (lf 10805829777)) (node (lf 12685107373) (lf 1022431477776384068) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 7231970450385677025328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591))) (node (node (node (lf 598041) (lf 14228168711) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1736816) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 6789122473134578204686) (lf 44535388872717) (lf 44535388872717)) (lf 111830139851395718072385586)) (node (node (lf 11879456911) (lf 1035947770123173978) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688721) (lf 1135026961187111002) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1153022669743390742) (lf 1761367) (lf 1761367)) (lf 1153060609606910140)) (node (node (lf 10671579283) (lf 123156845821996) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 124805307924512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312652513886294) (lf 1153029267484344352) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3244321)) (node (node (lf 55528894341157) (lf 1035926877858742324) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 17180680284) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 1153030368069730352) (lf 893027) (lf 893027)) (lf 3293529))) (node (node (node (lf 1812062219) (lf 12080021511) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 14630715482) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415751) (lf 1153018271159943182) (lf 14027415751) (lf 14027415751)) (lf 2007157)) (node (node (lf 12013756563) (lf 12215107638) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 1022405085738827788) (lf 3959840803) (lf 3959840803)) (node (lf 972895731106496662) (lf 1153009475872096282) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304359002337)) (node (node (lf 12684894363) (lf 8043600166933097791534) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 1022431475763118118) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738600517664) (lf 7305703376888051138596) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359023)) (node (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161633475) (lf 6051252709085342334988) (lf 14161633475) (lf 14161633475)) (node (lf 1958115) (lf 7969930289725995352120) (lf 1958115) (lf 1958115)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 12483166266) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 1153018271025725452) (lf 15503909063) (lf 15503909063)) (node (lf 16980484301) (lf 1153040264614051902) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758734477) (lf 15033171975) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994343) (lf 16912449656) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1153006177068728342) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7986667575)) (node (node (lf 7895918115861830975622) (lf 981902377114878038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1022413882503069718) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 6494001599448057430048) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 720663361889681550) (lf 8265123225404600696878) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224218816401005428890) (lf 855787289937690684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7852564517) (lf 91265774092326) (lf 7852564517) (lf 7852564517)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 119860458373196) (lf 3959808043) (lf 3959808043)) (node (lf 1679563) (lf 6051207674188580175886) (lf 1679563) (lf 1679563)) (node (lf 7583965233) (lf 140751984640088) (lf 7583965233) (lf 7583965233))) (node (node (lf 1140973581) (lf 14227898375) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904807) (lf 123159530209376) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 6789194535126662774806) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 12416393367) (lf 6715425585324827770924) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 1022407286104293408) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 1153022670414479392) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 15100813457) (lf 126455917625396) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 140752723673156) (lf 16980091061) (lf 16980091061)) (node (lf 7584145481) (lf 846773493143404592) (lf 7584145481) (lf 7584145481)) (lf 3342663))) (node (node (node (lf 1253511) (lf 117658348478550) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 119861129461846) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 720654011879129102) (lf 114912724082885) (lf 114912724082885)) (lf 2007219)) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 123152819322976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 7674728322658879438870) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086)) (node (node (lf 12550627475) (lf 11543707692) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 137999447474208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051161) (lf 7969930276531855818784) (lf 53332690051161) (lf 53332690051161)) (lf 3195173)) (node (node (lf 10773348927599370608674) (lf 8043618185729653817398) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140200551833759) (lf 5903597691702104670220) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007727) (lf 1153035865627951152) (lf 1007727) (lf 1007727)) (lf 3440987))) (node (node (node (lf 13624254603) (lf 98964099989511) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 126458870415456) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730767) (lf 855762000700489742) (lf 16040730767) (lf 16040730767)) (lf 8389566565)) (node (node (lf 151736094490642) (lf 1736862) (lf 151736094490642) (lf 151736094490642)) (node (lf 12148170915) (lf 1130500272888872972) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 6789194537325686030362) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304291885280)) (node (node (lf 10738679948) (lf 8264979110216524578862) (lf 10738679948) (lf 10738679948)) (node (lf 101717040758936) (lf 1022418282294476848) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622460577) (lf 7674674287159932289060) (lf 123709622460577) (lf 123709622460577)) (lf 3244337)) (node (node (lf 100617059377319) (lf 9371927874227233570870) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512800755778) (lf 7674566187574735667212) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1859787) (lf 1153040264211398712) (lf 1859787) (lf 1859787)) (lf 3457381))))) (node (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 1035927977907241014) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 738667311011233804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023323630321834) (lf 1153029269363392572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 12483354682) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 15435874404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074081079438) (lf 936826794127523854) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443416757)) (node (node (lf 10256777027746147745798) (lf 1294448) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 124803965763596) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 1153018271965249562) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3416479)) (node (node (lf 88521357615255) (lf 123156980039726) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550600218) (lf 1022425978875985968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589619360) (lf 1153035864822644772) (lf 140752589619360) (lf 140752589619360)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 466985) (lf 1144030866067931194) (lf 466985) (lf 466985)) (node (lf 598087) (lf 7674692288364302270476) (lf 598087) (lf 598087)) (node (lf 7584210991) (lf 1153035867104346182) (lf 7584210991) (lf 7584210991))) (node (node (lf 1215997189231337478) (lf 1089648) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 91276186993368266130636814) (lf 116561923735628) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 6936696430122569564182) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 204823) (lf 1135026963469008986) (lf 204823) (lf 204823)) (node (lf 1098979476296319140) (lf 124804636835862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909905947) (lf 6936768493214165762080) (lf 52232909905947) (lf 52232909905947)) (lf 3211535)) (node (node (lf 1318945) (lf 1035923579323858990) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 972880880249536572) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563297027211302) (lf 7305739412282139934768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 204807) (lf 3359103) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 1794251) (lf 675618015605342222) (lf 1794251) (lf 1794251)) (lf 958515)) (node (node (lf 3288473613) (lf 138552693284988) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 126458065191014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771141) (lf 792716003963699222) (lf 134704738771141) (lf 134704738771141)) (lf 14020088513050675216444)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 1022420480244023328) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057741) (lf 1153024869437767712) (lf 68725987057741) (lf 68725987057741)) (lf 3326231)) (node (node (lf 11476967587) (lf 116560313057332) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 138002668683344) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120999977) (lf 855780692532379696) (lf 8120999977) (lf 8120999977)) (lf 3260753))) (node (node (node (lf 1253521) (lf 11543830572) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 14362280022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 6936723447322287325198) (lf 130306155323533) (lf 130306155323533)) (lf 2056419)) (node (node (lf 1204243) (lf 126451891093511) (lf 1204243) (lf 1204243)) (node (lf 97318457409680) (lf 126451891093604) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748119) (lf 1153040261929697302) (lf 119311441748119) (lf 119311441748119)) (lf 141304358953151)) (node (node (lf 102815008776339) (lf 918828890037256236) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119913) (lf 1022420480512458788) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332689952801) (lf 972865486751203360) (lf 53332689952801) (lf 53332689952801)) (lf 3211559)) (node (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019320927797406) (lf 6051207673089068548108) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 614443) (lf 140749300269104) (lf 614443) (lf 614443)) (lf 3244383)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 112162668904506) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12027736542807803314182) (lf 6936768482219049484300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194637) (lf 1153035866433257532) (lf 7584194637) (lf 7584194637))) (node (node (lf 1207006482650996746) (lf 1736839) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8707655931444491223180) (lf 17046683748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 140747018567694) (lf 1712209) (lf 1712209)) (lf 8121147479)) (node (node (lf 100615985504407) (lf 116561924046924) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286629) (lf 1022424877082640398) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441764505) (lf 1153035864151556122) (lf 119311441764505) (lf 119311441764505)) (lf 3211529)) (node (node (lf 105014166282391) (lf 11677925422) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559963) (lf 1022420481854636088) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 792724800190939174) (lf 827491) (lf 827491)) (lf 3227961))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 8265123232001670463546) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 7969930265536739541004) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 972891875030270032) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 983047) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155307) (lf 1135019264605880396) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586579) (lf 720658409925640214) (lf 6107586579) (lf 6107586579)) (lf 1024123)) (node (node (lf 270361) (lf 126454441230436) (lf 270361) (lf 270361)) (node (lf 34638441930791) (lf 1022413882771505178) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357961242) (lf 792721501521838112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326223)) (node (node (lf 158336117121040) (lf 102266661453876) (lf 158336117121040) (lf 158336117121040)) (node (lf 103916399665325) (lf 1022424880303865918) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 828759094768107568) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260741))) (node (node (node (lf 335889) (lf 3473791) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 15034122336) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1153006176531857422) (lf 1679437) (lf 1679437)) (lf 811091)) (node (node (lf 5436219409) (lf 117656804851798) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 981902374027870294) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 7231952421693516349462) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139104664527037)) (node (node (lf 1270064574753816586) (lf 14228488236) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015642742935) (lf 1022431475360464928) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 7674728328156437577760) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 12013887651) (lf 8486511179185817124916) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309471) (lf 140754334449752) (lf 105015911309471) (lf 105015911309471)) (node (lf 13282196221107966115880) (lf 882802290162434096) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3211609))) (node (node (node (lf 1138699) (lf 11678048302) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 14630551642) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697804) (lf 7674638246268285353998) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859763)) (node (node (lf 10403111059) (lf 139646433427463) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1144052852273938552) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 6493974574551758274586) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619838)) (node (node (lf 120409073901723) (lf 1035922480349102124) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289750265880) (lf 846767996055027750) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287299617) (lf 140748226543648) (lf 53332287299617) (lf 53332287299617)) (lf 3375405)) (node (node (lf 810742502202318980) (lf 126456051843126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13624713411) (lf 1153003977374351372) (lf 13624713411) (lf 13624713411)) (node (lf 2056429) (lf 7674728341350577111096) (lf 2056429) (lf 2056429)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 123157785346106) (lf 3288670247) (lf 3288670247)) (node (lf 14430036163) (lf 7969786150348663422988) (lf 14430036163) (lf 14430036163)) (node (lf 8389501005) (lf 140750105591868) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 14630469639) (lf 13758472331) (lf 13758472331)) (node (lf 1433647) (lf 983152) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 6493947550754970746902) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631)) (node (node (lf 118209782145171) (lf 119860995801178) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 140754333843470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311374647448) (lf 6936714450018637217824) (lf 119311374647448) (lf 119311374647448)) (lf 3326217)) (node (node (lf 105014032031887) (lf 116559910469678) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029098) (lf 124806918537272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1153024869840420902) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1144016568390189114) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 76972122931212) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 140751447769168) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 17046757502) (lf 11745353871) (lf 11745353871)) (node (lf 105015240155279) (lf 119860995424346) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 7674584207470803320854) (lf 14295916691) (lf 14295916691)) (lf 2072827)) (node (node (lf 5972959257) (lf 95669054717996) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 124804905271322) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453652033738) (lf 7674674284960909033504) (lf 137453652033738) (lf 137453652033738)) (lf 3277077)) (node (node (lf 15100813471) (lf 119858847760436) (lf 15100813471) (lf 15100813471)) (node (lf 139100906021037) (lf 1022435875822960708) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584145509) (lf 7305757426680649449520) (lf 7584145509) (lf 7584145509)) (lf 3227975))) (node (node (node (lf 598057) (lf 95668115922990) (lf 598057) (lf 598057)) (node (lf 26941055131685) (lf 1736824) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140365) (lf 7231844330904412749838) (lf 51132727140365) (lf 51132727140365)) (lf 2023669)) (node (node (lf 14026940559) (lf 119855693824090) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672361) (lf 1135026961187274842) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106587159) (lf 7674692293861860409366) (lf 48934106587159) (lf 48934106587159)) (lf 1139548161054703804)) (node (node (lf 10671579275) (lf 11543543852) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925142) (lf 137999447457824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576329145255452762) (lf 7674737335355692335136) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3277089)) (node (node (lf 10773132750418941878306) (lf 9298194940028278063156) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 140200551866527) (lf 17181925468) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 7969930285327948841008) (lf 893003) (lf 893003)) (lf 3342681))) (node (node (node (lf 9597722763) (lf 12080701492) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 138553095848026) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415695) (lf 7674674275065304383502) (lf 14027415695) (lf 14027415695)) (lf 8389599349)) (node (node (lf 14161240211) (lf 1008906382693105718) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 792710506875322380) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 6493992588950267789338) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304291885280)) (node (node (lf 12684845197) (lf 8264961095818015064110) (lf 12684845197) (lf 12684845197)) (node (lf 101717040857256) (lf 1130517866820010022) (lf 101717040857256) (lf 101717040857256)) (node (lf 12986944728738600452128) (lf 7674638258362913259556) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408175)) (node (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 6493974566855176880140) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 936849883737489464) (lf 2056431) (lf 2056431)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 12483231802) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575395639430) (lf 7674674273965792755724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 104459913625662) (lf 16980484269) (lf 16980484269))) (node (node (lf 7527046280383705464964) (lf 15033491552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 17046683768) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 6051252714582900473878) (lf 15101206733) (lf 15101206733)) (lf 17114783975)) (node (node (lf 7896026202252887867526) (lf 1008923974879150166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 846759199962005526) (lf 134702591025317) (lf 134702591025317)) (node (lf 52233044189259) (lf 6789149504627947126816) (lf 52233044189259) (lf 52233044189259)) (lf 3260685)) (node (node (lf 855771900802187414) (lf 981880383795314734) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227823600260169882) (lf 882808887701962812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 140748629180454) (lf 6778560549) (lf 6778560549)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 123158993305676) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 6124994650483552600078) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 17180639324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 14228168816) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 1035951073825439840) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 6936768487716607623190) (lf 14698569923) (lf 14698569923)) (lf 2072701)) (node (node (lf 14563877015) (lf 98967589650476) (lf 14563877015) (lf 14563877015)) (node (lf 101717107957911) (lf 1022408385615937568) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 7231970441589584003104) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211543)) (node (node (lf 1008894837821472912) (lf 12080513076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16980091053) (lf 1022431477910601798) (lf 16980091053) (lf 16980091053)) (node (lf 7584145449) (lf 846773493277622320) (lf 7584145449) (lf 7584145449)) (lf 3457357))) (node (node (node (lf 1384583) (lf 119857371365383) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 123159664394326) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1153009475066789902) (lf 114912724082829) (lf 114912724082829)) (lf 2056439)) (node (node (lf 11879587985) (lf 1135030260460388448) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 1135030259721994336) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641372183) (lf 7674737329858134196246) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902398014)) (node (node (lf 14698111123) (lf 138550008840236) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 140752723378208) (lf 1515577) (lf 1515577)) (node (lf 53332690051153) (lf 936836689597956128) (lf 53332690051153) (lf 53332690051153)) (lf 3227941)) (node (node (lf 10773348927599370633253) (lf 8264979114614571089974) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 140200551768223) (lf 6493893502061884063756) (lf 140200551768223) (lf 140200551768223)) (node (lf 909387) (lf 972874282710007856) (lf 909387) (lf 909387)) (lf 3473755))) (node (node (node (lf 10403045515) (lf 12214919222) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 15033303136) (lf 130304812916909) (lf 130304812916909)) (node (lf 13624729743) (lf 1153029266276384782) (lf 13624729743) (lf 13624729743)) (lf 8389566517)) (node (node (lf 18522472466) (lf 14362591318) (lf 18522472466) (lf 18522472466)) (node (lf 12148170899) (lf 846753702403866636) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 6936768489915630878746) (lf 1777753) (lf 1777753)) (lf 17249059040)) (node (node (lf 12617777306) (lf 112161863598126) (lf 12617777306) (lf 12617777306)) (node (lf 101716906541208) (lf 846773493613166640) (lf 101716906541208) (lf 101716906541208)) (node (lf 141302345441441) (lf 7674692301558441803812) (lf 141302345441441) (lf 141302345441441)) (lf 3260721)) (node (node (lf 127005875314855) (lf 1008906379606097974) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459221259681833026) (lf 7969714092754625363980) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1859755) (lf 101161378742328) (lf 1859755) (lf 1859755)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p30549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc07c8f86897712ec25e802c9f0f17fc2fe80891db53e166c58da3066632fa7c1c18502fe01e404f4f81807a01041634f7f8c2a07541314f7d86020f3c27d4ad98d661ac456c4f7b808613d27bcc449016602227bbc14506e93dd621e84889ee7017c00e81ea9ee300fc020835c8e171abc38548478d5e211a75bc1311d6d3dbe33e86130d8b1abc3624773903e1dca7b6cd81062637b27b5c35f06411b1e35786c69cb708f472d4ebb8952154c29748478d8a3aec42347958aa61b6a385c70b0f293da618586728ffb1ad411e83c507091e1e3fe881f0f0d209641984a710493d9e2178f548eeb21243ba4f559eaa01627b2c0591eaa024a032c06100ca0b8a7b1c81f0ff93d865c58b6b04ba2c22392c035106a1c940514f5f87922ec2388c82b0e2201627aec13d00d93d6e159820a9e7f1f3439ec8350e7920f60a08f3e904720f441186549eb33d644a583a5127d3d661d383a9135d1c4e38980589e8f3d1c3a04f578f9e1cce41b87329eab3d0c3874ac18eaa06c2552c5430a8a2a9255dc0e9020d2aa655d8ac10a822aa238dc13f0235054e0a9871a9ea721343c5c8330f153d463408f4f9066209641286548fa320ac3e84f4d8ea23d2e41a87249e931f447a3c82b0ea93d163e18f43906e1c6a7a0c1431e7f037c0364f3d8086121a79dc0e100d91c4e38980fb102e1cda79cc7290ebf20ac3af4f3781ae01b2725c14500d9134e35b8e4a8997132c32d84d29e6b0fcc1f684c89e67056472ac3b51ca910fe1848307087d3cc635a83c70fe908fe11d823f03ad3afe35b8ebe9e5f037c0df47c990661f22796c4b30a6d3cae31285530d2a2042794c0e300d93c9e3d3879e9d871ad41e38ec2908f211c3ca86dd8d621b7432683849e4b39ec41c45ef8bde17ac1ee8e429e4712a42a6852c9e43038c2524f1f8d2618a436d4f1d8bfa19b429e4f1b880200b278cc23306fd3c5e21e846a9e2b1104259853c9c931af4787839d1c920c1c1848edc9e270ee435e86830dfe1b4a738c6bd0da61b5432e8e708e9320d43a44f118eae3ad675a80589e1f1af4302824f04a2391a3c7c82b0f1d1e4e3f5879289c712a42714f0d8c4a1b6a40ac8150bd13c2e35086ea90771af429c8671073d1c1e383883a9e130c047664ed58d6610dc30b8ed48e171c2c41c86c49e0f1af412583d50c6e1bcc332839e9e0b02dc2444ef182b23bc2781c6bd04960f5431b83970cca1bca77ec6211df93c0627f84cc9dff09141da8efd813a0a423ecc8490fb11b8635886e09df710747224ef98d061b4a735c6bd1cd51fd634b86de8fb71abc423884b0e161c1c41c87db1df11c2638487f49df314c429785d70c8a1b0a77bc0ef02453bd61da82e49de71a0c2664ec78d7a0c047634ef18d7a0c041e783989ddf12d425b802c9ddb1af41eb86f285cf1af40b78e4685cb0b9c03482e489f71aa408c835c89eb13ec33184f49dd718b4358869707961b72774c449088a00b2773c6b10d2618a436e45a78b22169a772c5970c62107435285b49d3710f474d4ee38b2e166c10548119c9e1b6a407c70b101e17a23bbc5e90552204441e87769dc317a441c8849101d1f8638487e09dbf20f43ed4edd889a112c016443f888610fc0164e779cee1f6a400c80110993b6e2cc859b00591efe40f87be9db3213c36d4ed78c3a1b5274dc6211d353b5642587070fb6211c38588390a8a1b0c322852c9da71894768c6b10db93b3e05b824b07a60b22766c6a902320d5a765cebb108d3b2633884fc900320cc400437986f217a2763c3cf072d3b1604e82929d870bcc1c24ec1847a0bcc1c546db8d621b6a75fc6830da13af63ec8ebb909220e23bcc81f0ef13ae6104863304193ade1b780590f223ad640b87129d670c1433980f306ad3ac6019807d08c2027a757c031045207140f5432b86820dd2190c3210cba0caa756c73302a720dc3a9415182a6001c0a84eab818a06a2754c2fb072d3a9e08d86a9023939163538e449d4b08941138d249d4710cc2188d5c9d43165c2d486069d3f07140f44d4d884e10b46a64395857a0e540e582529d3b10c42168d4e9d371af412286069d3318c421e86069d2f002c1fd4d11843608846884287805e0a1c233809e9d2b08941108d129d270104116806c9d23088c1b54e8f80d2016c106802b083d3a36021806c9d1718f46b14e898b2e1ae434f86729d0f05d4194475d906e1d72741c2291d053a160a081be9d0701040e2820c9d030acc020822b041d1ece41a87b29cff06dc2c34e7d8966398635d8e6082db18e4246416982d205b40164e7b90921e5273cc6b105e61a5c1c58e5d0db939de383884a9ceb04640d24e738d620f24316823d0dc239741c34e598b1e1a0430a8e589ce317cc1cb4e6f823213da736c2fb065139ae1cc839b0cba17cc36b4e698e8220ac3944e678d5219ca732ce4d0fdd398e35d84b91cc3111c29b453f8d7614fa72fc67f0c320ea43624e5d90961e5e41e87969cb70bc41c24e5983aa168272bc6b10fb21f6c38587071072212c36185d30db53956122839a8f831c9441a87c09ca70c041f3453f888e12e429f4e518d6218b411c86dd1c9f17a44258379907a20421bbc37900d60dda726c849108d392e34186d69c9314f4338839c9c8f14f425f84c1005939162cb8633040e16d2721c6a30de53906033806b05d5) (ReplayFast.packedGroup 6 0x138634785030a9a1382837c5d31da141b62a68de0a0d71c54416464d8c9a0e12834c0c1017e34b2833c0750145419606680c318a5418e1a08120a0c30d0482fc13d06f941763d28746a0b712ec27b505981f200b282bc7fb109941560e081d6a0a709e40f45051856e0354171504f8d7a0c04733503f860240fa826c13b0241412e31882050b69412607e90478e661cfa80bc24b202d41161108eb4a0871c7c39b504180ce0ba281fc3cd207b092c1cf503b8d1a1b7a81cc20706b940de077811ca06b192c2ef852ca06709141da8396a0631a8c1e886eca05f17ec1cf502d860219ca815c6870ce540a631886a5083a16b2813c5e7071540961d28826a0470904148502184820b2280fc2410c0d40760628092a037075418b50198c2618644b5501787623aa2806c3b12019405673b8530a0271b0c76586dea0231a943394fc5893e10f43188fc48bc7178c29649a78c5a269a807c6a50b5d1a6e2c8869b1e9d403617d8398a0171f6c36f500984a20e6a803c7fb0d59401638a88389e233c440d450038e221ca2800c60505213ffe09f81209ffb08b41074ffb8286146a7fcc68709993fde20184ca9feb12c42664ff38d0e0c927f8c14106f93fbe20084c89fdb019c2524feb85f60c927d4c3b51f513fa609d811a9fcf1ccc3864fe580ce146a7f1c1651c913f862208fc09fbf187c7eec3bf0dad3f6e31c86069fb30d7c3564fd7828614627eac5d907153f4e3f088510dbd3f4642587070d853f3e309867d0d8539ae1dc8e6a9f9b09147544fcb84a23bba7e4c1e305193f1e22085369f8b107424143f187e2101a7e1c69f0c5e1baa7e0c621013a11ba72bce570a5a175c2ef86c31d961b6a3f8c7f10fde1c1c72686c30ba61b6a7dfc7e10a5d3ef676586c49f7707240f34f1b85fa3c6c2684fb98c5e1a7c2d643fd8f6a1eac1fe4ea781de3a9a7dbcedf0a593ed61fd87b100b13ece411884a9f63092c1664faf80fe02e27d6c0ef1f5704f408d4fa9848a0e727d3c3b107393e96387876b03e93e8e16482cb049208327d0c24b072d3e7e3878f9d8f020b7a7cdc49f0b113e6600887269f2f042439e87049f2b17c43684f5b893e10f424148158a8210dc40a4f2b8c6e3c2a791c2f107153af630b86c29cf3185c2a28e791d7a1b0a762c6351e153b062818e3c9d7718743684e798952151421b852c9cdf08bc0f74e5b81de046a25ec4f509e612f408d4e47897214da365c6130d952aee11e838a909318d4375483d8f921382242c5f9090920de1f6841e906b1c0c38248338d623caa041c03d010520c635d8e4690570f1c73c48298d5239ba413c6b51cb5208601b8aba903f01047ad481d846620f240bc6b11d7520563598f22865704f419548138c423b12404c3c51d811fd635887f4870f1ad41c34109806e0422083c037020d043601b810c821700dc0854105806e0412052c0350149028e01a80a2815300d405440a7806a029a0fbc03903ed07e601c81f883eb00e40fa41fb807207ea207c03b081d104601d8410881b00ec206441580761052209c03b08251b7e35886de8e2b212438a47af902e1eba3b0c8170ec11c7e40b871e900f205c404477f902e1dfa395c8170e551f1e40b87c68f73205c3dc47f79056201a3d6c82b0f591da641587688e8320ac3a0473590561cd23dbc82b0f6d1f2e3fb87ca901b207c40a480b903e20723fdc83310611e1641987848fdb20cc3fd47a58f4a1fb23f1c7a50fc51ec63d287b08fd71e9440647d78f4a1f5a3dec7a50f791f963f5880a8f471fac3d147818fd61e023b5c7eb0ed51d8e3f58762802320dc00847ab906e1eaa3a5c8370e951c0e41a87028f4f20d43f24765906a1d9232ac8290ca91c5e41386548e2b208432a45e9902617a202cc71700b11c3e38a80588e1b1c3c02c47058e1a0162008c70500211e7e3cf87a710a61b8a1c2c6b507090e2e35a838a87131ad41c446c38d5e1b0a365c6af0d951b2635786c88dc71ac437145318d6614c229ac6b30a6914b6359852c8a5f1acc29745338d6614ca2d0c58f0b411c6e01f871a9dff188477f4e558d7a3952799c6bd1e653c2e35c8f0a9d4f00fc7534eb980823ae277cc6b71df13b3e31c8ece9def00fc77b4ed78d6e3b5a754c6bd1d513a7e1148e9e872b02141ca428781ba0a1a104c0410411082e020820a841b010410642118082084220fc043083d1bbe35c86ee8ddb1ae437646f18d721bc2375c6b90dd51bce35c86f29c871ae4721420f8082083a0f4c03103d114ee35d853a8a731aec29c439f8d7a0e7a29bc6bb0a6d14f635d853c9e5b1aec79646d38d6e1b4a0e8c59b03a116d62cb85b4823b00fc08e411f807e047a091c03f0245048601f8120817300f405c409f805e027a08dc03f023516ce2cb85b28b63165c2d845af8b2e16ba2d6c5970b59079e01881e683df00c40f741eb806207aa0f6c03103d9100e0198402880f00cc203440580661012204c03308110e5e35e839687331af41cc439b8d7a0e6a1cec6bd0739397e3578e5e8daf1adc36b46d58d6e1b52368c6b70da12b663578ad89e2b1aec78a4f7380623dca78ec6bb1e393b8e0208ee29813097c12d8c088e071c0c0084f938196033c69b40838172020404186069f231aac7184f8f8c7a366a7c6cde30d5636c27c5ca9913220b444af4f89883e16641f986729f0f)) (q (ReplayFast.packedGroup 6 0x1140dc8c8a808b00e4634804b1d5e319458a8b17007632041b785ab10f2444402284ef069a16a243cc03b190200e4634836f0b56012c0228b17162a19748798eaf18f231940dc8c8b0b53430c2d48c7e86df012c01c8c69007632041b7834518f221e42758c8b1d5e06e4632487998f200e4634803b190220dc63f8eaf18ca16a62cf831310f50dbe01d8c81007231a41b7820d004e13bc6458e8318ca012c87981b918f113be09f84eb023d0dbe01c8c691d06319401d8c8100d60dbc64584eb083e00a408f436f807231a41168c79009606e6355831310f9012e022803918d200ec6408103162e2c54343804b09d60dbc64582ed069a073417d81b9041a08441168f2b18f21aac440888911de239c34b83c706763d4c77341b98076320420e804b915e012c09e813f18f21aac645404b915e0114343803918d200ec640803f162e2c540dc834f06a20d341a28eb31f1231e42d481ff040a1aac6458519064e00c40368ee909461222022c03918d200ec6408045068a31e41f991771915011601d8c81008a13c463f40458076320427784eb1916011401c8c69009621e47578c65062643cc63c404b89aa0014001804700960c3434280fd118a1cdc39d87af0fae0fec2838547191d13c61f6840489df13bc64584f1023e04f48bc44f1808a00a4278840518fe230c45e86ab0b3e31e418f8c6489e300e463490f322f113be09f8516808b00ec640804507e704fc27585168373047c01491110b56107a022c03918d201141168c7922de322a022cb15162e00ec640803918d2011462f83f3037231e401c8c69068a04ec1be43f38276063c1a78121023603c41b741b986be011462f813b191600e4634803b19022c5c58a84ef01c232241f98e8f09e24444648811b0ac606e444e4e8f823e3a3c2d5911087e700fc1a8834d1d660dbc3398f8907e6130c2d48855888e1222277c04518be04ec01f885500d90dbe27784f10ce50116645803918d200ec6408b17162a011427784f10ce60d340e6836f041a08b463c916f8d5622ba1b7c03b083a3202022cc8b22de00e4634803b19020114023804922e616ac8ba832d068a31e4355836f0f1f1e3c5605175962a2c5c01c8c6922ea45e663c91778d56230a8bac13d21e6047c17f80f30ce545ce01c8c690076320458b883718fe45cc7418c650b3e22f28b9c03f06a20d347c45171845a08328b7c565192145b60e281e6a2d71a0c75d5169854a362a8b3c22b0b65138625484e0a2cb0c1c1278396a2c71884149516181b211ba8afc0d31f5d457601f803d0349456e220853aa2b30f4472151578d2e3b428aac23103dd454e2cb86a520554546395874ea05712c4815514f9f7a1b6a8a6c13b0239452e31a8eeca29304f40905147883a1a9427947958d2a1e528a2c711158140b635e902ca2873c9c4298ed0a2830bfc194513f9da217841c2513d86020e5a38bc80d0e2d415e82b8ed087e30fc420383ed09e544ee1778714a2731ae4351913785f219ca89ac23b070944ce21b88329d7f1bd475f5107838a08227e5c671220e3f2c1ce5131893e3c5a897c4410896100a896c4d1225712c428c51298286449e07081bea24b3934768512385fe0c92890c4b31ff1447e33f83a50d89447608e83dd023d446e0c7834b0e35446625280d70919445e15281f4a22b0c4c0eb4e999d32107a889c11f222303cc0788672a03f10f431c901ea21f1034397c7bd0e5d44368768704a21704fc275811ca21303a407e447388e617c42365107860e093c1ce510581fa440e1b591018f261ce287fc42107d603ec86883faa1fb16940fb50fb8056100a87cc0cd0f8a126a87bc0c5025e040439b871f1d6a43d6000808ea1e704f4116834506f543c619a85a503f143be2d281f708261ef43b650ed8e7a0412875c0c90e0943a62318402a1cf031401b90bd81d21c4a245c5f30c0a11ba242c48509151e0631786f285bb1c3c3c082dc8eb742f43ad472387f61ec439150e580d61462871c0670a3141060359040a1c3041400681f4a1bf18d430350dda1a203ea86dc5630abe38ea86cc4411e593dd631a8f74a1af195c33184cca1ab18dc1ef86f0a1a717ac2fc846ea03f188480f50d18f621cea867c0750e49433621387109d931aa408c8ec909f5432e3538633040e16ba864c5f10c0a0a32863c6850dad0d6e22f84670c0d0d4e1ad866506a543160e0804d009e1dac3c9876303f20db42dc81daa18713142638672a183049c07480fb2172028a85fc43d08dd42f63b281f6a177034483950b98e6a1ca285bc0f50ce542d607480faa16707240f550b180aa014402b81d70ec61ce439090af81fa001c04650a780aa0144004800d214d42b684881d6a1570d1c19f8672a1531d8c39050a7811a429682180faa14703ac07d50a18e561fa284fc49f08054276410909b8e7e426639980faa12f14848455095800e023a849c05500ae076c08090918ec61ce2843c071210d423e7a18726a08f03f48238106a11b01c405250878146421c393508b81da053c08387410e9942262638404a10f3d0c04750858cde19841ac46dd8d6a1924406879b109e1b72324c6490ca2420e76890819cba0e1283fc22f03d541f63438325065241ee11881e8a017150c2a7900aa0f31ca43a08106a0ef3d644e1907592be0e8c510507380ee027a838c43d1f81) (ReplayFast.packedGroup 6 0x417c073802917022e0c07a92370a1e1c4c8c6841f085a3e146da85ab218548de014905f01ce144c26a88ef0e863ad421684051b6948469088cbf01ba303c03880bf2181484603384eb246d47ee90f905f242236e48fd8cbf01de04fc67f91d70176035c8668c6d0e52419a8fdc021246a349c9088db9243e039c00d8015004e2e045c1923b017603148fd80bf00da303c0828c6d028a1cfc6d1873301fa0c341898d73050e079c13991b4a423487c82f92351a4e03348668755246a349c066921f242206c291dc03b20be109c90f92351e22349a91ad23b197e00dc91a8db90862050c90f905f00360054839806d181e02ec06990eb18da3d2c03880a2a477050c00d8015247636dc275806d037a146291dd2351b7210c40a1921f20be039c00d8015007648ea90fc12500aa04bc09381331a4e32fc6dd80ef19fe490c6078073243e36d491f8db707d61c8c91a8db8a43f03c40148b811706487c8618404a43f13b48fb472388aa1c8c90f5243825e349c092801b20e5490680180a2a3ef47dc28b523f89d647dc1f9523d81fa1ce414ac79306e10a2e14585f3052948ee38980bb00d948e601d8712a46f128c28c5235828603848eb51fb865a040c00d8015004e02ec03681450286368c7c28d270662082405f91faa44b050c839505fa0be089c6d1505fa0be084c7f88d27246a48946dd5235a0be084c919c14506f948c61f5840ca45f0c3407e522d828a145a915c4db1b7d417e196905f197e039c8c64a2b945606a2914c4d91b7d489e8f780fca3f747ec636505f8426086c1138d8b1b460d1482f52258266039c07d87330ea6013c0d892238ad636f21f4c02907d2047426a840ca3bf0fb42034515a3be1452850c0c30abe148405190a10aad48860b98cfea43f032422a808ea43b115c047521b8192115c90cc073011d485e09791f4a42b1a848c051d98f8a1f0c3db8f4323b2484e211840ca42315b46de520f8a4236f2906c1432417034c0df5209817a1164843518d824e426c8c65207819202f46dc920588f631b2901c0bd210d48061168374a3d717c424651dfa3be47aa8ffc187206d477e8ef8fd6a3fb01c405e80a2a3f70b046d951f981f647be3998753035147ae8f78db31a4e36f46df8561025e06140bf802f23f206ac8ce91f50ea2001c65f8f4b23ce47aa8fcc0bb017e31b48f38cbf01d203ec398873d020a0cc419a8da31b16051474951ef9a4e36f46df856123be47e406680bf1b7231b40bf91e7032e32fc48f84df23dd47e66938dbd1b7e15840978d2702fe46748fa80e7197e04fc0ca811ca3ef477c28c51f581d246728f9c45307f53b1e1228ec6a3cf064c8dc51dfa3be349c8f380cd1b7247c62bd8dc0a3d30d0c19e8672a3cf477c69391e70ab647a40d551ef88f636da8f6c7250ea147ae0518c6ca3d31d4c39987511e9614348ef8d2723ce144407d91c701ce001c0748cff014632fc63681930239479e8ef812f1a4d479635186eea3c712cc29c51e18c6a1bc28efc57f1b81477626f919ea3b715f428c51d98016023a866c03b2199475e00a801b00d90c7e0e4830a8027004c00c806c86370c7c18d8672a3ab108c24d50af9e8642ba8e9c13106223a44880d1010201474622c808ea39f019c28c84b10a3547361f784028fff208c3ff85a6a12b1f143e187351e86425407e50a780ae097485381d90ebe1d8438e8737011a001c07d51cb906e472631885aea38f04bc851407d80f601f430351c583621d4c3aa873323871c4400180faa3830a94052516d845245b28dfc133085e1c4a8dec3eb0b4a103a8ddc1971f5d46e609f9036a36f12c427e5073805e0364036446788ce41ca8dac47708fa181a8d9c57b094946c621083eb081a0fec3d587b4a30318d43794ab5890a10f424190d3155318e48c04aa587ba0f7c1044aa3954a2aa455a854715452a965528aa8890311fc240860685770ac415d8606a35f03ac87f51ad89ba041a854c091215241528d5c0eb062603f28c5c21923153d260d58f490a0d46a60968037086641128d3c0eb234b04cc07d8f570a0d468e077871aa34308540e081daa33f049c074909ca33b06ac75680faa33701d4052519994f616dc53e519780fe3b6a149c5ff05252e3e01e805b059a0ba25b3ca17078e27aa5b1cb6716c60c545c74293852645ec14851958c7a2d3a7eec61f0cb23f72561c5bb1585464e22a80c901254646188813101f9463e093918d81d204128c5c32f06d546262dd8a86a30f00340eb5185862a41528c1c0d1230301dc05c517f818a45f6039808ca2f7166c83f4b6786220c4c5b3517986520dda5b0c22104362d828bbc431085a2ed28bac7110e1a1c74857c733215d231631e88c496db089410d8b6ca2e71d0c083516f901a1e6c1c44ac980d2019c1bf4ac5958a16dc56450f3825a136c79fc1071e7e141a7a9c5b715253a3e2dc89d4962f02f475a4ae182a606aa515d0ed0ea121f62cd887c945328a456d85c115c128a62dc85bb15b923be094810691cf1534254852e918b0a7c16e48c38a7a29d245ec0dd08ca1292440c14500da08cc44048899d5e0b12440c231051d21f611881ea90f304bc10d90e682c72d0c1898b3c82bf058c0af802c8b5318d4721436f8c4a1a3476841b98aa6153c515404b945215445174045806e3124025803918d243cc63c8eaf18ca))) (q (q (ReplayFast.packedGroup 6 0x4412877c42721dd3e260218f88a2871a5c8a1523f886648fa850c0752141303e3468c0ea10f030c84352778ac2485a0dcc1290355012e0dc804aa1cf04a487346498bb61922934c2f324d1455e3129156a4a704fc929524d884a493291dc4332475487e098921e9e7700fc79d51ab826246aa93ac0c320cd49ce06180a2a37b10b48de51ad825a46b28c2c2152309495e09780faa1fb086c87e5115843e445292ac0db24ad431e09f92549ccb0ef486343b3876639928edc14323b5119e0688466a0ab085482a42938bda0a4a88dc0f12235412e353904aa4e302f48465053845e414a834c0c320d141960679064a0c704f483150198c1a4062410c1271041207e115881e90131ad44044aa981a22aa2883c229220d011601a8044a4df0f742d447818d3e1e02936c61d09a53a7e0188e9ea4d718e405b82cca2870f1c8a18ec2a4d308ec1e38384a4cf16447278ee6a4cb03dc0438170a4c70f4489e4fd19fa2455a858c2ff216149861df86d4a4bf3c9c42286c6a4bb06d40d9806c8ba7174c2ec9082a4b71a9c2da4e4b8466392a92cc403004a027a92bc22f04f20baa92ac4ed023d494e1a284e7023d494621780cf0e09493e30e86d6a49b1364206524b8d4a16ca924c1c103b1491e2f88488a48b18e4243524381d604cc07d523f844e04e4388523b82721aac28552378f5a1c4400283faa45703547d747c18f82126a911c5fb0c0a12320a9c1531d55487e18981008e4b06ac8ce8751000e1c92908c5eb0bf60a32853c05500a2429a903c03301ba11940369205803e100a8fbc77f0ead47b623184089b6b03746da51d9810e0214303518d81c2129285bc29f233542c617e802ca15b0974858509da3da06aa79dc13b1e75426631b83df0dd9422617e82ff1dd105760b0815d1db5417e05f8ac085973d2c39e80a3000e0412161c2cb0bf60b0a7d0c3cf2019399675486851b7f17cc36b4dbb90a61b826dbc13b023a130429b446d89e211b26c5c3011f4133fe2cc84048af33c347328578997f19741ab4c0f8cee453a415c23d10552e0e2f586f29703053c3a48730882703a48c64273831614ea0ffc127216907ee8ec91d4821b04f41a0811a81eb03d4035841309aa42740868425211236da086c413242242dc82f80e7021a07ec63680350e2507ee08680f5216e417c073847b1b7236fc2b180fb0e261cec01c87d71b16142c11686ab1b45043607a80290826135420f85a3216e043465f806b00d2417c073802104e636e406680c31a4e31b40c6812101720cb40ff80fb052e362c398876503f509ce01480f5082613549038c0f021a32fc20f863101e200840138b81170611d467f823104520a1c84d86070cae09cc19281ec99ff03d485b905f01ce35cc67f822d1b461aac189923c99ff03d4014841309aa107c0868cbf01e208d484d86570d4e45e2209ccff1b76104c6db9089216e039c07d873b0fae141c6df855d1b7933fe2098cff1b6d42260868cbf01ea01ac219923f1b7536d6232809e99ff043465f80f500d648fa209c10d197e03d4035802917022e0c2098425084236ec6da908923ee13b48884413821a32fc07a90991b1608b46d182291ae60c4c01d90b701de33fc078806b20be00a45c08b8323561cc439b87390e761ecc3b08eb50f261f5c209840d001e0fac0ed8db50b7242b4202836d18da0cb49028509024236ec27690c2a41f039c07d5205821a32fc0c6810d244632fa84cd0990b4a104a856d0b701ea01a482f80e70042030c05e8db9181e119404f80fd04aa42b284cd0b701ce42643da50b7821a32fc0778cff01ea01ac034905f004201540268133026236ec6d1822d247e08c46c58db71ae616940e091f709aa045484b8c6d00ea028c3978412a12f02e414b90ee821b043407a84d500d6425c84ed1f71b75426e8e4841e81ef03dc85b5097a45604326d9c4570a2b01c484b410d821a36ec09680e7213904360868da30256426c693921f0afa040c07a806b00d206fc0aa851519fe36cc0d28021004e005400d84bb243e040c07c866521e311ec27e5097817a023a6d9c19118da36fc03a9096821b426c693921f0afa03d403480e7021a36cc742818b032231b48788127020d43c667f80751b7e039c39f874b241e053a086c0f5045a362c1188d730382487c82f8335021a1d143b590f1222e48146db410d81ce043290fcdb9024e487a910c3eb2425487e01b905f243e488491ac4311d69488684d8d270192303c91080e7020e1d1c3d28dbf1b7a48a62af85210aa9487e3a18820a137039c477812901ce426a84bd0971b7947ee2148eb4a19f06ac867875095c32b84047508788ae421a8f8c44f243103d68f89229027647ec07a8dbb0866487c82f80e700360054389803518da034c0365229a3e2488e077817ea42348a46db51fba43e039c07d80bb23e203d46dd8433243e006c00a873b0fae01b409e813b1b46349c35592230a1547c665f80f51b76487c073922b2139400e3de80589f0b0b047d740f581ea36e421892351a4e033490f905f1f0a32fc077813f19fe475c8f88c6d006a400c8334f85a0be36fc06685671f0947c60688d27019a417c6df85671f0a32fc077817a9f0b00dc8a245ab8eae06aa07ad1fb1b6e11ec91a8d2723f636dc90f801b002a31b4908806d23e2349c63680bf006a05fc0a2813f197e) (ReplayFast.packedGroup 6 0x236446b933f124905a64e388bf11822ac448c8169156d27261d092691e4e214c798823b228618a431287450cf60ef44e4475b83821d6c0ed49d5952229fc5398553113629924e4c9c713aa274473e89cd0aa6272444dc4b1228d1d161d083c705e61a4432a87fb0c92129c3a2868311360d8499d489b94fa1d141d08691078e0bcc324823b1136450c3128629265a129c5488a73095229948a3c50d228d29f61de83bf127d226e1d0823b24d2450c793862910a63cc499e889b1372153c4db489b9e621d141d082f30d22420c35b889b0aa2153c4c28a711202226444a933f14b9226e3a283a10d220f1c179864921061adc536889b130e29f444f84a914be240c99fd153083a02dc844816ca67b0e84996c691078e0bcc99686488e8b0e841e382f30d2219543fd878b0f0a420c99e8361062e135c3568339066e086c0e08503267e20843a281d98ed61d8c0fb85b903b14cfe1d0823b2286189452a533d877a26ca99dcf010d59135e1d08691078e0bcc32486550ff61e2c1b086ad067203a421984d723494cb62538e609f2b107427e45d38a7214ec32d8f9489730bcc1e385d30d8a12e4996437b80d2019c1bd427b84d609ec303453d8a7a0e2a415c62d10554ce620593030c7d4cde12282e2a66b14dc33186eaa65b174c7de44b99072178473d8ec282d31aec0b4859709714c8699a86d0a56f0bcc1c548018ea206b22ead32d0baa176c40086c2a56b18bc34f92b6a023183436142658c1e0b4495a8264a00b163c8028fce89834c841b7416982220bf4260841b02d112e625c9010a66b196c29b45e3909a1b8a055c06901563e8a0d7c83f10723d3c3ec85e2835b06b402681aea667444409141118d4a12e427e84f30222146a998c13d023d3f463128fd0a65f0ee40b2528f84960ee4947532d8d5e208c7a7884b107e41ba995c68d1e1939de73b8794a65318943ca5083879218b411e908292c718443078962a64f3d3c3ee852ca64b02dc31c93239e0a1814164532190961e5c89a531f816e068a41ec83d10994c762fd8290a63718b4607506fa0de1b0a48fc553123d2b6e2e08ada904f0e94413531985e2401488f53178c16203298ac17f030a01e40b850b7818242da968c30325a1417682e8554a5471a84339416582ca4a8a989c0310651499e36b85f11c8d210e31492668eef210c75e462b8b2218ac0f98776a6231bfc3694e7587b239d2324c6b10c914c3e1dc8ef08ca31ad43cb8650902f154c7e98816a2b718b4768513f82ca456a892c6250c1a3ef2400d1251071169e40085a68cab1e6489f46498c9219547a78f27227f213489f46498bca192292fc3b10799209e92f88269f4305647d0530d84560b8a985c6a10ddd19463288822a6131a8477652d987ba390a4b6c0e9024e4b624b5c96b0b7225b2983c3b907994c160a181bea2771a4489d5303891e1212980c6a125f54bfe313863ea5fb0f5c79952fb8c6e0f7c37952f98132061297bc7350f890f9e0ac83e6a5eb04f478c52f382b24032978c49f0b09130617e84c0a5df056c96a52eda16219ca328c5e50ca20e127d3c2fb1f4d4bae2188710a5d318e4244529b893e4a6a1cdc3d307354b9e1e99286a5cb010402185b4a5c7181414752e18e9605327a2cf4509354b7e1da8fe2a5bb20dc24152db9e9a06aa570c073018a2b8296cd04902094b5e07580fca05f3ab40d543d186020f448179158a27b0f4489e46998b221a6276ec3031db94b56223853a9ed300a40158f68a0730f6481c52d3877602742458efca5a30c14016527d8c72111c0af824924f94b3e35385b2a59b187473252cb819a03146ec846518314b261ec9286a58f056c8ad52c5a17605f234cc6991e9d4b0e3bc92b705514b061f98484a57f18bc34f85aea57b18d4953c43d254d4aee2368482a57318dc1ed8e42a56f07c42d752b588a218fa556c60f0c162ab285fc49f217d4ace0148170a56303dc0b8501787a6405a957c0db013d4ab611982e2821b03bc0864fcd875e3f32955c06900ce0df2954ccfd1b5e14846d652a7893e1222952c24b07354a8e29c853b0ce218141ce52a18b822bb294fc46108d2181a81ec3d520794a76405863e8ff31c543fc529b887a3c1294cc5eb0bf211aa898c23306f936fe30e91309b1736fc1ce43cd879a362a754c3d31d514a5e021841b00594a561808ecd1efa08b41055293827e047281cc6a7207149f693e8536a52300fc01e81a28987038c17543f587ea130a41dc16f1076181429d528f82b20e6a946c159073144f689e85fb1c8507ee22b81faa5170354175528982b24a0a943c0b703414a160ac903ea5070c041e7839e9e0b18e4782528184960f4c1cf4fb78f2a12a42a98fb710953f261218fc8a4ff04f408e4ea984963aa2056c0ad09093b76124820103a114f62f08ed0898319c417f8edd0a79057e25f815f0a7214ec260844d005912fe25f844b0a6d45e68bc8322a4fb19b4303527b82b2498e17d8fa8a2df45bc3388536a2df14ec29b865b097e0c8c0f1815ea2c71ad48b75031a06217ec9315071893e41c27e3c4b91f8d41fe310916320fe0a427decfbd1da1409688f8f25204944d617883a322692b0e2e08ac28fff16443ff51c5825e4712933c6b124cd499630092649fa318347e841fb819207ea854c21521512e3e02f8b8ea4f304bc8ce51058262)) (q (ReplayFast.packedGroup 6 0x14c429785df0c961b8a492ce4d0fb212a42a989250f292aee25485530d2a395a3cfc0790059194e7e985308883194c32583c90f3e2aea139c44104e54da62f28031064d4d9e74f85ae9e4b3c9429e53658e023f0a9b1c5c10b722a4212bc6571091070e10e82570386075a9b0cdd10b3e35ea986c0d5056a4c329aac40b1f714d461e483cb13b51a1e94d89808bcb4d449aa86870bc94d7e13480c704c515de9af857701960314133535f819e0324133535da6ba15ec2be8d6ea6bb38dc2bf8d608c9b1b8436f85e10c994d6e34b86e2a09303a40939048a6b31d843c849338b6e24ca9abc6250dc14d563438a56a6a703ac913c12f244d12e634b84b8a6a31a1c528534f94ea17045374ac595862b129a6ca5514a2170452b534b8b7616dc57553498c6a120a9a3c68309a127264e48570a5634764958534581be0baa9a1d04303fd4c8e077807f02e14c0e3128fb6a0b7111c5ac4fcf8ae2102c9814f158a9a38e273cc15b1e2920762a98e78882f150c7e7408582321aa431c80b707b239d40d19323082e08040fe934120b613dc0428671059220741ab5341828601b220bc3d91d9213ec9358417049a4b42991c0b70c72038406f9322905314342588828a67f1bd475d533d888a107a870c7410ed2438299dc033007a03547255047876a0e6a1dbc3b7208d22fe09980eb117d4cd606d82eaa65b0ee493652c582b24a02819d2c503410e6e125815907350f9e81983e71f5146fe06491be9fd70ec43438fea9fb7092c7ed47778fc21dda8bfcf5522fd4c867568100a50f0ef477c5267899612d42015261886e2032929c3a513891d6e10a875a955b1834556516f81e6494a813c6f5204d443601c910c9e37197478d50978436425a8a3c1b711ad450e03484a4a0df044454785c102222a6a22dc4370a82116a1dfc3bf208f187c2695027a04e1b4499086570bf21baa813c5eb0be24cd2785c5eb1e15174e0ad85d2a027187c930500b8b8246227eac1cb04213e5637a8a989e6318bc34f91070b5d29f61de8a7c8d0b1a141de926696b302dc0b64ac786c225c23fec2f30ff92ade381880116b12ace0a392869563056c0ce49d581d2411a29ec23d0709074e3528f94822314f41e381111dce3cc41b781d3156e2b1c2a990291561074e0e9853d078e0444798836f0e8b29fc2a78a728ceb293c2a78a4c8c871a0c988453d82220f1c1b783639cfa29520e9c55b078e04447738f3106de39f44ea411183a619e432186750a7a0d8c4278111249e29444ab8a411512189473e89cd086e29ba0e9c3630e8a14f408883c70d220bcc5598e650c123cfc42587970d6a074c4ab823b0716051c0bf81b712092ace3a283630d0a044436c93108e8b14f44258797078e1d142e0895b226a26fa3a2c957226a26ea29ecf3f06c6187c08884d286c7044434882f307020d8c3a28ab30a7a3d644a786b52026255a29ec53d1e7f29442f2c5c114a914f61b1867710961e5c4268111078e1a4417986b51faa14f479f9013148202740c1814720160e2c53d85e5133e3d3c2548a609fab0d8c33b884d0ff6044434882f30d6a3f54343901314de228445184b32242134427f86ad225e0d7c8b750138cee184c0e94fd586c63cfe3a283a5159726ec2e089be86c70d8c52c4a69836e05fa30bc3ed08050d8e5658f3f109604441e382f314d212a42a983631506185c0a3817f036e242a30bc7971dbe185a1b1cf3f159629a47ea86910a060d8c8094fd5865a0ddc5658f3f109a1a4417986b514d2270c254855306c219ec5cc8f4e9597296426a8acb1faa2a0c4cf89c29fab21343fd878b078e1a4417983610cf60ce43568433025a3dae28387cf1e031ccc0ff4acb9ed63cfc7808363951a153c1798691078e21343c58acb10a21c24425879702221ad42c786791e9e0d8c2918fd503a53c067b5868709621a447809013909a1fec356867915193dae36c855b0df63cfc2a7832d06ee270c1b08e029e7f29dc73e8a589e5b124c307863e83a71a1c2c7884f109a3d8c3fd8f4f094e3fe426884ff07ee074a1b1c6ab0aea15c4066843106c520be417882d0e0e39348374e7ba3ee06a20e9c5a10d5a074c7b54acf825a3cfa565c039006e0cea30bd0270a69175620184d08a7b185c2a290131d7a175429388391c9a39ec29e4ab3874e1d1253ec6850da50d8e1b283631e21273635a823b0c2220324e4c4ff099124660658f108cab42ec9578449091107661fb84d082d314342c14111874205a43a2811103b2135e48c89c282230e8426b87450ab605a411d926922863c9c31488531e6215442a7811114ed07661d083c705e61a4432a878b0f0a420c1b0867b062e0ce419b821b03b21ce40ff41d9838207624e3c5030ae104462238f2d15962acc48d841d0221135e1d084d702d21d1454148c188661c4226bc4d7138e230473e83a10e8a05a41c0825524d20f0479388531e62267c53b855314d1271e1d0874502d2246226bc3a10e8a135c0b489c2933f12c42868ff892bf3c9c429879d0fc212a42a986e3124b177c29a49198776257a46bc50d0b0d23060b483a114b21d163488744917f3f9c07e47458cee12e226bc67b09ad05a60b487450cf629f20b4c7450cf619d41d0869105e6420c35b823b24d2450c79386250c52214c79889c90ab62a442a8854f02d239f44e68acf133e) (ReplayFast.packedGroup 6 0x3f280ec5fd0bda09f49db4ef582122dc4057875d0ef626b48bb84bd169604bc7a18b011dea095480e8f97a72e2ee277acb69042a035411982e320a20a5c5d78fa5065a0cd45908a07827a44c24d6c03d046602bc7a1859b006221f40f49053061a095458090af22fa049c5999197164112f6057875d02122dc45b484bd16021e463c88ba104c246123c8cb01015e1d740848b710ef63d0c0ba8b3317724e5c90c44bd82f24ee425e8ba08ef72ed42cd80cf018603240668b85161e2c045a5817920a64ee45d08b69097b09548c24109a2ee2ed41168ee30212033c0618b85056a2c3a084c10922e20d1459080e9024e006c19687911f2d04261168ee3052e04243a1872b044a2e1415a80a7161d02be39f80af021345c41a2832d021102be0578b210e7e1e4441040af815e281c5c240af8bea17fc1678ef5058e02bc4d6813d0ef62ebc2ff85f5059e3bd4163819902424e245b88217007212f45a5812f26b112f609e89ad0ef62ebc2ff85f5059e3bd4163819902424e245b88217007219840df9375176e12f4099847b0e1a10bc5da53758bea17f42be9374a713198405d80cf01962ed45a5847b037e15f425e4ef58ef62ebc77a80bb018e032c0608b0116962c3c03b818f01713bd65b882170ef62ebc4d68b7100723bd49acd37d0e193bd62ff812f02662d2c5db818f23460f847d383768ef704f44d68b710ef60a748988b848ef72dc43bd8a07170a085c77a8bb5019e18f416f4ef5977a2dc45038b85042e17d41e1813d135a00e4330937d0de63bd438680bb019603045a58b0f0b023dbe0c681be9deb04bc5a5858106ee4e9437d4a07827a44c44d6cb710ece19842fa859b065a26b41a086f3177a086c50381f503822da411881e91fba1be2503cbaf052e0a9414e8b0f170a08cc7b74a05819a06aa4d6c32d0e7e0426590812701d204243c8cbbb06db13542cb859909be107c5d9436b8072086c386401b807200dc5b88345164100561b5829706da0cb4199832f277e2c845d78015003626b41f08ef502b90db606f836b06be07c41b693c30d562edc0a193c51e5e1e444d6896d164126b60c7818d175e4ebc58747918cc219bc9c4436d977a28140f893c9135a2da40e080df04320d7c01c86610cde0d541ac938526fa16045da93c506da4d643c8825527763ad2502c597140e4164502535986da4d640eb49ad96d20d7c337865902760c9c842831313594f261b58297045e037c174517b801202327d2c03916d207047d250e1814e4384394436b86be1e341b5833316424df48bd8b4b06be1e341b5832f175e2da4189866f0cb20c9c09882190072165c4b889bb137a0adc58780bf1d6a1e449e3c5b906e14df69cf8427247b4e2c5d9517b86be1e341b5832f175e0ccc5908b69062604c410c80df277e039c09d9385278648f23c6c66f0cb24df4192917a86d704c410c8b6903820c4c0fa87650f1a0daa9e2c30d22f60c4c5b453c38d564f065db857f17794efe1968333065e2c845d7813b031e046a9dec17917414eee0648b012772030c58753b98bfa17b49dbc46b21754ed609780fca7674dec12a808ca763055c76d53af8b2e166c14b82a504222dc273dc135019639ec16d50598b7216dc54b4f818b2e166c115820c87c7040401d84271fcd0b162ff85f51f0219b433785970b36166474182c7058a0f8c0588199032e41629d6c19901f14eae7a593a98ea206a29d3cb5b160e439c5945383a7062a6a9d2c5ed1cc94e8e5a685a5167d4e862668cfea73f10b42198bb6a73b2da48d08b70a2e3165c2cd91709eaf3d5c285539b8466130a0aec5ff0cde05729ccc1911d094dee2cd937aa72f2c0422b8bb4a4a72a849298a22a72b2bd45a0825d16794e4e33685ff0cde17b42cd8599051e02540bb9058a72301a403581bea7134e241aa538f88ca100a9c6cbc10ada2efa9c5c5970b3213ac20f439d81be4e120aec15d0739207e330866f0b2e166c1ab881f21094e269c28358a70f17b432c81790dad4e160c781bea707264c1688960a703198433782b7056a0d529bfd37915354df62cd827726f708bc0f45379951e170454f5195a32a2d028bfcb4b16022ccc062812f22fd4dde0039256a32f03bc8cb537589d6120a9b9c0c51e1304bc0d44ec39e123b0a956c0df25594dc668d8c0104ba34ca9b7c98505a2254a9b6cd6d1c6a159c71f536b9bba361c12e8c32a09f17ac9234fa189621a0c8274f7d8ad638c2784c0631efa0f3c784822d1f420dfa761c3cf0d520c047b8815925023b0a733d2d11ccd4c5e32b865b1d6d47ae2f591eaa623127c24252958c6a10f424652838c5e1a7c972509d883e2d627ccc0fd001a076a761c119079e4a0c1278251252a12ec0e94eb7807e010c27e488d9f32028a3c2c88d111e01b230fc0712139178630f86d68b4306548d142ad90961e5c4268785109e1dcc7b1861504760bc41d1868103aa3b0c131831726be168421682251d6d0a9e15685e1054d4bb6316864692bf1a544af528f87a64a3a75ec5451d794ba61aa819506b1455e21e92e8889b179435d85fd089a4bb2371c6930dc5420622480b309193f4e2c793169edf03541744ee18b1e184c7708f6e8e171c2c1c44847877a4c42323c8471fa6191c8404fd39da219044234e57878e455a298c60d0d890c1e1df8700849f0c1c127839e8a5f)))) (q (q (q (ReplayFast.packedGroup 6 0x2e4409880bb019e030c06480cd170a2c3c5808b4b002a01dc0c68b71056a02e2146c065176a1d8414680cf01861dec5c28b0f16e20b1611582b51dc50a360328bb5015e006c5c881311d6a00e45b8800300362e441468eaf16d20c4c43a428d8cde165c32c830d064e44141968e82815f10bc211923d176d019600d8b91026219bc2cb8659044e019459980eb015e0c3419380fd0f1a1cc45c28f4b051a2c3c882832d1d0642dc5b8428d81ae019459980eb00362e4409880af061a03f439c87930cde1964193878d26d2089c2ff8597220a0cb47418b7123160ccc5d78b2103320a345a593bf027641340109385017216047d38f2b05890a360328b3301d6006c5c880af061a19bc32c8327026203f439987530f1a0caa057c065166603ac00d8b91026202bc07e87330ea60a345a582e306572e1406581a885c7006c3c68065166603ac5c88131015e03f439c87930e6e1d841138597220a0dc41968f81273a1704747428d80362e4409885fd0b2e166c2cc80e1051a00545b88f810456207c105813b065606fc08c909c851b0b8c5b48065166603ac00d8b91026202bc07e87370e3e2e141468b0104ba0a4a146cb8505c62da40328b3301d6006c5c88131015e03f439c8793044e0a341b6825b27790db62cb894306da2512146c2e30bfe17b40bc828c86db006c5c88131278d0b8e0708065166603ac00d8b91026202bc07e87390f26166c3c681eb1d5e2e140358b711d220ccc1978b21175e063c5de8581037d0a4e03980c7011902be0328b3300362e4411381310cc219b433786670b361964189831116d22e84018878d1ee607b47578283170a09545b88b01018e00e48be871d0e2243349be8bb308f63e1a032c01b172201945a580af062205d45d040af803619b43378659015e2c041b68b69064e0b8c5d0829304c213444a0436d80ca2d2c057801b0bfe17b42cd878d06da07b40ba829086db006c3378659064a0b8e0328f1c815f01940b98b4a80cb006c5c8813100ca032c06280bf170a2c04587878d005e05dc01e919716c62eec590836d13a9019600d8b91026206a400d8b910eaa1d5c3bf806116d202bc1868064815f006c5c8878d170a088c098859b03da3abc12a8b71219a0b6c5d9829f08f62c3a032c01b17221d4c3998131020101863a98733243d006e0308065170a0b8c5a580cb025e006c33685970cb208940578b2126fa3ad43e989ad176e133c5dc856b157e2af42dc850a935b02bc590813d0cda1964268851a815f3c040574061977a156c0328b8505c62d2c065812f003601842bd8225273e451225ec07101190b8e17180610bfa19b42f6865902ea05cc2388bb909a21b5c29b8aa3065716045de406585c602bc399859b00ca2c04017807920a605dc5b48ba1062a05cc5a5812f01fa039c0748edb007e2c82032c061015e3d0c80e8065161e01c4195808c80cb407425e82e3015e1ccc01e89ad00fe2da41108e87169604bc85780fd04aa039c0748edb1642018c032819326fa046c9868297065a3e945b84e878cde19640a08e871e31407625e806105c602bc39986610cda013406280bd01fa2d2c58780e701d205040c48b211e5e04742be847b09e512f6171830d10fa2da418a8ba1097a031478ec175169512f618680af1e8612f404680071e3a3c627cfc2b723753c760578733024a03ea25ec061065709549cd42e39e3a0b8c5a580af1e862ccc25e8b0106562e140a080eb00c21ccc2fa85fd01fa0134099812722fa2edc59082550afa4e2c24692ad016e3cba78ec0af1e862ccc25e8b0106563c745c2432b818e0cac8be4f1d85c62d2c18681411e3112f65998f1d0979006e01c801b22e22dc278ecf1d170a3e7c9de80eb015e1ccc07e830d062a21f45b44f9f8282018406e802f015e1d740938b211d263cec5b8823116d205e45d0825b23093c76030802f01d602bc39982331e3a03f40938f3b16413c762cd905316d20c549de44bd96960b8e59980af02131ccc8e34061815e1d74336866f0b3616645da917702122dc401c877b05c62e1410b84bd169604bc78e8baf1f3e0a5c14f8b0f007a018480e802f01a201dc01693ad0171407603084bd02122dc41718b85042e00e48bb8b01065645fa030c2e3170a04245b88039015e1d743bd8217097a2d2c0978bb522ee3c745d78f9f053e2c3c01e82970e66166c2cc91bb00fe018401680e724ad3e7e5da863d22ee3e7a78ec21700720a7431e8f9e8f23115c04944bd85c62e14057875d02122dc43bd87331e8617f433685ed0cb212f4580817316664e1c5dc84d108d63c7492193c1154512f6045832b1f2e024a195c59b04aa097483d8b6885c702bc3ae810916e21dec7a184bd161e0b8c580807106562d2c046825526f61e445b4432b897a2c3c1718b0100e202bc3ae810916e21dec01c91771e8604bc9d98b69042a4902171c4bd161e08cc057875d02122dc43bd803922ee166c82980db16d20854195827d02ee0b8c599829700ea05e45a5812f0e221ca4052432b8b36414c5b484bd046604245b880af0eba1ccc2fa85ff0cde19645d08329062a461412a901d00f22ccc07580fd025e049c5a58b21255a0cac166501d8bfa17b423592ae9deb03ac9da44bd815e1d740848b710ef61ccc01e89ad16d212f45a5812f1dea00bc03b8edb01ce40745d09051862a) (ReplayFast.packedGroup 6 0x1f8c2a485211791272e4708177002a11444d680330bea17f4336866f139600f403b8a031db5272e47081770122272c4ea8b19002a26b422885f50bfa4e2c24349d581d649e24e5d2170121238606d801508a226b401985f50bfa238499d8f3d1c95238604888e1139615b42b38bd0939f108c75a49cb81220054470845111c925ae2138eb4928700542288091019a23965e2856117912386048812f0b36414c5b181010e661d4c0d6487da05e040243ac59b16da414c5b048699cd2463a40fc0d51f3d1e7e07587128ccf03ac91c466189ba141a2e8c44f21f10b6e0d891f705b50cae06580c515f1058e01d803916e5024600a86610122058c19580d3028615fc2e881be8bff01dc03f81828ba300f401985ff0b3616640c48a0913aa3de401642dd842208d20b1c0910cc2058c00a428f8662104a0b1c1630b020b720b1c28f02c600cc40f804309e20b7443a84510ccd0a3e336865902864e820b1c599154503f60768ace812319843cf8015161621f459e80fd01220b1459f81c10b2e11ec9d18b4d084e33fc06b8451007a00cc2fe866d0cde1964266857b2676058c19389cf16b614dc0be8943139601fc2a69096812333fc228887d167a19b432c93950122133207ecb4f086203f457a80c9051e1744098813316864cec5a945d190fa2cf41628b3f00720884019870d0e6617448518b2c8ba30b1459f80d5007a166c2cc807f232e00b458d80e7221a0cd47cf8b48851f2d3c07e8af5019210c443e8b3d044200f401985ff0bda46549ca828f10d205f48cb890f163503f65a7803d0066166c2cc80d100ee00b407380fd026204cc5a18b532676100c5aa8b41232a17442af8b5a81fb00f42cc859b006601dc01680e7169e21f459e866d0cb223940678b41058a2cfc0e0896b052e0adc55e8abf01fa1cc43b290fd11c22d3255fc30d25ea058a55ecb49167a0b1459f80e70cda19bc58d80f9066a05dc8768b470e6241424b5c03d0b32166c0198077005a0344336866f017225ac4a180f892d717d42fe8597022a4b72472c87d167a08845a7843111ca00f42cc859b006601dc01680e70e2523963368659007600dc5a68b1b11c313c49c584cc90fb00f401985fd0bda165c2cd859910fa2d3c218896b1686089c3c684f902622d048ca846f019e01dc01680e70e26239482c88e092d721f42cd823103d217f47e084f890fb00f4019866d01ae33fc4b5823110fa01b40a28ff892d711ec5a6842708a22bd42cd8b4312d609549bd81ed1d3e2d041868b3f018e04c4080873306d525ae5a1822708f62d34213803b0b32100c227845115ea1e340988b41018e3d92330c79f0cc22d7a048c5990806113c57a803312d61cdc38f87610126024406380091682445499d8b4292d700f40ff8b1b232e05f22e8c44f169e10c42fe8597019e089424e87c50e6a1fdc07f80fb03fe04940988b1b00da2d0c9c5822d04624e8c59e8ae50ba207547e0896a9547100c2fe85ed01c24582504c59b0b3200f403b8aa28cc300544d68a090afa03840a191db037e2c54330866d031a43c2504c4f9006617f42f68a0908dd2a8e4ea802c941317d42fe866d0cde166c2cc8b15007a01dc0168173140703e49c5848293ab19b4337818d031203e24d6c32b0029251619984129283049c4ea4875928606fa3cfc0150b3221d43cf8403089e2504228920315e91e7e00a859912821144201844f0f3e480c581479f8b32100c67f845101c20284019849f0f3e199e02186610cda19bc3338659099a4e2c7c3479f80861e7c4a1c1552761250605082dc92371c7c04649178e3e1452487c12721791cb63b5872c90eb028443a48c58a42137c84548758816207e2fa85fd09191f4e09d93848f3f19b432c81bf028613323bfc34522e11dee110871289f3166420144cf8e8246b2228c599271d0db609d91fe805f00fc077802e865719b42cc8659099a1012171d08f01190b762fe85f509110a868a8814e851b1cf440041d7921e246c2a2891680cb00fc02184f88037006c54040638e7a4ea2018c5a51435006e2cb8a28802b005400d8b910446087c5c2878d16d100560328bb500362e440988015164203a40318b0103ae03f439b80310ec2033c3bd8b8516e2207c7c041d780362e442cd830d06260c445b48ba1015f0a0c0f64063802a2c84074803700ca2ed400d8b9102622bcc2cd80c9006203f4186831306222da43c68eaf03da2e145b8908522ee09547ee83330c7a3d9450182dd1412114415082991dc100c601b801b172204c439b91771d6900560328bb500362e44098803f015e0a3439b801500c62c3c01a870d1e8600c45b48313235603f459980e705c600be2cd8599005e1e7a018c065176a0054057801b172204c40318b0f006a1c347a1828d0e6e00fc2cd85990062075c18680fd01ce03ac0168b3300f20b8e5808f970a29075e00d878d170a00d45c881310b363abc0f68b7104aa2312031c065176a00541468737015e00fc00d8b910262166c0318b8503ae2da40189197166603ac07e830d06223abc0f68ba116e20954141836b16023d0c14941d7851a1cdc0318b8500ca2ed400a80af007e006c5c88131062646ac07e8b33000600348cb870d005e1d74580825d03ad018e01f801b172204c43c68b69062646ac07e8b3301ce465c0c9806324564e0408d40158036)) (q (ReplayFast.packedGroup 6 0x3ca25bec12b02092de62328408939f00ec4e74b3f885e2cfa596c14116590b1606282c48cdf03b43374b758d5e3b825aac67d16a92c8601d8b20938f15044e34b738d7a3f6a5b8c0d327311106316844096db049c8844b6981d646425b1c421246121162248844812303540484b618bca448a5afc5e522710c8e2f283228653179419443258bca0c92344c5e50d1109962f3826496b7109c84b4b558d5e40120d7c6b3035d209e33f882696a719ec89d4b4f81964b2a2fec5fd24c92d360208b8e9697086c8774b49a4e6159c96d4acf88aa48dc38e808f0002002c5674b478bca3aba5a1c3451f55273e06689ce9683049c07484df163245ca59fc56316012cf6383879705e2447c2ec838487b70f6c31b902082c3228493183af0bca058473681e31ddd2ce61ae835501e649fa243c5eb0be2121a59bc0e9024e43fa59ac5691ac12aa624f8f5b090a2aa48694b33869619ca597c28504e21202193c5e5064d2cb656481be965304dc2b581aa96470be45914b27885648da149c25f05252c8e354902a9643109c8224b1d817e275258dcc250d5630d258cc72b0f72028c005840c962f03a48d64b1587d610841ff4b1381921c3a588c3eb23e51c1605e87048d4b03140668c3289771af417d9152883b02dc31c83d31f61080e45086390d4a10742da8b592102080c77484bb022a13f2587c0c524312c2e09f84e70a310cde3c5869106c24ad419b49c7892620542a687d90fde271a47dc1310f3d23de49688f7078e23ea086c19502192c1e2f29140960b05d409d80ef030e046c1b6915f00fe0f347318170960704b40834845849a02d404445338f3a3c9c3f088450a66175c3644b018266136c7b54af9914200fc7ae4af58186029a579c4eb09de00a420f4ae59142179419291230ce23c6a567c45508523ed255fc67f20212af61e2902495470ed41454a2b9b8230741308d7a941317ac37548ad8d02406a450c8a11159280e22b8dcc9397179473649ad85e2420a487c3a50792243a4a1c6950aa2453a487c23d25d9191e1d3864691d70bbc43c48e99e1a3b2c80848e3806e243a453c6250c1a453a450c8a10b82229a470c4370a8a3eda45dc64b1e1922e62a7932a912b40a45484891887a11c243cc58f1ea121d668a83151a69219633884d090c3195c33184d090b3088421690e685c734642cf8d4e806701c405e82e32119005e430806d002e4ae447190cb10e9005e430806d10b200cc00b88910aa62252164c0b70c720f6416482c30c0a081c84e403390b202dc1ec886100da046473a81a302b61aa408c8033036e05d44328879096213441bf8cbe90f322e42a788ba90eb23ac2db88e8802f21d400b841f20b521d61ec8207016e49ac161824105d52166430885900d921962f282f92625218e020803f0ce2198c1ae48618086010401e863924460b341ec886310ca170443047cd82ce0c24940478d806a2c5a3bfd09123551d8e0be817f0512027a337c1291455199e18280f889f340a450d445189aa467a1b5c7b30f9a141a195d30509ed058e0e08051009e1dac3b187e503f246841b085ce8123066415b80b8805f15840d6401b8ac2148426f905d020d005600a809102c6006c19584510ccd006e048812f03521d4c00a80910e66471c00d84f9089e0b140ff836b08a219bc0178b230ada2c9a337c01b01222cd42b68b3686d7006c0488b050ac22c1a00dc01b002a0dac27c45ed884e43da24ec4fd0a310b167a1873326ee023a00dc01b02c60b1424e8227044a2df2162c431084e19bc5df875500860b1224ec667238a024200dc77f0036108c01d89ad028a17b40b18667002a13e42fe846f012204bc227803301363a4c43a879f121e1274597802f1639006e3bf89ad028a17b40b18667002a13e42fe846f012204bc2278cff0066165c04d8e9300362db424e850d106e2e1a24ec4310c7a12743e2873523851dfe4d681450bda058c00a84f90bfa11bc67f80330b2e2e24112809b1d262dd401c877f084e2efc41b850d00351dfe04880150cce17b427c85fd08de04bc3cf890f166a00bc591466f8cce024409781b08ccf058c04880cd01962e222fac0cb03610b1639a85ed002a13e42fe846f012204bc01985f5091201dc9078eda82c70b142f6801509f217f40b1846f06d7127c00d42c582c6005427c844f0122199c58280c506d62f0416288e1166d0dae00a8163160a17b427c85fd08de113c23d920316210b16048801502c6199c58280c509f204bc2278427058a2c4428a871d1e861cd4866836b03fe089c5bc8b270efe2e5a162c01502c6199c5828091006600f4162919716f221e45934667802a26b42f684f90bfa058c2378091034e00cc2b0866f007a11ec162933b0f1a2d8433391971786109c9d34667802a26b42f684f90bfa058c237866f058a4cec3c68b6108f602442b0812f16722c1c5e180c5084e199a470d1c720864862337c0910ac200544d684f90bfa058c22785f516262c1c28a871d091a1cd49c581ff1651058e4e588e102ee02440b1866f0ada2c4459b91c70e623d2c93a466f8122005422888e51395058e048812f139623840bb80db002a11444d680330cda19bc01e8077058a3b6c07380f9027e4e2c0368163271a084c4a184270e25250e4a189cb91c205dc00a845109f2113c04889cb019a2f1459a91c70e76) (ReplayFast.packedGroup 6 0x441a506c30d019604d450642958202238c39c85c905292ec67c88370970717940c288bd09a11e3e09a889d0f1e17248a24b77a64217d25aec0dd09492d5e4cf81611ffe3fe2592c0cb145b04bc506d1ef020127f6065866e93c31c0437f8b8309a52666021899893bb1c6c7fc4999830a05fc33885e500f213441f68bbc92f71af43804975a44a3fe20dac13b00822d84190811b045206d40364935a3c61e7a494c1b70f3f148448046bd8afe3fe232fc13b01a606340df899f0241180635182f906a917de38e873501fd13ee098910302010fee2f2811b02420bfc25b899f0cb61bfa002c12f238e1e7c39b80050f5e0fea27bce930e391146228851886af13ac195c13f0a31012e025832b06ae2d5c5a843578ace15845e3432b80962d745e5856d17a5012e025855b03a71ae435b86fa8097012c5eb855f17b1012e30085f70ab62f2c0e9832b0aa2153c025835702760464905848880972f2c35d86b90c0217dc35e891f00963c14244899903223d7a1abc1d30cd2197c30085f709ee12240a1866b0ab6034c0df819101a63b345c784fa86570d5c1958bb0923b01d40a7432b97961aec35c86010bee156c244819101a624743e986690cbe0caa1abc1d30cd6197c30085f7078612240698929031a0d5c1ae8141171d24a635d86b90d6e24d44ee892883a7406c80a818d03222ec45e586bb0d72180435b8f0512ea074c4bd8a0d13fa27762a18bc692f71ae41e2899283a72f2c4ba8b250d761ae433486bd13c228b419a833103a62ddc7fe8b9292eb1aec35e854f12ea27741e5897a92eb0f1c1e48974a0372f2c35d86b90cd2197c30085f7123a406c27b81430912156c905501b8ab604ec90590158c0217dc2444b578abe2d5a804cf4b23f938f686d8e3d0ad238fa802c279255d314601c803518a136261128227043636227f1cd95042e36c268fc21b044e347a7eec34126613f6e0c7914c9f9b0d6c04f4fcba1a22c5274bc13f14053a4e11392ea856b0ad411582089bf3402401643659b5e18f46fc43398a9e405477d412d86ca0ce409686ac98130a7c7494b3389ce2cca5a0c42316812d4e9a1808c945704c438947c5945630245a941b3847a06ca323c40100590f3611d8646875f0ebc1e647c3807a22820eecb6d0e6e1c7c3b081df03ba013c8bd47ad88a610a4064849b0f8a1f0c3d68f431d2e474207ec42f01f9243632e8671099123fe47f890d0aa624027dfc021022602e27ccd2750e5e103a75cc13106263e62106c13f045a0d14501820d1d72431c2d64f49826e3d227d8c0ef24fd23be07488ee9f4b44448a64f9f8d5e4c627cbcd0f0c0d3e1e0e6820c94633164690829f1a5902ae05584a48c8b0bc43224a2d945a1534518450b885e142a496c0d500d9247e48e891f12593e0e01f804106a5343e0e7825300420c2a0e4c1c903d92e1e11d92b692432e1c4904a35894601b2500c5f10bd600f4021848c923f247c49149df847a458a3c7c227026a1e3c1b84787915a1e1c72c459f84c2167c4ab49a59a0e18f468749219afe0974613491d923a24a42a68920923b15442a7891c92fb32249388c3292ef064c0bd4947928e28d450083c51349251e4a3897d0796277a4a3c3c9078e25da360c02900560c2a322c2ef128d175e2eb86450d8214b225cc67f074a12e27c0c2fd03d13de65db8328861333948268d6282cf0c240b38398901f0d8434886ac8367189c40741a5834206940d9811e9ed742741ec8605172e08049354f5d85e221e2747c2071d1d3d4667f92f900d93d062868a809e7b29342a28a38934f18a431289a69e770c740f34f378d521a9c41b4f2b846608c41454f2981d2464278ec465080d3c6e0638eb48cc304b421286609e1f032490c4efb8d1a153c36d4b3d874a2cf2777c5c113113ba62ef85db264d3b8e9a88973078e25e2770c0ed029d3b6e52182d112fd3b2e371854f1f7d1b862a786e30dbe1b843f090349d27085c8704e918662042a747c63124b6106405b83d9059a09341248bd1005a044c81c46e38a9e214481d86e315261b8431686df0d2a1fd44c789f31df6299a746c3bd137d1b8e31486e289e336fc2788aa89d0f242448385c1120939d697087269cd3042c73491fc9c4701f404f46b38d6649826acce231ab215a46ab4e238ad615bc7114e6d97de30d426e8c2c9ccf08c41ba444d897e1132725c02b038e4a7c2014e49941e0e944d84d93866625b26b0c23120c134d68c283150ec21cdc5b648a191423cda68ac8a127251136450844c99ff228492e4cbf9142399a042c8a101093046450934097a322849684bc991424b7a5e2c8a1252d2f0e450927c82bf22840af4bc191423cea5dfc8a121112ef645090b0977722847f14881914222025dcc8a11f952ede4508f1a976b22847c14bb391423d0221fc8a1087d2ebe4508f0e974322847244b9791423ba25c8c8a11ddd20c6450883085cf22841734b8f91423a4a501c8a11d1900b6450802c80db22840364455971e280c6ec84551b9d280e22c8a02971f306460a845318212e2610b82231b252e1e12f825b18092d4e614825d1b0119b633681d900291b2e33e86ca93972d4c416465b8d724a8a1a1d0e32365058633686630cd2196c999415d91420ebc0ae8fcd05f61af42f281611fd6272c266867304620d0c919420b8c6e18bc1054b859142))) (q (q (ReplayFast.packedGroup 6 0x4f45bb4bff95f20dcc08f4bd392ae0b444c44bcf80e22d4a5d8cbbd005a07141944b9b8266049c6564b01a756028a148c161059e2c040a080e10d0a060c5cd8291171e1294742818b02ae05548ed84b11762017c1188f789763280c764837c85231a1407081411ff2435c2658671096212941948b8f08c608c48e5806d007a00740f4922305212e6e0b08b0101c205044cf857d21ae3fe4265867106522e3c11891cb00da16cc45285bb11611a1607085e50d0a15f425288bd013a1344338832920fa08c400e92249727004c6da4a0d81c2160450684a4960305840c280dd0d7a05145808b83094a19c404e832920fa08c400e806c9603058458086bd028a061406e817f0ab6267c5bb8225028a03745c7830d0612351c6918cb103fe1cdc3b08b9311c6030416c8c5f230a1f0c1188d1a972717242e18a8a96ef2be41b9902096031af40a2857b22562e0a35ec1850d0b3fe426584b5271d0a560ca871a82c3058431e82950d7a37ec7af86bd02c218f46f582951bf62c045bb8c1f04be2d7c3428df696ef17947f9867109a203645e94b018c7a058435e8dfb052a08941868d371f2604bc080873712d637c47af89991fe525ae01d896a8d7b0a540b0830d0d7a03845808ae502f205d46128d09018e03ac03980ff0e6e1c7c047844f09492c0635e80e1052a2d7c8d98a0da59a1c0249ac95505a2261a35ec1610d7a0c3469e8e0106121584701491b8ad60c2235ec2951f210c260978b76852b179433681610c7a0b3c4cf82951bf62e4c18481b70d7a15fc3318df506ca3e94668889789b6467a184c63d02c2156c1868d371f2621f214ac99f0ab617943368161052a06dc2c0857d1736435c6fe8e031f4a10cc5808cd4852b156c0b0830d052a1e341848d3d10fb04bc43e430982c20a543c68293077a156c186857b22420c223c9c133086604048ba87370002246a3c6c0cb018e2fe2184c22506121e3409781331a711e3608087370e661c7c3a981b11a7234ec2198eb5000222cc44b8545011d0c265fc8c210866471214ac2930776156c0bb82951a7a342458e8c79093e42ea14ac3bb077a17942bd8ff90cd212d481a4293a03a06120dac63d059e30cc70782931349058649a878d052a0584098830d02021ce43c987370e3e089431e84fb06e20cb42e481b506121c0471a8c33018e3c6c000889d1166151c0474309861a0efc1de84d31fe60c842f583090cca4d9a0dac14302620c3408087390f2617940bc80d91fe619c4268845120361c0467281b52236366c8c58e1a926b1e3414a8131061a040439c8793044a18f45af8bb08f1b0584098830d02021ce43c982250f1a0c2481491da8f1b0a540b08ae5077604c418681010e721e4c1128ff921ae19c41938e9f23920c268058370852b1794336816102620c34080873b0fae283431e82cf0ab6267c0db923b0f1a24d45e78e35186638c4063935d052a05d44d291e30a424d3a14ac131044a18f41868ff305f20a541844bcf82620c34080873b0fae156c91d81b7133e089431e85e50d7a15fc3348663185e3e94063829519c124d60b0878d036e18f4167817902e63fcc33886bd1c6a269449a8e368f1b04c418681010e761f5c2ad923b036e267c2f2866d044a16042be8bcf21ae3fe47d2867119ce3fcc0bc8c35018e0a520b0ca0d02c21e347458bff1d9b3d7c0c24bff8c7a3a2c098830d02021ccc7af82250bca3fcc3388bcb09a200ec213870d01762f4e80d870096bf3fe43388701077a3fca3c6c16102620c3408087310f6628345e983bd16be05f43c680c70e0230023c6c30d0262040439c87930f1a2ffa6aac42d11c51e3618682250e02300409881010e721e4c39b84fb06e20a5419685c919621e34077871b0326317a62dc0d709492ffe11287011ad21aac1b84b5f97a60eec1de85e50cda22f426886690ce2198c25a84b1064e3b3474f86fd1a46426c6aa91bd1ab50586098830d02021cec3f187d70e6e1c7c3988749141a089431e855b133e48ec0b08d5d1d16357c288935d18b60ef467a86f902fa2ff40638b5f098a3a746a78f1b000247425afc0c70bca19b4098830d044a18f45af902117fd316e31e8ff316c205fc6a08c5b05f2047c8e980bb018232ac198833318b2352469082c1237533d61dd817719e603ac2908549089e42ec48e8c5898b704c4112863d061a3fcc5b082f9023e2ffe14a8caa82c304c418681010e761f5c2ad923b133e2834112863d19ea05f48288ff917fe031c09881010e721e4c39b84fb06e20a5419685c9195a05843c6819318b5414611285110af63004063813109f60a541968cb1204303bc08f4cf58ab60c34080873b0fc61cc43a482250bca40741de83bb02ee408433484b5206a35b46b48cf5098a03ac9ae8d550a4210b42a4844f2176011462f80c10e2540d606e866d0af6132c23290e90df218d471150218bca3fe4268857b1b6a35bc6b68cf500de1484075814ea03b17947f9832102fe19c403c8ff909a236d428881e5240d1a163808fd7259a0efc342894d12aa15049a7501ba59a40561df925895cb3fcc3388ff902861794268866501c222f40df84a50306055c5728eb70a313e465e98f5f877a1c02766c0dd094a025c31a8fcd038e2e4402f81e897b30bfc2f284d10cda118c8ec8bb697a73fcc3388b82979726646ab4bc78582) (ReplayFast.packedGroup 6 0x8347c741c387f60a440b083e300120c340c183bd07760c744bd84b312ce25bc0c1863b044a18f412e81c30866170c61790a71b09070e0ff87370ec2049c01b83a111c63c6c16c8bf31862301426b895303be070c2928b7484bb08945f68cb7018e09742bc43fb852217940bc80d90f260a440b083fb01b205e4112863d028200247fc8671065208c45018b6b0046049c0ff8737173638844b580c116a6320a5cdc1ff0e761f5c09384330e02156c28384dd09b63892011d2cd077e027c01181e896d70584148814101b205e47fc8671065208c450182250c7a0f8c0048c9b19c2337c0998433248600ec399870d018231145a9c03d20e525be2bf870092cf12dc258914d124306dc38047938afe1c0496683bf013e008c83e8671203613422f7c0ed21e50fee1fd80d902f205042bf86ff0e023a143e992cd077e134c4f0809f0bde13b4010811e87f705e40a08ff921ae12dc2588fdb023a06dc4f043e382c20a440a080090bca05d40b9866d07f618f41128c33179a383c063825f09d233944718b53084e170c0388e27214e322402183e31b0d13a61b6818701de2c8c08d43fb852205cc0ba81610282002418c863d09d215fc38086ff259a0efc1fd80bb0182031c742818917c10fee112863d07f6255c2e185c10b6e238c4b3896f17da338c22c8fb90c2e33721fdc2250c7a24841fd8e9f11c64afc2dec5c90b7a2a4a274c63d052205840a0831902e605d4004830d22423fe486b84cb096a12dc25884e9009a030406382d902022f8461387390bfe06243d1817107020eaa274c225061a13a42bc81ff11c61cdc21984270e3e30bc710808d0086472c0378bb08af333843c98bec89d308941fd88e30866382c12f8c2e87f72fb412f8cd686330db418c84b10d6e25ea1f1c0d3046201b218cc5e50cda0db40c38b2307f50a4600482911d160c3418c863d1c6a158471b404b9f62468c0258b2286330c2474542918af205f42bc829100120c64274863d195607fc398873b0e921f8c1f1855b02fe4d7467a8d5e89d3032c2bc830d02fe0ef42748700863315e41488161028a00242f2830d0cda05fc1de83bb07620c7418c87010df2156c4cf86b916762d443c081a101a201dc85d8af9171e348c1b9802701ce12dc8888af309a21b9494f8253052e2dac31e8d191a42355c07f81c10e621d9487e4b6b861a0c225a8c6b9223a1b9c8884b3b933e17945ab9063068a0d1c59c90aa8af30a440048161059e15e459d8b51030a0c7431e822517fa32ac68c80c7195a238a59dc185077a1c044cf8b3a96a315e41868185077a37ec3804b3b828a03bc8f380e517fd15e61488161028a00242f2866d0af218f45a88b3b02c2002414885790c7a05dc4cf935d16d632ac186894112da137c1968bcb16f72c249194b6b801218f40b08291059e043407791e7012628c41618b599dde263a59dc51909622c8c26887012556406a584c2310651246e84d84848637179433681770dce03dc18d84b3227a0f7498a45798bca19b403c829102c20c346fd870103a64b341df809f21c62c8c95544e98ab621f2148c009061a0a442bc8e8a85230a440c283bd16121c02148c009059e0c3414884e9134a3a2c06593528af318f4718891b1c6913a61488b0907c73d7c0bf429180120c340bb80791ff2435c26584b5096e12c414891cb0c7a13a474583e31c4d13a631e8ff90962435c26591cb0b6612dc584800902c20c3459d84e916b20f8c6558d210af235721f1c225019604bc1f14b599ab2388259dcfdd13c12c260048584812704f404944e9861213a22bcc4dd0b4a298a274ccab1aae3a8c6ae80e909ba4692148c0411761024e1a2811e8013058416785e5061a123c14883bd07760c7418c8009034e0504070817902ea19b404984ff0afa1c045c78e85094a39e4227843d16122e6c331868b23b6196c2748b59126a4e0c2bc854f269d2c2659d8b6b1ec22c245bd807321512e6e00480930afa058414881410bca19b418c902b0a31024e148800902ea05e4070816102820c741dd83bd061a3fe486b84cb096e12c45ff8b8f2396356c252844f18421bf459287370e3e2e6c11289dd0126486467c4c21a3022dc494a4b9b818e0b647368950964b04045b6813319cd27765f78c2518591286227840281270974049400982c20a4418e83bd059e0c340048701164a2e6c25082251962346c6009371006e049c06381dd0b8645d2250cb9b02c2002414883bd09421c04592831d059e0c344ee822518be346c6009371018201c4046871d0e6a1d7c8c380fe9737058400484a1028a2c2e2f288bd225927760a287c306e62c2c0be819301de27722d8c5e5117a2c2c26844a18b62128469c45b182c2002414884a30b620c741de830d0e022c945cd81010e6e35a46588d1b1802031c8d44b25861a2c922d8c13d0bca2be4266837302fa12c481044a3917a132a004c16105220c741dd830d133e128c24f8d5b0af605145c78c211be237ec688800908f611f461a85b105b225642dd895c8013002406080c717b900266cd80091962346c60090ad11c537ee2ad83089be3128c2bd849f0ab60eec1868177013e42ec037819d0612366c16c88f09b3732c48608c5e984330845ff817d0042027a6adc49f1a73499c7fc4d23827a2ffa656c5c3214d30d66888d5b1962309621388e29843)) (q (ReplayFast.packedGroup 6 0x35b462f8b6d208636ca4bec2e5052e3904186812f02021cc47a5887d08a225f42b68cea98ef311406a8093188f0d5c2424c4598620014261830d001230d66998de71bd215840e34c3181aa00147664c2f9a5a328c5f2c43111c51e4e5f6812f10fa04043988f4b014a1e4c2b3856d191913de01a8be5195e32946d9813109ed07a66638561199103560028185077a05f40498009133e03540f44bf3861a04bc080831d8e6e04bc6ee8c1d199610c401b90e7208a089c6bd831d1b610356288803d00da035405d87c3133e05f48f3855b061a2fcc6978bf71a5a328c22b8431024e425424d4bf3861a21f25e7c171089b12cc226853683d307a45f9855b179e314c6978bf7210e34b25e7c30d179d2fce288830d05ca0bac05d8bf30b111dee07484310ef530b62ad804510fa32c46b18d3d024e03a41138c2788621c4a5f9c2970ab61be495c9233204221f45f6cbed18aa316461d8131006e2db411384311fcd2fb658e8b8316da1cc47a580a697072f948438cae963b2ff4655927121722db23c9cc45190a49dc643446787be068a0f4c55b061a15ec26181c7979e34ca002c093000a071c0a28b92838f00141b8800901261e4c58e93350bca0c9c0f481c708ce2e4c09f8ddd1a66379c66580cd0ada485a233c66d117a119c26886692369001600480930f262c7499a830d000a05145c18177063a22fc06e8a031a6631d46bd8dd5025e02fc5904b83812600140a280090f262c7499a830d16ea2e0c06e8bcb8ce22e6e5e5806c800b00240498793163a4cd435e8177117e00242f288bd01ba13442528671089e0c9c74f8d331ba2341c63a8d89085a02fc0024b1d9ebe2c7259dcb3b1bca159c6ec4b3b8ada15846ed4b1d8bca19b435e92330e02074c9668b2321c62ed23c9d335012600242ad851117262e6c58e8b3b02ee1e4a59dc00901262e6c58e851106fa0be45e5806d01ba162258ec51106fa0be41968b93133e156c99a85e50cda15ec5f683bd02ee1be435c84a316762f342098b1c97db14441be82f9172605fc1948bed0df21ae4351831b23012fb62bd904f09a52f6e26f91b09737024c2888b93133e156c99a85e50cda002418686bd077a05dc3c98b258af62c9437c4b93807a03440364b258db2156c251891716122f3443e8c531a5e34b458dd0a11a612c2635c8121023a2d443518eb295b702fc6444917a0d2419463746ed8b762b6a1b8c03d06e11af61908f811fe517465ed8c45243a311a049cff90ce200241868093038a0ef42438bed0e0234cc6f18de7025e15ac0808a810e6e3e342e08761063a08b45c98d7a894706745a881a0890f08bc1198326838b2c247f940939ff212c425b8009061a2e6c25185d10d7a07146998de31bce04bc2b5810115021cdc7c685c10ec20c741be8d7b065a46846c8809312da332a0e2c5d11736128c35e83b11ff212c433490d7099644842f2866d05ca130c17580d500b602ec06d817d090e071471e936d1efa358a243c63721321bb495882b32396121a0e2ca81096244845f981c5123e33b461c8d6f0b96172487341c5896a19c41868157172209240e281d1063a2c6c2018b2510fa113c39b891718bd07160e2820106fa0c9a5f9c4b1096e12d408f811d1763432c7b546bd9ff219c42658bb1030917465cd858689472e6c004830d094639046998de31bce30742b5858d818a21f2251c4cb00120c3435e81771c8216342518d071a66378c6ee88bf1dea10cc2b790bb0e6a17422c6c55b0b1a36d403b87928d7b019c7fc867100120c3435e8ff306522ed409e9255089e34cc6f18ddd086615bc592873521f12f3e09781011d5a2f3a590c10116421cda5cdcb9b1ebe2fb67fc84b509964bc42014bcf8356031405f8bde963b328c58e8c40979b33bc6808c9720ca485a5cdcff90ce2132c0c28b9b17632ec45e5c01d20f92ec625a806d0136100a5cdc1850d7a132c033901b0b0a1c025c9d1a11b212e2667e8d0319f6340464b8bf10072086407491be901306ec0de806c8a6727cc54e8a45143e29d44c788090a8a14ca5bacd331bce25bc5b5c56d1bb92d4e771937e92f700f44b7cc751a6602fc43e49679baa332c8ee8de8917f34cc6f38ddd0ada1e4a448c55b0f2731d46998b1d1a0d18ee51f854514d916ce06e8b928af3150c71f44d7912212921fdcedb12990f8e168898e86e306d485d430990de0b444334291983e31dc5e78cd084bb18cc972425b8afe0612040c03d0102071c5c8420d8ce23fe20efc13122020dc20e1c0c118b106d617f8671012e2eda0b0cb89061234dc6558d21066613ea018c57b1ebd0026167830d02c200241f181c3134a00c431e8c3301d6031c07f87370e3e06d48be831d26d500c600483e3059e070c4d2816105220504186817901b218f411280eb01fe1cdc3b0803119ca049c0ef820d0462280c713896b0182322401e9224841b383c1068d8683bf18f40e180090062339401b829102f208941f182cf134a05840a0830d1ff238c43388433117e0ca4060823116a63222018c30d0c7a070c00483e3059e269407580ff0e6e1d8414881791c1e03640b0803f04b6077c1188d611d2e25d48068e1b1c4e198c8b783831f1e16cc01841df9c1e0ca458381df1b0d096e7fc90d7099612dc258914d012606348e58484841b096c8c28b8f1f1d077e17e825b230a) (q (ReplayFast.packedGroup 6 0x419c68245ed82ea0ef4004837300120c347af85ec86e71c0460e43718046001402f806900d60dc41b98183038a19c417f8ff90afa06fc2528157176d0dce002802306e2121c2f2866d00120dcc4cf81b70b0215f47fc90d70cd219c425a8fa50d4a0c9c11486848d4b08b4342d09b12cd12765f88c1718362fa421985ee86e700140118371090e01a400484a5089e3d7c1b9448780d2017c17284870c0619c417f81751ff215f42528845176d0dc6109806b004600142f2866d00120dc40c181c50cd619c42748ff909a2127412d86030a92377463a8623a10e379a301c22f04660c8224ec6710cca060c035806900be06fc0ab8bbd07da1272250c1ff020204c465e444da0121cc21b8c023000a1794336800902ea0dc47fc84cb21ae19a433884b5096211340db8fa5094117b64d280eb01fe130e39b871f0c01128610984870a920c3426180eb01fe1cdc38f84a10b1911367fc8671090e084c0048f5f134a30740228de31bba03ac8df4371800a05d40118009061a11344cf81b70afe0dc42f6460198ea37742fbcdb31bcd0dc610985e50cda0c34172822f046608ac24382970cd619943388fa509a2472c2fb837101d603fc3988f4b24e2312464091dd192117de6198be301862772226c00502ea008c004830d1ebe11342f6c9a51bba31d460e8de701d617dc6d9444d804608cc24382ff05f217b4277848486e333e46848d0d06e211322f6c045042601ac2288ce517de335464e80c9086223ea2c6c5151e1e31ba2a4cbdf182a2fa40618be48987312c64b8d0117e202f45f2444d82622c821b8c0bd01923132011c00502f2008c106c685036b2b947f9857d0419008e00280d902f200c40da92cd0046027c19480190ce225d20dac031000a03640bc81b503760dc45e58ff886e300140dd934501b2002418ec57f140601b40e3c03f12cd06d60028031268a05cc004830d0e02269407580ff0e62024e7a580839bba49d463a4031800a03640bc85e500be06d40e2400580120c340498005010606140be83bd006201fc5e7806f038e0c742ad857b06e211ec09781010e621cf42c68be91836304c26f88ee86e30024699431d830a084c0348009061a1294227847b1ebe375460e85ed1a65071e0028083030a0ef4018817d00fe01bc04982130012071c0f0855b030a05f45e7830d18ed07860f080c5019a30520f0cbf7019234b20e3c005010606141de803102fa01fc0378093179e00247af831c80df017c2f2866d05ca121c335867105fe2edc5de84d107de188c15d4031810605f4002809300120c34018806f03c20dc42ad857b038d0dc6002808302fa0614018806f06e20786077806b05ca121c17c81e1133e047a037c08302fa024c0188185077a0014035806900de11344cf8589204246e45bb86f905f21a8c64292e8889b06141b8c009061a3d7c61a406f810605f401880ef000a01ac049848705f2047c4cf8c468063020c002809300120c34037803106e211342ad81c6894721f46518d1d1a26238c0e085c32125113603484a5089e0dce63a920318390dc6002808300de05f402f85e505ca08ac24386650ce20bfc17e84d103c2267c8e58b9702d90786335806900be129431c81e0806300c40c241e18ce22f62037c083030a0014049800900de0dcc06a8213061a07845f98c2e83c303541198c2c81ab03541b881e086e70c345ba830d18021a944be406f800a084c004830d0946156c0378233122e31da037c00504260024186806f122e28b4617406f810606141de86f9076205f4002805f061a0b94243829708ce199417f844d02e201bc3c980d506e5128e0418ecc86e72fb41b88b1d18b10dc606480c317b907865fe80bd18b1035606280cd017e2f82041c00500d601a402f85e5094601dc1b8808301aa36d426884b709622e445ff81e1064d0356041800509460dc424390bb089e03540bb809300120c341b989a501d603fc39a8d331bce37742b6843121f10dce06a8177089e0ef403580690bca19b47af855b133e1be435c8b510f02130c1b98d2315e612dc88884d10dca3ac424144c38bca01ac5a88487061a0c9c1148601023e039c07f873b0e661f8c3a981ad03a334bc6778d3101f314842a44083800a128c1b88487217601dc06a8177077a01a402f80930bca19b400480f903c20c9c11681d10be6180c2fd86050492020c261847b1906259a261c487077a1794336800908d6430c26185890b6301ac2288cca89871be4373819e81f32e4426880f90c8d128e00280d502ee0ef40498009098625bc2518c831122024c00280d502ee130c4b785b10947002445f83bd00d61794336830d1ebe267c59286f906e6128c5ab496f898600241868c311616156c4b74c8584520c9a585c009000a130c6188c8500d62c2c0494c85861a2dd2618c00501aa0ef40498c31190715ec3804c31898600141098009061a245c618855b18ef21f46174c31800a3d7c06a44c3800a01a402f85e5090e06d633881b524b2134206ac06900be07140da8bb4800b024c0048005030a05f406a8c311d9a130c5e7928b063b0c346ee8d331996033418e8b6c979f01fc01e83b101de479c0c984ed179d130e01e88a1098604fc6998de7183a332c6f480c524ed31164b58dd2986303540028093001230c46228c77061a2dd417580bb12fa30066b18c011962) (ReplayFast.packedGroup 6 0x172c2e285bf15cd012e61984bd191100c68c9808d00e231fa011c03d1259004e009809e802f01040364009844e3552002c0050776179433680090062005c07080b5036a060c795814100463fe426586690ce212d47f884e90652100c036886308ba00f418e82e9057209ea011c14101c215f450187c3037e2e3c18c818b244649ac1744017800a005c7fc84cb096a012c00283bb002e3fe4338832903c6020c0e284cb00623fcc0a0806f096a008c0de8a03036e060c86b91210bca0ba47f883af0bfa4912041c03d0bfe2e42011c02300974b4c20140238776060c797826b03163d445a690d30805005e01880050012050c02581b7037a15fc00b80231012280c0e34023877607940e28b0706420be408d8b8f02b9005e018804b0afe06f40db855b028600141dd860300462ecc50191d700260ba40c1803d003e020c89880171c6e38fc6488c3903a603242a44083877617947f58ff302e219c47f085d4809700c40a18005077617943368009041a020c14980930306307407f81bf01a60bfc261837d237203bc885804b068a492c3768f4085ff00c40df80d3000a0eec7f98b6109420be408d40ff801208341498093183a00141dd8183006206240c384c2812700241068293010600c40a1800507760c340b980d9134a06fc07580ff1ea21cc401e80928527020c0188143000a0eec06f8f2f1406008c0c181890909008e1dd809d04f2008a041c20d0062050c00283bb04aa0024186806903ca0714301828b06420be46bd8173171e16c46838d910cbe415479c8082841b0c1c0024031800a0eec004830d030a05fc04e809900de00c48d984a50ab6267c288829316ee2e3c0ae8a35004609e44bd415d8776095400481e50c0635ec6e08ccb1a6a3642037c09d1a7100c600283bb030a0efc018803d02ba01bc2888b9303ca07143018b072422199417e8589010300f40bf86f902be1bcc0cb931480df00c401e80050776061404a8099013a00242f2830d060e020401181e304f22e442688617172604940a2810100de1cdc0278d331bba273c6ea4081800a0eec004830d03ca071430189991a6637746bd8dd5025e03345904031806216240188511133e156c00283bb030a026404e817f077e00242f286f90d720204011806d003e17543388ff324660c6c4314081861a084c0f286030642245c1168b77094500c600283bb030a026404e8009061a0c1c018802304f22dd2037c009061a34cc6ee8de71b6215b4113878e8047179419483210ce2051401184d080630c343018b7480474814036400580620014011803d0bca19b400480b500de3fe486b8669096211ec5068081036e20247d2848712cd02062f2806f000a008c0698031141a3fe425884cb08f612dc33886690cda00242528463236a0204193939b1a46259a037c031000a008c069803d0012050c2be88a1037e12940c692cd08f602cc037870112cd02d60bc820c806300140118009061a02d417f80310b06034c6ee8de71bc615a42188133150204047c6873b1d0a1f5c0c68507037737a426d8cca80630bfc05a80050046034c01e8371037600c403685e50cda3fe433490d7096206dc7d284b50ce2132c004830d042607140ba849d0d4a1cdc38f850b045a08c48e583730c0248642c685ed1985180667b8c972352340a2f6c58d08ae331a285c30d0d4a1cdc38f83270452472c5c4840306e647c2018c2ff1ff219c4002802301a605e40188b9a86e30bfc86b800500462d7c5b8837086e703242858d0085ff001401180d3007a050c17f806c86e33d7c4f042ff816a008c01e8005001200c41b881b70afe30741b985ff030607145de82ff05f612fc0b84373801202d4002830d02ea269407580ff0e6e1c7c1b9458d824e238c2488c448a1701cc02680c91bb2330c6e988c51bb50dce6ee921b1bcd0dc60188213000a050c05a802301a600240df8189031a060c7af8c1d1bba332c0648be4816b001401180d305ca0bac30183bd016a01ba0e9c431084e389a011c023000a0dc49a281d317820c76070800906320dcc18e81bb0b02280c0048966863b0384004830d094a113c18e8c750a2a410c352437380120dcc2c08c1c86e7038400484a5183a0c7696690d716be1bf40a08a0318410c66070857d094a113c966837324061c0463a41d3800a0dc49a2802300120c3418e818303a63fe4258836d0a160c622a4c4571e8a36ca285c0090b1a3fe4258836d061a1a94398873b1e961f5c8fe8c7118de31cc620842f026615a447185cb0a150c6660c8c15182e152435284310ad204cc2e58f5683a7008c18e8183000a0dc49a2800903a6267c12d836d098630720e9c0050286008c18e818306e24d142f2866d0012074c18c8b8b09d1163605e80c918dd074e004800500460dc49a2831d030616340e984c38c021c7439a81ff19951286004830d098612820e9c00502860dc42f2866d03a617b418e83710d791a16218822711c517b69198b230a3116360a185e50cda2bf42748549043608846058e9f18050c760028371268a008c2f2866d00120c340ba85ed133e06ec0db81bd063a3fe486b866914063e9435287370e3e12743428c4b18de31cc22b858c8d0b1cc439e80bd0d0a330c6eb8b171ba512762ad849c8bdb00140118371268a17b2352c1ff020204cc66246858e6e1c7c3988f4b1b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf415d8b93156a067c0aa831d0059073e3c08837262102563c0863725723e8a040c081009e100404b84650136027426384c5000a1c04927817707720af4287809508c211941fb80150d721ba4373929f0ce6073c12982bf09110af623283f7002a1ae428c86a10cb6485475b86e917a24a7c68781cf055e0afc01680e7025e163406591f88103013c20080970136131c262800521b2020428881c506ba0af21c8c31107a90d761bb837f171e1a8c1ae805f17a10af60278005098a131c86c8081038a1e0428688370a2210042348461012e119404d809d07ee005435c82bd2522068c0cf806d02aa00b415d831d863a08d40e481d11c950c761fb80150d7207340e590c30dca4a7a15dc2bb05c90af604d8ab4838b11a404b809d07ee005435c86e90dce118c94f867302fe0e440e792b107be094a040c04f0802025c04d809d07ee005426384c50d720014040850f0d42196c90a84fd1d6e07245e886e914064a7c1c88d0f055e0af419e82348103013c26384c50a32051404e800500d607bc20080808387070c48b4081824a017404b8465013602743808e41249e05dc1dc8081012b1e040cf88371569020675283f7002a1ae437486e7253e19cc0e78253057a00b415f831d18a2039c21890650e25013e0e2850d009e1e0441b857b0c6a4734241404f898a131c02781c50a1a15ec24b80950dea0fdc00a86b9000a1ba437386730b3a05fc07b839321f602042d885bf808612122d8c39302be0c2c1ee8170867b0cf41bb459d8d72152216dc0cb05b5166e0d587530e66471c43e8c990626325224bd0bb092e1e0441b84848b1b245c27d4497800a0fdc00a86f5092e04bc2ad86b90dce118c3398bb500d202ec7dd81ab0ea61ccc149855b025e2ed405d91f48a973c043a942938526040227dcb3b13aa2f32248cca51952327c650832f08270c4c27d43db99564d748ee8d56809f1314263804f038a1434288857b09220b3c1fb80150d7200141ed837706fe47a47218231082648421edc4c5098e013c0e2850d0a2215ec248809904d60f6c3c0883708260df40678f93195635246a0833123a5104e1fb80150d7200141da85490dca100c33986c10c7a0cb42098caa87b71314263804f038a14342bd849121f61bd416783f7002a1ae400286e90dce19cc2a4817f072603dc040830b07b60d2496c93150c7a057c51888568a930fdc00a828904ea473430344918dea0fdc00a80050922125e1bb8ac90d4640b41e08bb4892342ec0e182cf1d4a12443c0883706f912461fb80150d72001437486e70ce6118c0bf839307ee005435c9247080612fc36092d92561118e37a83c1071b1ae4373838d0ce50df631e8d57184a32aa0e8c6e52185071638084c5202a185c87186a109f9070e06781c2809f00140e88213038a14442bd837f04d6026406d804e8563026403641c5917a1c041be83bf009f013c0e2916d1d290746263800503a2118c2bd86f50562328c69688e30846185c69542b18562036c5da828104de0fdc00a86b90a91118e0e888bd0e021afc1be8d2f194634b40ff88e3092e124439d87e30a950df606d837c83a302ec8d984c7000a118c2ad86f50b1a34bc65189171a5a07fc85d84950e761f8c0e8854b02ee349c72492fd1e06460a2c6c0bb07ee005435c800505622ed413782810a93473486f44f79956350468c8d351a41118e05d837da02a1c02005d23709ee002a046cea5011a04ac2318d37236634ec06b920918a9023601b8acf0016357c8d980d7011a3172005c7110e3a11648e8800b1f690236038871106fa1c74168808c8a1718ec541408397ee34a46518e9d010634b227bc71d21e913a621684271b95130e21888e317d2238c5678cc083bb089c6618c1503ba35da1b2c48f06c912f624780c9185d12de0e481ed0947166c33944a19d5e362224ecdef19a210b411288e28933123c31e8c2e86cb033465e8dad24ee0d92243c0b508c6033431e8cbd1ae200dc3bd44638c7a34920efcea503be3462226ccd11bde35f442c8c1e875f04d41d7430f861e0f567ac89c2875f32dc6028d83006e03a4062842d044e1c4a0efc31303bd082e35c91cd08060ebc303802b0456082a1d7c6b9239a100c30386c10dd20d4a158c2b104190df63828f4b24e10dce74e88e3195508fe30b83ed1d31077618981ff03ba1cdc305859d0b6e1d844eb8a1b047e1c2a1b8c5a513550c768e588bd1aae32ac69b8d191a42109c0ff88e306260ccc8628738863700ec01c8cba863300e401a8c3e83a700dc0e94307808208ac0364293852632cc18a8ccc858b21d418883131a2d0ac633686b902ee09f417290bb078218dc158903d253e2192024c431058a01241138307044232ca183c1ff0e6e0c1c8228c60860f1ccc3a981ab089a15b461142c591c60b141898cd318862fac6d980351ea90b164718be7187a32e422b8035058a1c3217fc48f01aa0bfc0ff87370e3e1a1469d8bf91b66315217fc48f01aa13dc61d429386220c4c65a426b8426005c68f420d84fa0b9499a83c10c6e08ac12583d505990796069813b1edd078e8fe906717e1074e01a8c3a838f032405e8c88838b347410d8c2e837b01fc0cb8170836b12648cc4033854a00ca0aec0cd15b503fe2148722816b04c409781271949024e21483fe801337346d480091985020e0958ace80df) (ReplayFast.packedGroup 6 0x1b341ae9215036a20dc1a18519252a01ac31a8e43025e01bc0e980b7041e0af41a4435d89a2473c26b41b58e02013c1df8009010602343c08005242a20dc1a18519252a01ac31a8e4303690d268cc85bd12323c445a780c50ac2306a0dacea50b7a074c05b820f08c2124447180c70f1a0b645fa8bfb06620c4c49e408d8e020efc1a440838012013c38083bf069206d42398083077e1e0443086f30c6e0afc07a8bd281073a74041863d1a9e2ff465580c7011906d61df83490f02485441b8519036a04941ed835d16750f6e54085c114f50d26720834886fb466431e8b3a836b3a9418e837d018e06d45fe4395804a4aca1a4c2e50c6e1bcc35085188013013c380800907720612185c54107f50afe2398455167628fa041cea503c2020c692407ba57e3a240e683490615002638083bf0d061b9c374804f0d7200140c2866d02fa0e8436680f7028e47641ed807b09a212c425991cf02e2065c97d83dd09ae11cc06a82bb06364afc7dc83951d4210d4004893526de2f4c15f858f0c16189c168894b127e19144ef4009825e0024261822706c901ee0be866d0d72476407b8005098a430c231817125f60f74687807b0c0e10f42014463a25e14da1edc66d0d72207c17282af08ce181c95884b321b20e468e684d086bb032c0d4835b844a18f43a987330eaa07fc8668cde863b3a9469684bd17ed0c3e5338a75095214ca162d36f057e0b444a6895d138e254215fc98312fe271c4c7429399562e0c61d41d383a624c42dd892e83d3196433641619226058449141d38b8224ca0e7c65d10c905862a2892a813715042a38926813301d4580407b8b323da2027c04f000a01ec0a28ac9171e0ddc95f80990e0214342bd809b057503d62e08f5281374ae493791828133051434186f5225901ee027800500f6027404d809721b202640bb886124da1c042ad85110af605845c991810426207c0cb91bb05823c0c0b8802703da073c09780f5205e0a4a07ac0cb019a36a46bb830f01e9073e0bb8005039e074c15f89c31eb207a46a042bf82ee0b120f4c1771a7e0f6c65341d3819e0b6427b41cf9a4e0e44692416182ee49b495e8700813301ec027800502c2026437a863502fe02741e088611e0e3bb48c1409982c200f403d90d9012e027402786b90e021a0c30e886109a219b433884b1172218d421e91810132181c23582bf039611ec28c82bd0b6a0d640928d89039e074c8cc81e917a6170c78841e989d2238c0f441d3819646640f4934f2552074c19982db93e60b5e2e089ec83a733ec6c785211b19073e6c482bd08c2353418e82d905aa24da0b0c07b21b206740b081cf0ab615ec37a81d302fe0014106812f010206ac3a98733238e07fc64d41d3a6ba357c3cf8cf2839f067403d804f0e021a0c927861d0772134425886710cda218404b86b90a3201745c88f170c6a46041ad824903960d641f0416180f605840e781d284d7033401b812923f616aa0e9c48f0c7a16320e7c48f013a455c1724161891e067403d809b009e1b6400281d3039e10a40b085110dea09ac16b81c3016a0c7216bc20d02fd058624781cf0852074c04e87010d06134405a84b10132070c19e831d05ae23c204cce410a3101ee027800500f601dc06890bb236609541df87010ab614445c9821302c202640bb812f10c239f48c0881f032e46ec14b8f0302e2039c17082db11f223cc48583a51b710b86066927881331b6403d80d1236642ec1df87010ab6058404c82e102fe0a0c09781ab0ea61ccc0ff812f0b350b8606580cd1a0237646ed85210aae1e9c400416180f642ec1df87010ab603448d9804f000a0b841ae817702c20c6a1edc42911c505861ed8d2d195634dc6a082d50622474c4b8816106620b046a443db819e12546938d25062226c21aec2e100f642ec1df870101a246cc02790bb01a201dc01e86b902fe1d8c14182751a2a12041ed831b019e12546948ca31a622f6c69542e180f642ec1df87010a222e4c068804f05c202648dd81c590c2460204cc07b217609f40bf407b80f60714286857b01320d74097808102ee156c00281ab0ea61ccc31a8489088a0aec34f812f12363abc149c1ff052511866928ca3128a347204cc09902fd0c6601b8318813307142bd807b06ba0204230809904aa067437a85110a1a013c14183b509f6121415d8a030f02084c1e1800508c62ab473d890b11e6409447c4463890e1272230c19d038a1bd42bd807b06ba05fc0408005078213ec78383d5921217045e94393839a00b21aec04f038a15ec03d81c306350cf66778c53163634ba18ec71311c603ac649431b9d4a12641b941c5809e1c0434183bf038a05dc26891cf17690716380868316ba013c0e287810d721344338866309623e2424241c58e02013c35c86e9077e1a0c33684d10962438c71186cd02fd01ee06d91b3038a1e0403d83bf0e02143415dc63509124cf4242407ba66a0b94957822b0c6e01ec16641c581b646cc37486e7038a0efc380850d0a220c1c15d8488857b00dc18d42bb888a246a0e7cd5318ae35446a790a119e1071637480db23661952040c0cb122d013e0278401012e026c26384c5000a02040a2835d07ee005435c86e7067a19ca040c04f21b210042348461012e119404d809d07ee005426384c50d720014040850d0a2207143c08837039e)) (q (ReplayFast.packedGroup 6 0x441a046c55b016a1bd40ad85f925b20c6c0d5875502aa0fd430285f10d723a0c344808d0dce068c24085bd050906f637a857b00021ae434480490d3e1e0477680f7037a1222149c05d0a2d0a46110857b00020a420efc271051209d411081df0d3e01220efc0010dea1a242bf86b923021ba40ef860700923ee423f819d11f90a468ef840707de4d22033c0670a2d0a166c482bd0e2109fe035851684e308842bf817c841f083c136d0410a2d08fe25f8394846b04fc81042218002144a107c2b3056e4afc15d420d844e08941108d70841708ac7c341ed896612fc86c85d483d317c480041e18bd64c720efc13f16a1077611d916283a725744a4906f129502be1f1895c815b35cc1898da2800302b4000857f028606fc07080d30c6a02bc258870109123dd434183908393150453b41c593520ea44a440f59eb241d206ac5f125c502b6000857f0e0202bc25886a1015a46dc34180d524da185c26840d5815e12c435080010afe1c041df9301015a46dc34186b9000a1b341dc81e909a2196c90a86e903220f74687860708ea3dd430b40af800215fc7eb40ad8002050c2bf80ad06ae06fc07080d3090902b6000857f0286063c0e4404f9b5e33f463590a11b5900560978f108003001400a800106ee1a8c1a09180802b0014000801501aa02b4057850d009d02be00280ad0002005406a86e9027e447407780f51ffe456405740f5800203bc00280ad002a03541eb80af809e1bd40be817f05060f0200ac0ad000a02bc00a804f809e1c0200ac001027e0fdc263801501ea485458440f587ee005426384c5015a1ae400280f502fa05fc14181ed096e1b9472540f587ee005426384c5015a000409f800501de056407a9021063e196a07ac001015e04fc08c8518815f071428680ad000204fc00280f52042047c0be817f004e02ba07ac1e90a1a000409f84c724de2c22056c00101ea0774056813f03be12c40e984d083bf07a45a881d38d061c0207ac0ad03ba1ba4000813f000a156c286857b0dea4474013802101ce03bc0be817f03c2077c0e98121257e06645528213041603d4040927881eb3a7407a8d3705c6070c43d8a2a84171b6431e906524f20cf20f0c0910419074e88e8027007e077c09083df07ae08440e941df807e0d3c8ac81d3846a0ac41e0400983a600241898d7e83bb0714056c001027e035405686f50393485428c41b5a5fa056481940ad8392000406a8781027e02b497e815902fa06841e8824f1e0e0b9416e8b92815b06d405641d386220022056c0050002035426384c5027e14642bd80ad07ee005401f86b90802074c04b809d078205fc81086a317a219ca0e9d0d302fa390c81040ad800204fc28c857b000a03543c081c9098e02b40bf8193057502b63c08837015a49bc1fb80150d72047c810911102fa1b942a440ad878202b45da41c980020fdc00a84c7027e2c240dac50d0e0106c69a592a115d103d669b83131a3103561fb8015098e04fc35c86e716a24444599850d09d61c6c14a819902fa22f4242406f8cfe14c2004cd7d062a37aa000c005000200240a2823106fd002603780090389013e34183bf03de1344035912a80131b9c374806f0002013c00280090ab614342bd86f504b6073c7578359000a05f435c8eaf257e03540cb82ba81ab00140be838f078209dc030831b025e3abc0f4827107c20b1c5978d89057a16f48a2408d83d642cc251406f80de020e3c0804880f715ec1a1406f809e05f40c283f7002a131c26280010d72001437486e7071a430c07b831f07ba07242318285256101860ef80d4809303d48c48a8a8003000402480050b520dda024c04f030a0014000814515922e3c95f804f00920ddc95c86b900c214342bd817d23760aea030c005028a3c641bb8ac90e02146434183bf0d9a12c48f484d7232a0afc49a837d11c901260a286b907ee13142638015030a0ddc564837f0d4647a402f86f3205a48542f585fb0a32220437a83c0800301ec02480010f02020c2bd850d0ab6013c41b808d025e077c0d8806f0eaa018401d81b480c318f404681df025e06c41b280611ae901be3ab806f06b631120e8c129026a2fac6598ccf0b3e3332072c41f26910126024807b80020712024c04f02fa00043c0804902b2074a024c083009e096c37a8005078209fc13690bf07ee005435c91cd04160744303400b88b2002a000c6e701061bd42bd804f000a096c0be838f07820954000808d03be04bc0be838f0a2214342ad804903ba01ec1098d89008201b40728e7d037a039c8ce41dd825e11341d78061036101ee097863d098501260be8147071e0e840f486b9000a13142638463218603dc176807b106e06f402481df025e0a440ee835b0355012609781df009221f20efc0cb03c103560f080cf018e2ff2046c31d1d4a18f45fe8d371956031c0ef85c911c5000604186f5000a013c12d817d071e0f040f4857b0a1a156c40f827f04da0354046820f025e03540d587530eaa1d5c7a18733000208fc226921f075d08fe09784311d26411490b8cb2800300dc01a80010ba1083e097881f071e1b9c37486b9098a131c231823f25623ee41ee81ab1d021d5418c81b580de16f4388408d811a035417f8d37044e0dca046c0d503d21ae411f8fb900de0a4c2de88e281071c04341804f0012020c0468781030a) (ReplayFast.packedGroup 6 0x18844dc462f8d1a1a5c4f94289853a18ba13ac2750512181a323c0af152d17be21785ee8b4f269c77386930b4d19164b98ac7131d18ee33f8fd08c5f0a8c63340fd8ade03f2310c36113d5187e50f836113b5182e522836113c518068b48c6c8bff1c048f045fd8e5647f22fdc1d50c2a09a22f6c05f00ba0dfc7c1453d8226199a1cec3c9073a14f22f1cb9920d5177e54881f3131906be254854d035d175e33d880e8bab1ac4316823910211746346867711d1172e9b78a72890f12a424345c59366295c1b089e48b874cac53a93292656299a2dfc04f1b5116f676d89648b5706c47ca433b83e60f2c314859105de1a542d588230ffe1e2426f833a8b6b26dc4f4836114e9163634a858c8b631a7447545ab8c5a0f2c177869b0bc5163634b858c8b532d644c6459f85a2260a2cec23b047a24e21c6c5910719166e11e83c90db9077e86981de8b33090c889458d8d1a27e22a4c67714490976353825d1d1d0cde17783368957164c2558f4e896b12d47f7453781861f0483345359c26336426d8e168a6719fc7cf453184964cda28ac93514fd144e50b8a850792261a250ca291501127624e855d0941144610c82231b21143e0d180bd18bd13f69338ef289f701245449363152d13de11881e689d3090444444d7971e426a044c24d011112862508de489870be419244bf81d62e0496b44bd817a0a4c8a8906686630cc45be44b791e6242c1d288f884f719fc178870a84db09ec13644b39c7633ac26e8e288947033433744a19bc215ac698449d9bca377c2b28d2e848f1cd407d42438cc613220f4c62103d23bf423882470486191a24cc5e5226d125e05f8b00892b265c2818994892317cc16344878c4a39dc29a446b8b1e1ad417887f91cb111a6234846a8903185c88c416f82de2e82239c6b51eb911862308e111a8a15bc706446b88d611cc2b285671c5911ae6b28d6b0ac6357a234c46b08d11186230856b0ada382a239ce330ade38e2234c469166a359a235c55d0ac2157c6ae44698ad615b47174099817e0262233c0ed1ce9118e4db83a912a511866a185691a8111562c7860b106511364db800514e5110e5418a17074a26e220cc9eb20de285a1fdca9713e20d844df43f5a6fe28544f4811114e90fce5718a33022227fa1f7cab90a822a9a1a9c3d906a50f8e4278f6303b3076472c43e1a26a397481d43dd828a3c621edc0dd1f990f4671585a51b4105860b085430a8e28f21d7ca1d20de27c21cecf271b750e5601e85be8727153c71f4391a26a254a1c7c6c90bae1b1a1c6c6b10d263ecc78f437d943a0f244c643739e161b421b2cb6715090d7628a908f24e10abe15782b90c0d0d6e341851a8693108c7cc434380ea0c7a19ec3eb08421042193cf4711dd0c8e3358f96864302fc0d5431f819a2d2218ec67116710afe09782be863703243c842119ffa084218cc1291d210c3e0c993228617049c08542ff842a492217ec2311e750b8e09d839c85bb189c96142658bbe099215fc0c50c3d0af635d8bc2806700cc6e442b792822caa159c89d22890ac68148048852b372466583311b610836250820c852701d4770428f851e332a148d1af1ba10a162b68a048423441c10882fd064509b6117826c84ff010c8e48419072509c6305861112ad09b603d81ee84b7035c7d7423f8da61b5432b8a08837b06f460c422197ee344c694859f1a4d083e4c28545132107ae06180cf18e900260048fc30091077e23988371eb5072606380c91bb9070e0c882ba837b36f46bc859f1b9d068e05f80c517c505860e48a4681ef296407ac543149903960e5820881ab36442d28dd4810302040e140b581823022059c955075226e2056c56d2289026e79e8a58811b480c63a407982c2026c48a85431221019e49a830b26dd0026000800911f90186606920318d500260008067016618d40308009011a065c03c92a70a25023603080090166065c0ad815902aa000406a808d030a0f0464185e50c6a121424482bb00860fd45df8e88801302cc0ac800101aa18d403086f30e0209fc033922d0cca15ec17580ad02ee0c940f78009136502b6000863501aa1c042bd808d24de02cc11a81a3016e1e040ad8159028e061405a83a1015902ce00080b30af6144a059c06104e2000431a80f5217610f424183f300c209c4000808d02fe18d407a90bb087a120c05b80b3007a0354937819f0dce0f5c1e085e5245a039431a843d09062ef420c804881eb0234960819c81cb1ae41938f311f11035637a8512816b11cc21e840507da120a046c57f0a2500260468008815b2b0c187409f832a46e203cc079013d02361e0863d011902262218088811b03d4056407b80f60c92041d16502ce37e203dcf8106410186046809d0002144c37a857f00f60a4c03380610d12020c373820f0092165c95f80b5058246ec0bf40b58c6a1ae405a80f702fd02d624482bb0be243245cb92bf1f923aba046c06104b60882030c0610b2e0122030c1df02ee08840308621217d0186000806104da012495f82b30f0101861108001076a077c033857b00c2023411f80e50c5e4afc3c08f85091102360ef815b00c2088431a81bc810f156c93c4061844215ec2bf80610522077c00083bb076a0354046827f088e021c0b8802703d502362fc827f0afe15ec96c8235245a023434f92bf25f6))) (q (q (ReplayFast.packedGroup 6 0x4534013815f120104360c68c7503d601d415080a2801b13fc2c383e909fe05a4665855b1bd2160c219812109aa469c2838d070faa1f3c077810d030e1dac3998fab168637241968d91043603ec00681f5222e0a5c12d8c74824310cc0708de702d2332c2ad836d1a0e490c0758521234e1cc426c87491baa04840c68406824304f48a6812100520d1c26b43e99b620fa49218d0708a6040418881751b81114e27f858687d30fa46d84407923a31d21f4c55b0e761f5c91d432787d20c9a1a1c0c5017e307485d8c74864f101c6e841df825e0d0a0b4c3271bce049c0b48d0701da03ec39d87e30fa237742ad8de9233e03e426f844f08a637540e4c6171ba105a66f387d11bba05a463a812701d220020b4c7d11bba156c0b98c1d0392049c07481691baa108c6f3845709364bdc07d416983121f440b987ad1ba211fc6f4880f1cfa185c0b481df11fd203e3d68dd10fa211b48ef47ad8fa237742ad8173183a1eb46f348018ff21ffe8528db28ff305cc60e47d19bd215f444b8de2864f34cc6f48589063e31d43e8855b064e06b23e8c4df0f810c7e6f380bf24ed06ee6f38de30ad604dc3e88c75017e49e40dd80071bba0c7c6f447d1832637a4330c897199506ee6f18de702b206ec0bb8dc102ae15ac0d3887d061a0c546bd8587050e1b5422141bb9bce378c2b58137183a03140d587511e9606ec33091fd18e919863aa87d10326332c33087c188f637520ddcde3026e379c2b580c503561d4c7a18ddd085e36cc7a48c75032606ea3c9cde724ee37a23c8c0cd017e37743e18c748f1f37a42b08de68853158419041c78ac237a2025cc8f18fe32242148b108063071c02581c700611b4e369878d89b63d22369c5670aca37d2363c31112d90ae636385f9076a1b4c8b28fc11dfe0ae41da8245102608bc07182e88da702741da824520fd1a6e56589c08cf31bd473f41f380921bd486b884883e307c40f98ee515d903de07b8a4e8cb7115c570464981da0cd408245e3866a21a48e0433398d20ccc62445e18d361c6a2eacec50012161a2d4c03f1ef515fe25886830cb512362468c5b0905138e7d48e531ca9128e1d189ac8737452c1eb866507724a3218bc5e112ad0bbe37a90d485af291452085c1148509c633b868d224907b6258867280f71f8438487cb11ce15d42b884a309c501263698049152e1a34341850d14ca3f7c4ad83170dea15fc27f81ed151229cc33c8271137e3a34966817f176a051c034892500f620b47ec427189522a5c54486790c2a163c3468271143a0ebc17883a30c920df486584fa84e3154c1dc926d148610dc2ea898d0736241a024c6831fbe0124132c95d0b82255a024c1ed0d063f7c13880050da61ac428680491382299c4578a8b14ea1a542c781d5265212a42a9884f109a0ab43b9880b0b62287c4f983b9260e49b44c78a4504ca1752024c1ed000a1b4c358850d09fe1a3402485a906ee0b5c2e089bb14c229bc33d83610bae0bbc25485530bc516a62e08a19261e2412024c6d3000a0c5c37a906f05ae17044dd84c10092432c1e485a88da70c5c37a937e83db1a0c0f643f98d2a1e542a984a910790c5e73e86830da60ee48b58fdf0a1a0c5c1fc86819432170450f43f98a1a1a0c7ef916b0da60ee418b80090da2182494386b507f22a7c4ae89c1148a299c53a8a8b0c4a08ec17884370d2a12a42c7868087f314343418fdf22d61b4c1dc8317250e0fe43c4c5c113750fe628686831fbe45ac36983b9062e002483783a107f22a3c4f6868d135a16a42dd90cb150d0fe628686831fbe45ac36983b90b820c5e36886090da60e8454b8e8d14862874544895b14e6299445482f10cf61ad42c7823b03aa12a4347846b08e61c541fc87710f321e0c7bf935f07120c5c111814914551a9e35383768d031a0438b477b885e108c2148de31baa374479b869283bf127c7e181de883f1e0490a841e8eef030c58c4763874a26da3b0c5e522f11c8e0ac92e68e270f244c2470b91c2284a27cc5bb09f111162228bb08e0b183c30d895a8a173b4c8ad898c84eb142c13a45998a16166224cc50b093109b6285826c855f142c15743db8a160f6a191c50b06451bce2858b228dd3142c5b946e58a1642aa32dc50b0cb51b762858cbe8d93142c7d046c78a163a6a360c50b23b11af6285901e80fb142c03e46bb8a1646d2353c50b23d11a96285902a8d37142c88846938a16430a303c50b0c0d19ce28586728d1307cc6cc444b87d61042155c2d1055500ae4c283cb13d10096012802b089620c20b5d16502d51a1633f867d137519c68658a1a8b3f167c4a844878aa6121a13dc3a504f5192e2a88ec08b3718b42cd439d8c5a0e7224ec4ff093911ae340846a8a1f022c287431d8cc60c72320c57d225118662a28ed51e1a190421b864b0eee14b20dec28b037908861458220825b1a4409645dd8bba3ba213fc66504fd0f3630c83cc8cdf087c75c459789b23d22285c59709f505860b0850a8cdb0c24455466b910e21dc1d288b485fb0a0c17e466980b61292333c8a3116216e4452465f97221332288c5111fc50f561ea89068c0323cc484836111e905ae041816b00590a2614486008cb31a3482b86ac8cab086c4b5462f8c5e4dfa305c60b136117f654e89c306c227d2237c5590bfa1fa221fc48b08de10fc1cf46219502) (ReplayFast.packedGroup 6 0x30740628033026a375401d8213084e3c4200dc01b001a379c0be81c118ea05a485d41c1806604d40858d071baa02fc0e08ddd029e374421081c6838307047a69274838f00cc09a803b04263c420bec10b25a905a68098160821700cc1af8dd502d2332c095810b199605cc0c4818b183a31d414a8de909be39a20b4c193004a34cc00d806b001a379c0dd815b02c247ac1ad86d0803737540198213089e379c00d80251a6604d40b48d07032631d46f480bf0ac2480c08e8c1d090a11946e84169804a34cc01981351bce113c109807f038e00946998ae1035630743ab87c7023a37440a791d51bb9047601d8421228901fe0a380251a66379c00680cd018a377460e8de908be1584290853b14d9006e6f38dd50066332c095807f1a66042c68380ed003637a2085cccb1bd234cc019812b1bce158426f810b18ea065c6e4828d0631042e6f3854b085101fe0198ccb025637541af807f18ea0474683818b052a37a426f810b0e861cac8fe87f8823b01fc6f38dd5021b31d403a8033199604ac086407f8066332c0958de7089e37541af8191031237a414a8d0709be03b4085873f0e8e1d2c3d292291bba01e460e814f052101e6683807300fd00ce6d880331a6601e40be8ddd019a0474034806b171e364401c82131bce2dac0b441c1850a379a0becdb1046201e40a793611ba20474034806b171e364400684a5089e05f46ea83eb07fa46f20becdb100f201a40198d331bce04740358b8f1b2200e4109847b1bd231d42b080bf02d304bc8a2414f801a22f208ec00d086210b46ee88bd1ba101e66d8803302fa01e40198d33183a03140ca8793199501e60198d33183a08c46bd806900d62e3c6c881c10426372403c8c75029e04bc08e414f8862109c3e08ddc823b03146c880391e21035626d8de880f303146c8803900e20a948e087290ed2445c0fb832d066a168c06a8ccb15e6378c09b88c0806701a40358b8f1b2208c403c818902e6062c0ba8c75183a1f14019407981520094665806900d62e3c6c88d07023a05e460e8de7024e01cc6f480790a4231d40a781910e9a37243a08648824302f42f1411d9a0e009466582311af601a40358b8f1b22370418a896d16da0cd43988de71b921d240c88de918ea1484149410d918a37a2054c02501d2332a03fcd071bd214840a74025827600345c581e5008a31d4012818f0fa64e4489380bb01b241846ee8c1d1b6204c40548d071cb6379c1a7834b1b66144438e807f0e22378c3bd8fe4815304ec00681e5004a063c3e991271bba31d406c8c1d01521c742fb40a9804a00340c7939120c236c409887352145009600681e518ea04ec6e48025021a061c6838de901d601d403c8dc1070605343a6874f0e6a1cac5b48db100ea419c054804d054a4b5c6c8830d2401043600681e518ea04ec0df912701b2047203ccd0700ea03ac0bc8c1d1bce02f4290814f0e9e1cac0f14025827600fc006802501de0db40c3912702e605d46f380791cc60432089c28b03c213a2086cdc11bce00345c5810d1df23b5c53e8ffb165a293c7c683ee821b03dc0b086f303d241da03cc3011ce20e5c5dd848b02c10096050803f001a009408683010732093c1cf85f30c0a094403c811305ce00b491183ed02f239ac6f3847102c101e62f9813b007e003489381791cd610fc6f38baf00f100966e48d07027600341c18dc1004a449c0bc811d9bba188c60e40259b9200fc00681191bd247940128a5f150a154c96a8a6c804b0094535854d25aa29e2012c54f0aa20f2452e8983004a0b22086c00d11f2285c08c8de923ca284c2a88a2280ff02f47b38db2805700ac53c400d801a01fc0998de280ff003403f81b71bce04346838de90a4215f46ee800d00aa04940b48ccb0ab6047426a850d09d637540908554823b04346f38d071bd21484006812502d2332c08e817181e614e4480410d801a05a4665810d02e234cc0998de309d615f41504171825e0032086c169199600341b6807f825e34ca006cde702d2332c2ad800d1bc604fc0868d3303ea341c2c4807f18ea02fc19087510ea63d2c3998171032a37240eb9021014e47f405182a5183a001c6c88177068a37048c88db083af05a466581f51a0e05c40ca8dc9021a34cc0ac800d1bc637a42ad8de70b1201fc63a83210ea21e9c7a580bf09aa046405393510ab105c60b48ccb001a378c0fa8d071bd20434699855b1bce162403f8c7506421d443d38f4b0f6603bc09f9037221613542868dd523fa2d8c2aa8c1d1ba214740bb846503ae47b436a407f81de064c23b825b00fe479c8d18e4702e2127c286930703ad07d60868d3302d2332c6f3855b028e07d46f48521064e31d41f481991b924b5405b827503561d443a487a702a21c4c2ab42759a66031460e8169199606646e4814717164b5424f847708fa0d0c79982751b820e0c50a43e9801a378c0b48ccb027e07d42ad810d1a6637a41938c750f86084c6f38521028e2e2c23b92d5093e11ec23e885f1baa109c8a280c50686307413a817e864f02fc86741f58b1204360db800d1bc615f40b48ccb021a13ac0fa8d0705432c1424241f5801a378c2be8ddd1bd205a4665810d09d63754211850d09aa04fc6f3922902431f9c55487b724420c9a086c00d1bc637a42be8ddd02d2332c6f3803f06da341c29080eb021a)) (q (ReplayFast.packedGroup 6 0x1fe0548a7d1169012e025807f099502a60208c69007e31240568d35015102b60468c79003a095427b8c65062a21da018cbe3011a31e40218c81008231a401f8c4900ba02b4632803101aa169473392cf1149035600f8405000a22aa018cbe30032317c02d805f01aa0c34018825504be0bac00640d5807e31240208c69015a02a2018c043190231fc210803f1892049c5f18b6d0e621cdc39d87b30e3e1ebc3eb803100fe322c26e8509089616e458a407f808632041f58421007e312402e857d00fe1032012cfcb01f5006600c802501533dcc6324025807e3124094804319020104634805d00be08540548c7f01aa34d401282550e6e16cc4e78c8881ab0104634803f18922f8c056c2611a6902a60208c69042a00fc624812900863204022842101522f8c0d182611eca116464740a9808231a401f8c490086320402e805b00be34d412a8013089e2cda00cc04319020104634803f1892017402d805f0152068c065815d001a00646328d3504aa16cc05680128033010c640803f1892017400c805f04f240142d980ad889e2cdc63f40a9861a00fc6248b6d0e6e04a40218c81008219546344099884602b2046c041007e31241998099011a007402f830d062631940f380a905060c4463d40a980be0c3400e831318ca079c04c8041007e0ccc6348219189204ac0218c8117c60c2c188874318f609dc00680c712d5029e0e08c90813300fc62480431902137c648408da0920c2a03fc4d509ba146464540338d7a0ba2012c31516d9005e39e830a801b37a40068de3006634cc0128660801b379c0198d330286005c0069127013200cc6998017001a01fc6ee80331a66026400b800d1d0a115c0198d3301a6023204ccdb1013237040198d33028600946658017001a0c44794896d1b261cdc19682951b221c7c0538ddd0152307406c93048153022c18d8db30f8a2f1c63a40a7806634cc00b800d224d02660198d33004a332c6d8812b006634cc0a18017001a05e4893920d183a02a46ee87ff18e901fe60e80d91d09018e41580a68067005c006878f1205006e8879066802f00cc699801b002e06ec6834017802e31d406a8ddd006634cc03f8c1d018a006c6f18099199604a4076847b1baa018c8d640d58036378c21780331a6615bc03f8c1d018a0264665878d1bd101fe06a81030e8e1f5c00d8de3006634cc04c8ccb025201fc68380fd1bba053c6e88de7085615ac283407f803601fa081c0991042332a06ac0991996006c06a8de28037006c019878f1a65006e04c8ccb002e31d400d81031bba1f0c0a2810508f620840b48dd4820b026466580e91b6200cc699873f0e7a1ccc3a891911b8204140628c1d02ee471c68341058132332c01981b91a65040e04c8ccb01d200cc1708d32813337a40198d330132040c0828de30aca06b2082c0331a66006c09f8790820702640198f091a6502663a9801718ea064c6838033021234ca03cc30d0e7a0dd4196918e802f00cc69980991a0e005c0ca8ccb063e37a200bc0331a66026468381050206332c6f480790ea6041c39987511e9604fc6e4818526ee00cc69980bf003649cc8e08ddd1b22037400b410782ee379c60e8561057d040e0198d33025202fc0d487510e7a040c082801b01d2489c8c7830d065a3ddc14a41058132341c03fc03300fd02660198d33025e026203cc0331a6602fc78440339bd2006c0198de3028601e463a803d01a601b203cc0251996006c03c84df1baa010c67f4079803633fc03c80251996341c0218dd5020a1d0c41041058e561ee48fe927516c630746ee814f1ba101e60c48c7500f237740f5818b1b9200cc6f18143004a332c00d812701d22d046ea80431406489460e91fd0e521cd43a08331020a36c4196922f06f501e60c58dc9031231d40198de302860094665801b01c2280c00b806d1baa364416184df054a0cd44388ec910d500ce0128ccb09b600cc68380ed1606042c39f4033806636c40a0818b1b92062463a80251996136c27f801b167e3774070806d002e16a46c882c3054a21c2019c18b1b920094147401b80360094019401b80f2341c00d807f837634ca00dc01b001a041c1ab8cca8067332c03c8d0700660d7c0c58175052a1b1c6e0407980f201fc665810780d60034228407f80f2006c006835680f301e42278033042600346f18139020e332c0128d33026a30746f3807f021a15ac3aa8b271ba2053c6ee842f056504d60128d3302a62c3a086c0251a66379c03f8b28820f00cc6f180ed0272042c39f80d5020d042e399924280f3006c01980791a6604d40858c1d1bd2043423d8ddd0ace196c6f3410d9a6601cc24b8c74821700cc03c8d33026a00346f4810b1996379c2b0832718ea42ec0cc80b71e6637248f08512821737a403c8d33028e006c1098103033a11ec6ee856704d6072203cc033004a02a4665810b18ea06446e483310e7e1ccc3a58079183a05e45b48dc080f302a40a380791bcd042e0198075021630746f480251996379c29084bc82170094665812b02f2379c6e08311097e14846f4401b9baa042c683801b1a6600cc0128ccb01da05f40e38c1d1bce1cfc3a58de90a4204340c88dc902f205441c18dc0838f00cc6ea801b1a66042c6838025199604ac6f48de7038301cc462417d804a332c095810702d3137c6f4401b8036) (q (ReplayFast.packedGroup 6 0x3994027818b00fa0b140a880811bb215746ed40818ac615a46f2407d86ee0b9428a86210b7d013e03c926f209e39941bb83df05ca1b6404084690a2a18846d78da91b563494027842f0da632f2034c06700f200643c083df05ca3f0c37a800900c249bc85d81910332065c234851503020ef41bb86211b5e36a46d58cbd0bde33f2033c07900323f0c37a8061094a035c03c926f00c200647e186f5094a4aac06e80e1017601a47f6878107be0b9434f80090c6a1ae42d78fb9220e039410484751d42009c0e686cd0902047c3b0820d00ce145431081bd044236ac6d28c0d03a210cc005406785ca4bbc033849d02d10066030807924de18d400c83df05de01f479080aa80fb02dc15d40198012018403c863525de19e4057807d02a612240ae84690322460400c812a82bb054c31a806100f2002433c80af00fa293c002801902ba46020a9c63500c201e40048679015e01f4172926f0d723fb40b68a4f0a2a2a0434180050b320ddc3108daf02a636aa0b6c079001219e4977806100ce4bbc172800900c249bc0b68151000a04aa0b6c06100f2002433c82e502d905461bb8ddf1bc236ac2da85410a9a28ea057c079001219e4977806124de18d435c86d90be218142248e6502a20f6c23a8477015e0ddc17285150c4236bc6d58c6b181a369c26c846e815f0b940bc8067815e167c03385cb0a063c520bcc16902db463424e416986ee377c6d58c71182e16d42a0920282a301e4732800902a205740e1846882bb01e49378377001219e417286d90a2a2a043108daf1b5236ac0278153997a136c2dd8ad0809f06640ca804e82a301e4004867925de01848c0866302a2435c527415180123bcc095ca3915860b940048647025626844cd849520d904ae32384930c1e189c31f881b1dbe293440a8a4a80fb20dc246406180f2187403086570dae1b4437386a10d3e002403e812b087a49bc4c080b7213a05440148177034904ae32b843d096a42745ac407d821a01e40a980610d3e057403e83c5073604aa0aec6570dce3aea03ed26f021a01e431a815300c20a5c30e86b9087a181c34f8fd50d42002432b933f0dda0a5c172807d1b8e370c2ae8dc480fb0a5c2cf82d10a061a244ac4061a5f62d640ae807925f60b948c083c30c6a3bb40a9861d0d7210f4303926f0b764bbc966806100fa094c0e585c10b5e2a1a030c37705a2189c3088237089e122c247863f103620643ba82ab0142480c0308afb18362bdc60c85b50a3e0de20aed181078601e497d86351dda054c08689371296253c93683a10b761ff44ac8799066e4b3449f415392ba01e40b492fb0c8e46041e186351dda054c30e86b9087a181c11b8a93143e263c16e879b226a05720b4c1530d3e2a4a0aed2cd1381054e2db8a8a82a301e430e843d260202dc0b6883708e10516281854d102a15043ee87d90f921fbc7e784e082830564735410da4de0b6c4f841078d7e01e603c800114a901e6000810724de28744f88a9905e604344c683c5151219f43098079074e256c73e8a730282299434e84a916aa150c2a28a7f20e2290a0a0c4fb11364d92086d0d507be4c0405b87810e0204342bd82ba821b435c97d41038d3a0432000c103020e05040a282f3000217fc5418a4f15020f0c1ef860d0cee261c03c8005088500060db814502061ad493785d502a22a7452c8e7d0002001434d8a7725e20ddc2fe8a470c1e10dc2d5869f0f024bec1e18991066e189c11e87990bd23c8c5cc85211729054627d860d036e040c0a2869f25f6054c0a8898f157a27040028a5682a73f1400492f082a30514348869f25f618349378103205205444c0898312fe39f40028985041e25c41bb864509522e5429941518c1a2af434d814f800a4d320a2c10324de27d493789f3029e0f7c3c08144829f49bc3068973029e27bc3c083c3204a26a400289e4829f16ec4f941458b7627ba0a0c55b0e023f0c27d41398c8e04d6172800c825716ec50d410d8a8606ba081c103020e00145084109820e2882081c1071442041c0848a1b1f861c0493781070f020f0c4ed869b143e19fc19b883f00de3d640819071142a3af45074109820e16ec50f4107820e0f5c08485ff07ae1e0431a926f1eb64bc45798159033d04261eb892123c1041e8a586352612041c08481b7149e3f5c86b410987ae06d2083c3d70ab617fa082c9b513ce0d845334103a5de12da07ecd4b02e630aa06acb470ce502a63cd884f0c99029e2a787df109e22ec296409d8742190a04cd26d0805025e341837300023fd2046c07d108902261dc8d8a80ff17842768ffe80f33c94362404b812e0222022c437090d00c60778fe88033195c1214013803231ec0468c79007e312402e805f00262f8c018817518be143c09380e91d56489c03c8750806300fc6248c4f00262f8c0218c81191e049c0534013803231ec0468c79008632040208c69007e312402e805b003a017c022817705fa05e46278c6518be323c09382150062004c2278b3718fe16cc644815d013100c61dd827d06ea003419689fc8033010c640803f1892017402d801f00be006462f803101520c345b687310e6e1ecc3d7807f01aa0e9c433809d080631fc025878481ab006462f8031007e3124054830d16da1ce43d1817300b6017c1d58255110e3e9c298824b0cda0032056cf8b0019) (ReplayFast.packedGroup 6 0x54e21e86e882a303f400c414d8a82293a0a2c543071d04ae2548553071903f607e83bf14ad03f607e85c1077e2942094c3af152d0486354849882234bbc4c2410d8c5a0f2477d8a1e82132794508906f14ad03f61df8a5481cb04ec89340d7823240e205ac13f00d102be11e827a8027004c2224099802605aa04ac0130cbd0216009816e8107004c041408180262022036c013146901a60098b8480cb004c101406380261b7202fc013010901760098c1080b7004c5e8404380262f22020c013057900fe009815e807b004c5dc403380262eca016c0131721007e009802c803b01b4009c88f003e00cc00e814500260e0445a88ab0c1a1894084800510ee19ac25c803d10fe224c354850d015d00f634a8fbd0786457442d4013803e051436c805d00b6010401e805f0df222d445888ab0cee18343468625000a0dfc43b801305d605440068fbd06120f0c1614013828a1894443801d072a123c7d48e5506020f0c43f836f06c2213c94e803d0026010401f8d0919aa365403a8062803f00cc00e8049003e221c0348033077e0074024801f01ca17b41e18145116221dc43384c11155007e341801f0772362c04c890c806700cc032888f072a016c252809524d900ce01980b5028900ce42d8081114a0194019889f003a00f401f819d072a051402d85ed094a09cc36c804300821bfc44c854f07a1019603288b48103010c02092ce80cb00740a286d90df600f4009805f00ba01941bf8043008200fc42d88b110ee035c3468677010221fc25c83611a1233546ca8df300ea0cd4076882f029a175c267874c810321dc02f805d06fe010401f85ed06a60f0c1e7886f104e221a032c1450102043407e806510b622c406b83d90d1a19dc437915b10961c1c80888aa80cb051436c80810df60be408886a90242019425888c68223051436c86fb11da237c02e851902222342090c30d00ba00fc28c851b09aa0adc35241118c96051207ec10d028a1b6404086fb05f201747b8868b0d52146470e80fd0255043604082f9078622d47b8868b0d5203f600e8145072a123c01e803f113e216c458889301ae066c33b85030aa2069c3f88572816b02d443f4081810203960a2887f110e02d608888b08103010c00e8fa7007a488a031c467216d00ce1ca92cd0cd10076447803300c6227c04088b5028a051c00e803d00be01a41df887710ce079c73e88990a82153c445926d07420ee40bb88a3110e07547398c0706ba318a040c5430a8e226444790d91115018e019839500c622d40408e7d111d020644c85450169018e0a38145072a010c01f806309ea224c45580811132121c21b80b5893e222a031c57b01c900ce1ca805d00b6010c01f8033034e018c05a818b0c8206fc27a8581021a217205ac043007a00fc07e8e1f19b6386463e8071017a03a409384df20f2028a031c03302e60514020803d007e216c0db815b113e22642a78d9d19d2323461b8071024100ce42d8159110e056c0a392910786051401980b500c605a444c40638ab602d40a286d90df2018a05acf2710a605141ca8043007e02d4094857b09ea05740a988cd06de233a0aec8db06de2362094c0e50b0d02d67938853028a02d44698ee711aa04a49ab88d8825301042a88ee5119102d679388530082257c05a854f11963b9477388dc816b3c9c429879d0fc214ba019d291078605141ca805b008200f401f805f113205740b486b702da05e46ce8ce9191a35ac09480b51bca129401982ea82f305142a7889e82db051434b811105e60e2c2f386530a9e2a020b4c3c302da05a408888ec82db227c370854f0fb505a61e188df11063b2c2a783d9088221ca0aec55b02ba018e0a2803d007e004c6b68ceb017e04a40d587511e96018c16540e58092039450086d082bb05141ca8043007e15ec27a889302a71a5440b40818102216a0a8c3a910cd051645b92830ccd039602e80e48257237c468850311d90436021803f0965042633f888f000a21da083c1b70b11039698b851681af227c2a185471132222c73c888e815f12c403240ab886e0ce204ac3b9110d020601e803f036e2ac2034c3bf003a007c1de8099039e41f2033d0d70996185c279406185ca4e0c006401980c20064937807900ce4b341fd406780fa018403c861d00ce3afc73e863524de00640348a97087a04349668377012a287453f8a731d1a299435a8080812b4c04191857e8103140c2a684a90bae2e644e5407d873601e2034c07900c249b4033c01914a9018608380610212018400c839b14390186030801906c5018635a806100320434033921526020f0c5218a73131a1c142ce84370c562252033c0790032019c05b82ef14fe29cc5218a65028a2a5a033c07900c200645218a730d6a00640868437131a2994382859d05ca0f143158a911f861bd453f85410a9a3792030c01900f2018476290d514ca16f452a8e7d0b96019c0f9851480cf15042a68e3e80c301e416780190dea019c0308a5480cf0f7c05b809522864c92030c06700f239f437a8019152e49bc31a85bd0a2a172c2a08a65102a153428187dd0fb21f243f784e10aea15c420581a7091e120c2f8806080cf40a427d40619cca0ddc1fd8d3b1bfe159c6fb404f93020b444a74019856218d4033806910aa413c03c80190f020f7c1728fc30dea0024030926f0db2))))) (q (q (q (ReplayFast.packedGroup 6 0x39c0438518804310cc00a8b7f044a00845a280cb00a22e8c5d58565008e11ec58680352289014601d80cb008e3c4201cc5950b2207dc14e829f173a06645864021802a2dfc00180470b2a164c09d8bc1006203841098b3100a241347f484d50042039c0298b8d171e2dbc219803900aa2c340608075106901562ca847b16b62e8a029cb3100a6042c4024051800600c45988213002a2dfc2ca8591031e06345ce8b0d01820a8c8cd87290ed21fdc0fb8b6f045a008e0298b8c802b00540498b8d00462d145e08213045e2d940288ba700a620143ae805680a301548ed4023802a024c5c6800300a2008c5d380b5046a084c1178b3101762d92011c01501262e3402880990046000c02387590e720c849218b0d1662064c77b409f88f62c32028c01501262e3402a8ba700a202662b58ba880ab038c09f80b5060e084c1178b6f00aa2d92049c233022d014626a802700a20246023850680a30d7c00a8af10b2a163c2128ba300a22d94189909280a30fb423c840308ba09b2013c7d500471f9402940158126008c00a84d5168a2e945d3856f085e03347a44015802a2c3401a8093168a2e940118ba70ade033404f8b8d008e48fc560401581862bfc0018093168a2e940118ba70ade10bc066809f171a01dc0488b9d002a048c0288ba30b0a0fb420f8099016e251a00ac003004e0ad45b7803904320052061c00301262e94011808b01862c344bb8ef702f5030e5a28ba70ade0afa011c093168a027c5c68ba5027e033400180470b2a164c113843101862d94117801d0046036c5868aff006a43ac03880690e06039c08f40c3844e000c0348235166202ee3bf80568127027c5c680030b22163c05d8ba70066024c113822f16de2d9402a8fff031e06345ce8b0d06260a943ad40558b22163c02a806902c61eea05dc0df0276027c5c68ba5008e16542c8842f060e00745b782130072014c40187eb0fca01643b28b13018607dc57f8b0d052e01dc0c680b8813f000c5034051974e2e942b780cd0b2e2eaa001c05116de086c04f813d00a22dbc01c8003174e0cb402385950b2616440fc876d0ed61ef4080823101ba2dfc08b8ba5085e1c3c05d8a03081e2e8a08bc0e315f1037604f810104620cb42ca859100a22dbc0fc87650ea200e40018ba7008e49445d28bc115f22d1406e937315fd04060018ba708660cb42ca859100a22dbc0fc87670eba163c5b282ff013e0cfc194876d0fd61dac01c80470e1e173416c92f516fd0356215802e813f2e340288b6f04320cb42ca859103f2000c5d3876d0fd6014a02bc5950b1e0c4c0ed4051868a2e340018ba70986014440280538b22163c35582270866173a028cb8d0b1e1ccc3ae866f1d5e2d92017c5930b1e0ffa001c13f000601440298b6f068a2e34017805680a7086c028c003027e145c19685950b2201445b781f90eda1ef42c98052812708ac019406989d62e8c01d804700aa109c8014051868a2e3426180d4805f139c28b400381262d140018ba9022e1d943a8802f1755000e0498b45065a16542c8858f173e0404001834500a22dbc09281f90ece1ccc3d59257162a039c8858ba280072e7c001810101262d1419685950b22163c5c6805700d2195c32e80d516de0d540fc87670e661eac8e38b1516622e8c275809e81ab0cb4757841316c901a65cf800309a1015e5788219043e2dbc5b2834d06a20352001c093168a04fc02385930b1e03cc2739293175201445c680030426015c11183ff16fe1eac0348753050a2e92001c4e701e64a4c0498b45008e164c2c7842d07fe1eac3d8873b238e495c598800303261c3405f8b0c80a304040498b45065a16542c985910b1e0d041a28b9d16de04940fc87670ed21ccc3d58729238e495c1ff8b31000e01440c991c11619049610b83dd16fd040619680470b2a164c2c8858f061a130c1a28b6f02021cc439b87650f5e07e402b83fe8127024c08b8b9f009a1ea43d8873b024a1ecc598805506d9049602390a2822f0cb457885950b22131c26286e5171a089c0fc8b6f069a0d443394093808e1d9c3b687330f7a01541b690a3166101562c9859100a713542758415174501362c9858f01262c545d28ba30afa13ac7eb4047808e04bc5a2404780a6011c02a8031830e00c2023c1251662049c58f8133174e03ac029804d008e2bc42ca8593022e179403f818d161a01d4008872720cd045e1bb805380a604cc5d3405380a601560938b1e80a70cb402680530b2a164402a8187031e06345988b9d161a01d40b68b6f03f21cb48e04055865a011c02985950b26164408b8b0d00aa039c0778b3100ea04c40088b8d0ece0d140fc8b6e80ab0cb402a80530b2a164c2c8914d221613545d184110f761dac0fc816e822f015402985930b22034c08b914d221613545d184110f761dac0b5816f96de05b61a2812582622e3208bc05500a604942ca85930b2200a408b8fbf052e04c45c68345068e2dbc0fb876d0f7a103c26b8ba282d716542c881f703f20a5c19680b900421c6a02dc633040e391406b82cd083602c402d41698c52393c78f40618dfa01820afc43908761c0a0aecedd040239bc163414187ee396201ec03d02820f5c9bf403d87724d3401e86d90d06362c332864309a617ac93686830092132430b85ad09f5013e172804f0019056e52d801911f9) (ReplayFast.packedGroup 6 0x39200ac01b001e04ec70a80251a16061c75381731852005424f8a3908b20fc47034015893e0052012c01b028e14fc70a89291c2d00760a3853f0a42490c526873b002a1f8c012401b801e384c70b836d1a16006c8a6802901e600742ad8e150a72490c290873b149a1f8c7fb8025889e03e200ec01b001e384c70b801d1c1e158c481401d81ca006e1b68d0b001e384c70b818d18f601d468580eb1c2a490c2908b80801f003c0db8e151c2e006c1b68d0b0a4205c48a6401b801e06dc70b800f0ab615f470784d509d6382400d8e1502e6342c29f879e803738540fd8c28801f009c012800f022a1902007c025178200cc0188d0b004e13b427584d50276046c0c6818f1c0a31ec0708e09003600340608427001d006e70482330c060c1c00e91671bda365c7b6832f06e1003e63d8075042600ec051801b0e52003c38881311bda08cc11682891696365a012c0330062342c01384eb1c12135470b8e0f084600940c68c7b0eee1fa49148e14804b009c2758e091c1e108c0198031007613b426a813b175a1c6c03f80f10bca00d4171800d019e00bc7038b630f7a2cb46f680250262016201ace171c1e3814985839911ee157c70a40339c2a009c08c8e171206157c3208e0e805f1a4c28d402786da060c06c90e500b900961138dec802f01dc0688025017211ec7048e17002e06348ee8cd8802f0344252855b00ee009485d80fd017201e40118e1708f638240068d47019605fc0978193237605640d58cd91c0a2d4c3a884df065a005a012c023001a034423d8e09016e385c01284a50812100c0148e15004e351c46b858701964a4c93b8cd8804f156c0b9857d1a16384c21284d9234d009670b80d11c0e00946a381731a164b5470a8521149a132c2be84a4804b0094011800d00ee0a1c6c0821d08f6382462d800d0196156c097811c804b42ec1208bad0d75008e85d8bad04de0a0435d40219c2a158470b401d845e00ca00ac4b100cd000e0018b1f01d200545d3802516061cfc0018f01163d005600a8ba300062c7c2c985911756137c20a87bd0e8e208200ac01515fe000c58f80e9003a00dc23d8b0d017a01c40114015802a2e7c00e846516ba00845d4801d00062c7c2be8b451756137c93b8ba3017e027a00ecba5003a2d145d4856d00062c7c07482e0803b00545cf8ba900062c7c00e8b3101da2e9402380fb0e761f8c0108bab0abe137c07c808317450086001919f163d00760138021174e2ea40018b1f01d2050c5d28037008e03243ff8b0d01a600741098c26804f05cc57f402180422e92012c003163e136c5d5402180422eaa011c5950b262232010c003167e2c7a00ac0150b26163c21683fe802b1ec439d8003163e011c85a4003800600840188b31002a2e7c2ca859301d600940c68b0d006a01d438187a900450096001802100622cc40758015173e011c2c8904d09aa00943da833d174613ac5d390dd01a900960108015173e1eac011c0d5009a2e9a010cbab0042014c5a24021804200945988193161a00545cf8023174e10ac5a28047005e1eac3a98320804b00545cf8023174e10ac5a2802f21a2471a011c13f0006008c8108b31168a047c0738029004200545cf8047004a2e8c1938b0d033202dc5ce8167083e2d4a012c0470b1e0092011c015173e164426a84eb17562e8c210844b0f6e1f9c0118b310aaa14845d44023802a2e7c210859108961edc0108b45008e064c82f8b0c80432d140018021174e468c0bf40218042000c00a8b9f008e10ac01787ab0f621f3c39d8507238e135477b8b308043008404c8ba68043000c00a8b9f008e163c38d8fff09d6039c0128ba2802b00845d28023002a2d142b38baa802b00e4001904d004600545bf8021174a033c1128069174e158c5d5402380422e9400a8b7f0b22163c0118807044a10c431e85cc80471cdc01c8003004641340138b31002a2dfc0108ba5019e08940349243174d008e00a8b7f008e2d1401187570be9008e01c8021174a000c2c987b900463ffc26a84eb24262e8a011c021174a2e9c2178807004e000c01c805509aa45240114055974e469c5984027800600e40108ba500623eb48d18ef7168a2e345d384d50ade10bc0138090807300545bf8021174a033c0018047007201540188193032a2d145868b9d08c20a8c96d8af480ab2eac5988021174a00e45d3842f0ac601545d18057031a2c3429b8083889e185a02bcb3100aa2e8c0108ba500722e9c2b1801500062d142c280570332077c586405787da2e740419325083e251a02ac021174a00e45d38563085e011c2c9924d09b20daa01cc05500722cc202ac021174a00545bf80030b2603bc2d08235032613bc5ce84d5161a2e8c15192130e5e2bd201cc0eb00722d1400a8b7f00422e940678bab00a3159c93c403980422e9400a8b7f000616542c985910062063c0c68b31173a2c341a482a3006a01d45d18af509de1c9c0738010804300545bf800315e200845d38051168a2f040188213166201540c7818d173a2c3415180c100ea0294394875f0ed200e45b7822d04522e3402b8b6480ab00c438d807f0052131c78e818280a301445d580538ac22ea2028c051174600545bf80cb00422e9c02381ab0ea21ecc09f80030b26164493c80e7023e135420a4051802a2dfc0658021174e04fc00184ef09d6)) (q (ReplayFast.packedGroup 6 0xf69a6802580063c4a006c03d1d0d00269a78a728007000c0048a5500920132004c0090082000c53e90270d6e08fc2c38175001a1b442f586eb0de2198c35190d70d4e29342e2804a801b000c020823f001219e407e86b70cae1b3c37586ef0bf218dc012800c80130104001800904ae0dca020c003008216240db8e868097380c68485211c010106020808f1d0d01060208a1d0d02010603586830096017428e80750212127c020407580d61a0c52a406ba69a000c75d804924ce1332006c3d500190176743805d036e000c2c380491499017600185d28097000c53e404585ca172c006403f82ae00a6058804a8007024403a937900064d3404686c9012200a453385c114c100a60488029269e0234001803f028e0244312934d076e027c3ca884f1ec60114035805d148a25746df8141151501ae99689b080bb02440468003007e051c022934d0d0617041dc924f148100fe9a6868306020222001c0910d0201d40468091013e00a401f804101fa4de40018a75148a257454584370476115402e8a668007027c34d80750122027c03586cd26f218240468029007e010434180030b820c5a001c23b074617040018a4114de2414899882914c101ae07e8075011a024404f8029007e0104341804909a60e840358a9f138a292453c867b05e2183c74381b7105229ac34784a90b0a020424783c307b219449c1899310364bfa040c82914d606dc4b0823b010240cc25483a10d6a051c0ab8389012a1e6434c904b152902060db85851e6a427c265406b9d0e134c1d080fd0052027c048808d036e20a416b860f014629d40408a67086e44cc2cd859100d6263a051c69b0d1a26b4051898504ba02962dd8a7081471a6c34689ad0cf60bc441485bb014601ae12e806a814710dc30786250d6a156c4c1886d126e1e542548553008a08ec426814902961c5c2558595156d01ae4c58a6307b22acc0224041949a28e452d8a571366183c21b867b05e203f44a783a31d0e166c4c0805f149609740958a52807f02443408075012203f404f803f1d0e01240db92f0807f296c52b89b3129e130474383c90d0d00a601482d7258e028a014ce63089e00fc997808d00ea4bbc730802907ca0c7410284fa80533984331844725de023418180fd013e010431c82011dba0924366915502ba07bc1ac90bb00d636dc01440a39cfa13c204fc14f012102660028a5a81233a1c04c8a890b1e4b345218e650c12024403a8a9b152e1a34046809f01fa256c4c6837d1ca210dc9778a72813f097427d409981fa256c0488a1d00ea2a6c54b868d011a26fc17883a30cf6420c4c6809314e63a1c02f8a65025609745484093a5de3a1a048c08d261e3a1a046ce87011a023e1dc815914d1023603a937f011a287c4f98a8b152e0f1c72b858f0c4a213c4258797011e024407e895c8123129c4e68b87086a14ac0a388c2811f01d49bf808d143e2a5c4f98e57109a2a2c17986b10c5e21e44e080050211023603a83af00ea170450c906f13d9021e37c80750e01020e11c823d1295020607e895d047208ec4c7928f143d0086010800c80ff00144db407782b23a1a03ac6f500f23a1a038c5df13e101a621b823b05e2163c33d868d0d62077438b880d0a4e3b62033d27b057101764148e8680b7264c743805b00ba260c2a9811080bb3b9c814898a80b740ec4c740598f2e2cf489a899101fa24da02bc0c705bd01565bd83248027004c782401d803a035c7228249049a0c145e2405380be260201ec159007901461bb8e00809b45ac27e40478bd61242005c42d001500e6527800514fd001e37b8006806b08ec9af826300663e743904033a6be023c134403185a60b5475a402f85ca02b2014d03702f5009e1e09077000d009615782e480471ad40d940218b3e2992009c05f002500761ec805a80371b040464017836e1c8a00ac5a30b4d003e358833a800f003c00a80070a69005600a80171a8e006c2ad8007242e336200bc0150afa383c0038cd9024e00dc00b8737036e0204109801d02e630a40649234803b385470b8d0b0a424b544804017800e07fc66c4015800e336470b80151c1e005c6a3814308a1005e07480cd00a1005600a84d5001d005670b800719b2005470484df001d00567eb8e15000e33646a38561242e02fc011400f800e467c66c4007802e003c6a380071c2604dc00a801d0e4a31ea00ece17001e351c00a801713aa342c0038021003a162c5278e7d01de0c3c0c981232062247a00ec007001e161c0038015001e293c26588bd0309005e0038015001e351c06680c5017e006c7078c2918f6293c00b84650995001e0078d4700420cac00d8015003a001c0d5402388f631ea003c7530e661d447a580150042003c6a39279238e001c68580a323ce31ea00dc0cd0036383a010c023001e351c01090290941008e011800f0b11008e007858709aa13ac2868e09001e351c097801b0ab606ac0c287510f662d8c5bc8e06803b003c0978d468037032c06280bf1b8230a463d849f0045005600780211a8d003e0078e1302660054707842f1c2e158c00d84d50a0e1f3c7a1801d1a1605cc5828c2918f636cc70a4015802a03940128d0b1c2e3854290800f1c26157400d853f002a04640c789fb1c0a4c2c56983c7079628bc952899c803b384c70b8e150aba0072012c015030e) (ReplayFast.packedGroup 6 0x48205dce87001602ea05ed019006d02ee5328037017619f454440bb94fe02e401b854315762a6a05cc36314e502d601b861315b902ce81f84e3000d00660028018815b3af452640a9800a0ae204dc09b0152010c53a40a98152270400d809b076a009c1678eff148a02c455f88410cfe02b44c786270c1a0b3c5ea86b305320a6c6cf8c8f23063abc55140b18a8a059453a40ad876a3b1c79992fd13e60f0c9bf8fd10a8a021453a40a9813601de03b92628147095404d409f9dbe1c1c0a240218166008204ec54308c5026e013813880fb01f47434011804e004203dc1c500b9001e03d81348007000c00340618006018204bc00324a500060018000812b000c0f84091800617f2047c00301ed023600184428113000c0b040878006083a041c0030135020600181b080f7000c7c5407980062b6203ac0030df901ce0018ade80d7000c54640698006291a031c0031165017600189f480b3000c4c8405780062baa026c003155d01260018ad68083000c576403f8006282a01ec00315dd00ee0018a208073000c550403780062a62019c00315a900be0018acc805b000c52c40278006021a010c0031505007e0018a768037000c54e40198006009a005c00300f1002600186fd005d000e7438151000603f4004894f004224fa001c00301fa056c00480030016006400289b5012e00fa00cc0fd00322a6a001c00b00061adc36c801f005a00240198a550d06190c1d083bd003626d44d789c10a9e3a1c83789a9009a0bb41ce805f12e100ce36c803c805b1b640018a4f0092008600183bd0c85007e01086250c221ac40498003003e4b340028a4d147210dc0a68493014e1efc405845b1e5a096402c401f8012007a010c003149e0014024401b812600244db401185ca0082005c003001600e4024400b8022002c00489b28017004400592cd14ae29544e38a3880230024049844d0012004400d869a803f1e244e0401ba59a00145218a9b151220543ee8a970f9216e427093551521004634a854d0d06002407e801b0dc61f8440a82d7249e4b341d083b9127e26ec4d786df0c2a08ec02b80a9109626a474387730f2e0e141c382f705ea052c008859b108625c412e89bc8023153425487cb006e1f8440a8709087214940af801100f615dc38c85050a024864019870d043a099a00dc0090036007c4b883c9079626bc743930f1351007e1e1800507660df200dc6d90d06000c00d82d7102a1f8442386950a9a2144786805c803718e400486b70c3a4b3421e8153003626bc4798607078e09244d4802d0082007c0aa853c806f00ec01b84e480bb00244df40599fa62942024c003001226e201fc009138900962a1839280330064743400d84fe16b2004ce8701fa00244ae800315024bbc53a800d02a22a7c01f80250c86287c1d082f1073a263c0248a9304ba27cc02bc3c724d239743fa404981fa00244ae88af1e3e0ab4545403f8012295a01ac6ff1c7d00362a78019153d002600481511d0d002600680350092002450c85b90ce100269bf8049006a03f40498e870cf60bc4004895312ae00fc4a8812b2196256201fc01d0b722562004c0091e7d002e0498a4c8013024c004868305e24dfc02c8e87006a012414b800b00ae129c32784a900ba4d1c01f82d680bb153c11d86b1086e186c02f825d02d2298a01fc6830d6e1004530803f00c5015e02c937f0a9e19ec1c68e87006a012412e8a868017153c1d1823b05e21a34358867b0b1e075430a805d11721b6c02b87150bba11ac3b787830bf64d7c45685c706d2002a02bc3a304760bc425384af095a01a43b887990fe617ec7bf838900e6148c035878706ce0da402b82470ef901ae1fb80ff139101a63f681d880bb163c426882507c5016600680fd26fe024c0018a4f12aa29b450b83a30dfe29fc8b5862512c628fc0348a7a8093003407e937f0d1a000c0248955142e128c4c34049809200349bf868d0126142c02c8a15021a25e202cc04926fe0034049871311720df2024c00d01fa212c3cb80490006255450b851322690126006937f0126016402487131429012602c937f109a1a3402483c9130201744c184a908e6262202ec68301fa24dc25883e3131101269bf800d01fa252c4bc8a110c5a020c3418049000600345088643074203f44a5888526fe212c76f884d0ff6213c3b98f630d1a19ec509850307f2205450c86ad084e01d202cd37f10961e5c76f884d0ff6213c3b98f63001a03f434680930cf6000c035805d00b222144a589791426284431680830a060fe440a864314321ab421383a100eb075430a85c71cb20da49af83eb1f6901663cb80fd00060162035c391142901769bf884b0f2e03f4346800300ba016689a8059129e02744d6405d801a03f44a58a110d06012625883e3143100d6006800308320424341803509fe140c7fa8048806b000c006841926fe024c1fa854f0212190c1d080fd03a61a34743867b061a01749a88ee300ea0d9c1b0861f05e208ec035884f109a212c3cb8389029602043b9823b13da163c0ea85c10c2a1acc01a40818d62176c3148f4f13de12a4032810480d7000c006937f0832024c03583f480eb000c9bf800d0832024c1fa868d0cf61ab44168e4d00d722e41d7405d8d1a19ec81d83e1109a187c803404d8d5207b2024ca1320de279a020c401268d))) (q (q (ReplayFast.packedGroup 6 0x27ac4c3825d2331007e74380010dfe004c00d860d003e2a1452780050d362f5c48786bd130d007e7438381002f0004009801b002e153c01140178036296c002801e802701d404982d726fe004c0418a4d086e4c0c01840139d0e006c9bf801301260b5c00b89530a8a186421b93030a9e254405d8954802f0014743801b26fe004c04982d7005e009401980350a8a10dc98180270022005c00c4035804e006400b80448067189404982d700361834044803500fe19fc01940358036186421b93030a9e297a019ca6d12862972017c071003500960028e870026024c013914700320224761800b00a1004e9bf80030126006c0198013136e2854012801b0c1a243c4c290cb14e216ec53a40138066006c312800305ae183430c88e10a9e3a1c01a8a13136a297c25c890f036e279c4c183d92592090498f926b02aa00bc009403580361834001803305ae18944708e87006a18642a78545007202ec4dc89eb06ca18ea01cc82900be2a04046851304e100d64d98a11149612e4487805313c900ce00d862501260b5c0028a4d11c200c65259029158900be0fe810f00d9006e00d85c100d5008e011802f006203d47e38a4a8063156c01a402f8c1a156c37f90d91c7e150c53c8625005e303c53a402f8a86001401840238c1a156c37f80231c7e00bc00290d900fe29e433f8625128600c604e876301522852017c55b0dfe38fc07a92c71d0d008e2ad86ff0af100262ad851d0a86002200fc5430ab6288c04b89c5151e19fc178858f0c261b2c41c8e87001e1bfc2db8a95003e264c05780230a5238fa00fc06514d6040c86589f6803b27041d4801a801301f437f80030012011403081390a9e174200ad0d32575000e03b800f00fa4dfc00186850572005403d83b5003a0914043401d948a02c47e889f2802b01ec04283b500061a142e0836f10961c1c75e816514dd000e1228087003e000c021869b0062012401f802f0aa63a1c5338f33208e007404a90290786026c00a8040805f1a5c02180490c4a01f403c86db005e213402b808111d612a444d8a668063002c00f869b0cf618940018e871e6606dc1e1802708a61962001c003003f01f401c4003857201a41da82b9008600f400185c100e5000e02783b50572010c01e85c10006150401940038c4a0ed415c869b008600f434683c31da2213c4058f2d00fa000c122804700624a24037801f028e02aa018c6250d1a3b4442687fb0f16172433d838104aa0eb43d0807d07ce0164031805d05da04b40184047a08e3a1a01ec07d007a01240268a810c4a10dc2a0860f09263edc0538a670f7e202c22d8f2d01160b3c04d81e1008e044c04082c1201d021e9448e86810b170415c8a4080f70f0c027cf331d0d011e811828b1d5e011a003c007005b009c002804e800f00b403a8e8707a6001c37f80191421001e74392ef005a3a1c03a800700f6001474383d32536283c51386250e16285203dc3d30786398c94d8065141e286c01380190a9202b441c8e4d1dce13e451b403b804e041a003c02d1d0e001c1e9803a805b01ec002802c800f009c003407b80ea02641e180050c4a0f344a7407580023a1a037c0270165016e34a85530cfe229a012ca79142a12e44f4400b804a002c30040258c024dfc03d85b50b8a024434280250176041402d858d00dd00969bf807b0b6a02443108075004901ee977860080df154c453800e80b7041434d805b012219fc03782b90c1620749bf92fd0c0101be04883a912ba0d8403d405b81221a6c1d2861e803b016c979805b003a20ec4c2401d80fa264c007805912e2056402d8e55126e397c41c8e4d2652260c814898b0b76007202dc07d001e0f0c02c805b10961c1c04f897100de397c55f83a1126e0ae4042808712fd027e0028980806f10f424f8aa908da460c2448631106e4a6200ec0a312750036332800c802b1894773884f10161de415485d9054e028414b93390029003e04f8a9b001e27c405a8e87017200dc761830102b23bc49428fa914ca0e844c680bd152e154c98d400f813e2a6c00e8e87016a06dc0ac800f076205fa007ce87016a007400b800f003a02e401b86af14aa263434d8a910c5a0f2c44d8a650952154c9ad884d0b622a22007ce87016a007400b80b9006e02fc532898d0d3612a433f800e817f295400e8e870177009c8a340b5943a02d452a801d1d0e20a401b899f017627c425c869a8177027c54d40b5813e2a6c013801d1d0e06dc7cd8a65006e2a5c33b80b9103a290a04fc00b1d0d01c61d4869a803b3a1c0058a5501763a1c0388a97003a2a6c01b86770172027c05a8e5f1d7a02fc2a186c3017a0ebc0338a42817f0fcc4b48067155502d641c8e4d016a0fcc4ff81591dd640a44d1841d2502082c76740b58172153c05a409f817227442a7809f1072393405acf1f1129027e05c80bf006d007603880bb1d0e02e401b80b5013e276400e884b0e0e02fe20b89d2813f02ec7438071016a2a6c01b80b91d86153c00e884b013e0e9450e401d81722a5c2a78efb1e3e18b4548801d131902d67618037016a2b8c4e88a33121e017c4d1407180ea2a5c05d84b11d0e135405c8037061a01c40608543017e0fca060c0bb1d0e01d40608071025103062588bd7024101c625d8ec300ea02e428e83b11d5201c41088a9b0e8a368205fc119056e) (ReplayFast.packedGroup 3 0x397c41c8e4d0b8623fc7828010802f004c15c86250f2a154c425869b0e0e006c72f8017129d005600d800914be008402d89b8800b00240028a4f07620bec0028013087a41c424f8015003e00dc125925f1f4e05cc02a8584803f3c14016401d80fa4de200bc707002641c4132801b0d2a001434288a71cbe26ec2e0801c8013004c00d8e87002e019c0ac80091d9e107405b83d304564d140d04017802e3a1a000c0131d0e000400cc49f007500067438381003e009428e80010dfe0064009801b14b619d401140259d0e000437f8381003e0064527401f9d0e000428e801b0c1a007c2a1808f150a001434d84b9121e)) (q (ReplayFast.packedGroup 2 0x3a1c94280048007000c004c09300ea000453c86810036183453a83f50012243c4c290cb01490026000807f1499001601380448003004c0048001000a285c00c8e86800b001400880271d0e0564761800b06ee012a008c003005a405c743400580fa1474009801b087a007400282b9002a127c00b8951136a) (q (ReplayFast.packedGroup 1 0x1c0ac807d0002004c00d860d14f2189400289e90d2e118c4db867f1f7a00ac01492c50f9a29bc2db8a710c660032003c00725e5001600480010006) (ReplayFast.packedGroup 0 0x78013001244fc00480031d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30549 : (runProg 6 (evenMask 217) (s30549,get4 s30549 0) p30549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h10 h15 h32 h42 h52 h64 h74 h78 h96 h100 h103 h110 h111 h114 h120 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s30549 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z954,Z5493,Z954,Z954⟩,⟨Z1743,(R Z6792 u64 64),Z1743,Z1743⟩,⟨(R u117 Z2749 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4359 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1118,Z1118⟩,⟨(R u103 Z2022 103),(R Z7021 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),(R (R (R Z4983 u15 15) u32 32) u96 96),(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1274 121),Z5998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z7337,Z2247,Z2247⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5237 u32 32) u42 42) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1447,Z6454,Z1447,Z1447⟩,⟨Z2500,(R Z7530 u64 64),Z2500,Z2500⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5519 u32 32) u96 96),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u4 Z1822 4),Z6834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2789 117),Z7818,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,(R (R (R Z4446 u32 32) u96 96) u114 114),Z281,Z281⟩,⟨Z1136,(R (R Z5652 u32 32) u96 96),Z1136,Z1136⟩,⟨(R u103 Z2060 103),Z7189,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z3037 121)⟩,⟨⟨Z544,(R Z5028 u15 15),Z544,Z544⟩,⟨(R Z1335 u74 74),Z6202,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2299,Z7417,Z2299,Z2299⟩,Z3378⟩,⟨⟨(R Z755 u111 111),(R Z5289 u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1500,Z6538,Z1500,Z1500⟩,⟨Z2585,(R (R Z7631 u64 64) u111 111),Z2585,Z2585⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z6905,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4576 u42 42) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R Z5772 u42 42),Z1172,Z1172⟩,⟨(R u121 Z2128 121),Z7230,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3175⟩,⟨⟨(R u68 Z589 68),(R Z5078 u42 42),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1373,Z6302,Z1373,Z1373⟩,⟨Z2350,Z7447,Z2350,Z2350⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R Z6638 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u52 Z2677 52),(R Z7651 u64 64),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4100 u15 15) u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1093,Z1093⟩,⟨Z1957,Z6948,Z1957,Z1957⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4679 u114 114) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1209,(R Z5843 u120 120),Z1209,Z1209⟩,⟨Z2210,Z7278,Z2210,Z2210⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z633 78),(R (R Z5126 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,Z6350,Z1398,Z1398⟩,⟨Z2458,(R Z7476 u111 111),Z2458,Z2458⟩,Z3493⟩,⟨⟨Z892,Z5430,Z892,Z892⟩,⟨(R Z1600 u96 96),Z6725,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7679 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3797,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z964,(R Z5504 u120 120),Z964,Z964⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6805 u64 64),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2753,(R Z7753 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z225,(R Z4411 u124 124),Z225,Z225⟩,⟨Z1122,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1122,Z1122⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7026 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R (R Z2998 u114 114) u124 124)⟩,⟨⟨Z517,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z6028 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u42 42),(R Z7352 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3337⟩,⟨⟨Z733,(R (R (R Z5241 u32 32) u96 96) u114 114),Z733,Z733⟩,⟨Z1472,Z6470,Z1472,Z1472⟩,⟨(R (R Z2504 u110 110) u111 111),Z7567,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5551,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z6847 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),(R (R Z7829 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1151,(R Z5670 u42 42),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z7193,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z551 4),(R Z5035 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1339 u74 74),(R Z6222 u111 111),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2310,Z7426,Z2310,Z2310⟩,Z3385⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5314 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1518,(R Z6553 u110 110),Z1518,Z1518⟩,⟨Z2658,Z7637,Z2658,Z2658⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3881,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6916 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z347 4),Z4592,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5780 u42 42) u124 124),Z1179,Z1179⟩,⟨(R Z2183 u110 110),(R Z7235 u111 111),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨Z618,(R (R Z5089 u32 32) u96 96),Z618,Z618⟩,⟨Z1378,Z6314,Z1378,Z1378⟩,⟨(R (R Z2370 u14 14) u42 42),Z7455,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3441⟩,⟨⟨(R u65 Z845 65),(R Z5386 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z6662 u111 111),Z1568,Z1568⟩,⟨(R u52 Z2683 52),(R Z7659 u64 64),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4175 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R (R Z5623 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1969,(R Z6970 u64 64),Z1969,Z1969⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4706,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5855 u114 114),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2223,(R (R Z7287 u110 110) u111 111),Z2223,Z2223⟩,Z3246⟩,⟨⟨Z638,(R Z5174 u120 120),Z638,Z638⟩,⟨Z1410,Z6370,Z1410,Z1410⟩,⟨Z2465,(R Z7482 u64 64),Z2465,Z2465⟩,Z3501⟩,⟨⟨(R Z913 u114 114),(R (R Z5435 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1659,Z6752,Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3803,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z969,(R (R (R Z5511 u32 32) u42 42) u96 96),Z969,Z969⟩,⟨Z1789,Z6821,Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R Z7759 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z253 u2 2) u14 14),(R (R Z4434 u32 32) u96 96),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1126,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1126,Z1126⟩,⟨Z2042,(R (R Z7035 u64 64) u111 111),Z2042,Z2042⟩,(R u57 Z3003 57)⟩,⟨⟨Z526,(R Z4994 u15 15),Z526,Z526⟩,⟨(R u10 Z1300 10),(R Z6086 u110 110),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2281,Z7398,Z2281,Z2281⟩,Z3353⟩,⟨⟨Z739,(R (R Z5245 u32 32) u96 96),Z739,Z739⟩,⟨Z1484,Z6502,Z1484,Z1484⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5565,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z6870 u110 110),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7836 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z321,(R (R (R Z4460 u32 32) u96 96) u124 124),Z321,Z321⟩,⟨Z1158,(R (R Z5757 u42 42) u120 120),Z1158,Z1158⟩,⟨(R u121 Z2112 121),(R Z7201 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R (R (R Z5044 u15 15) u114 114) u124 124),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1347,Z6253,Z1347,Z1347⟩,⟨Z2319,(R Z7431 u111 111),Z2319,Z2319⟩,Z3412⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5340 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),Z6580,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2662 u116 116),(R Z7642 u64 64),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z6933,Z1928,Z1928⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z361 68),Z4616,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,Z5797,Z1186,Z1186⟩,⟨(R (R Z2187 u74 74) u110 110),Z7242,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5118 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1387,Z6328,Z1387,Z1387⟩,⟨Z2407,(R Z7464 u110 110),Z2407,Z2407⟩,Z3469⟩,⟨⟨Z859,(R Z5399 u120 120),Z859,Z859⟩,⟨Z1592,(R (R Z6690 u110 110) u111 111),Z1592,Z1592⟩,⟨(R u52 Z2691 52),(R Z7666 u64 64),(R u52 Z2691 52),(R u52 Z2691 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4220,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1107,(R (R Z5627 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1975 u110 110),Z6977,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5914,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z7299,Z2235,Z2235⟩,(R Z3261 u111 111)⟩,⟨⟨Z651,(R (R Z5195 u32 32) u96 96),Z651,Z651⟩,⟨(R Z1420 u32 32),Z6418,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2475 u64 64),Z7501,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3530⟩,⟨⟨Z917,(R (R (R Z5439 u32 32) u96 96) u120 120),Z917,Z917⟩,⟨(R u65 Z1694 65),Z6767,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2740 117),Z7712,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1803 103),(R Z6825 u110 110),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2762 53),(R Z7778 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4440 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1130,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1130,Z1130⟩,⟨Z2050,Z7177,Z2050,Z2050⟩,(R u57 Z3013 57)⟩,⟨⟨Z538,(R (R (R Z5017 u15 15) u42 42) u120 120),Z538,Z538⟩,⟨Z1315,Z6170,Z1315,Z1315⟩,⟨(R (R Z2293 u100 100) u124 124),Z7405,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3372⟩,⟨⟨Z748,Z5277,Z748,Z748⟩,⟨Z1496,(R Z6521 u111 111),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7600,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5588 u32 32) u42 42) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R (R Z6882 u64 64) u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7843 u110 110) u111 111),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z328,(R Z4558 u42 42),Z328,Z328⟩,⟨Z1164,(R (R Z5765 u42 42) u124 124),Z1164,Z1164⟩,⟨(R u121 Z2121 121),(R Z7211 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z566 4),(R Z5069 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,(R Z6282 u111 111),Z1364,Z1364⟩,⟨(R (R Z2344 u110 110) u111 111),Z7439,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3418⟩,⟨⟨Z793,(R (R Z5345 u32 32) u96 96),Z793,Z793⟩,⟨(R u78 Z1536 78),(R Z6614 u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u52 Z2668 52),Z7646,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1079,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1079,Z1079⟩,⟨Z1942,Z6940,Z1942,Z1942⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z371 68),(R Z4636 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1198,Z5837,Z1198,Z1198⟩,⟨Z2194,(R Z7256 u64 64),Z2194,Z2194⟩,Z3211⟩,⟨⟨(R u78 Z628 78),(R (R Z5122 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1391,(R Z6337 u111 111),Z1391,Z1391⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7470 u110 110),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3473⟩,⟨⟨(R Z887 u2 2),(R Z5414 u120 120),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1596,(R (R Z6708 u64 64) u111 111),Z1596,Z1596⟩,⟨(R u53 Z2725 53),(R Z7674 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4275 u42 42),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z5631 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u103 Z2009 103),(R Z6991 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1265 121),Z5982,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,(R Z7319 u64 64),Z2239,Z2239⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u78 Z692 78),(R (R Z5222 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6434 u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2479 u64 64),(R Z7508 u110 110),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3540⟩,⟨⟨Z941,(R Z5478 u124 124),Z941,Z941⟩,⟨Z1724,Z6782,Z1724,Z1724⟩,⟨(R u117 Z2744 117),(R Z7720 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R (R Z5495 u114 114) u120 120),Z956,Z956⟩,⟨(R (R Z1761 u100 100) u114 114),Z6794,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u117 Z2750 117),(R (R Z7731 u64 64) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4364,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z5636 u32 32) u96 96),Z1119,Z1119⟩,⟨(R (R u103 Z2024 103) u111 111),Z7022,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u121 Z2978 121)⟩,⟨⟨Z493,(R (R (R Z4984 u15 15) u32 32) u96 96),Z493,Z493⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z7338,Z2248,Z2248⟩,Z3317⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z5238 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1450,Z6456,Z1450,Z1450⟩,⟨(R (R Z2501 u110 110) u111 111),Z7540,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5520 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z6835 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7819 u110 110),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4448 u32 32) u96 96) u114 114),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1137,(R Z5664 u42 42),Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z7190,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z3038 121)⟩,⟨⟨Z545,(R Z5029 u15 15),Z545,Z545⟩,⟨Z1336,Z6210,Z1336,Z1336⟩,⟨Z2302,(R Z7422 u64 64),Z2302,Z2302⟩,Z3380⟩,⟨⟨(R Z756 u111 111),(R Z5294 u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1505,Z6541,Z1505,Z1505⟩,⟨Z2613,Z7633,Z2613,Z2613⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6906,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4579 u42 42) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R Z5774 u42 42) u114 114),Z1176,Z1176⟩,⟨Z2131,Z7232,Z2131,Z2131⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z5082 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1374,Z6306,Z1374,Z1374⟩,⟨Z2351,Z7448,Z2351,Z2351⟩,Z3427⟩,⟨⟨(R u1 Z817 1),(R (R Z5350 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R Z6642 u111 111),Z1553,Z1553⟩,⟨(R u52 Z2678 52),Z7655,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4108 u15 15) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R (R Z5620 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1962,(R Z6956 u111 111),Z1962,Z1962⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R Z4690 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R Z5849 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2212,(R Z7279 u110 110),Z2212,Z2212⟩,Z3237⟩,⟨⟨(R u78 Z634 78),Z5131,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1403,Z6358,Z1403,Z1403⟩,⟨Z2459,(R Z7478 u64 64),Z2459,Z2459⟩,Z3495⟩,⟨⟨Z895,(R (R Z5431 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1602 u96 96),(R Z6730 u64 64),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2731 53),(R Z7681 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5506 u124 124),Z966,Z966⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨(R u53 Z2754 53),Z7754,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,(R (R Z4424 u32 32) u96 96),Z228,Z228⟩,⟨Z1123,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1123,Z1123⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7030 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2999⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4989 u15 15) u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1282,Z6042,Z1282,Z1282⟩,⟨(R Z2268 u42 42),(R Z7361 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3341⟩,⟨⟨Z734,(R (R Z5242 u32 32) u96 96),Z734,Z734⟩,⟨Z1473,(R Z6492 u64 64),Z1473,Z1473⟩,⟨(R Z2505 u111 111),Z7568,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5552,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z6852 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z315,(R (R (R Z4456 u32 32) u96 96) u120 120),Z315,Z315⟩,⟨Z1153,(R Z5689 u120 120),Z1153,Z1153⟩,⟨(R u57 Z2097 57),Z7196,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u52 Z3072 52)⟩,⟨⟨(R u4 Z554 4),(R Z5040 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1340 u74 74),(R Z6232 u64 64),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2313,Z7427,Z2313,Z2313⟩,Z3386⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5322,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6557 u111 111),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2659,Z7638,Z2659,Z2659⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5608 u32 32) u42 42) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z6920,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z351 4),Z4596,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z5781 u42 42),Z1180,Z1180⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7237 u64 64),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3183⟩,⟨⟨Z619,(R (R Z5102 u32 32) u96 96),Z619,Z619⟩,⟨Z1379,Z6318,Z1379,Z1379⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7457 u110 110),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3443⟩,⟨⟨(R u65 Z849 65),Z5392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,(R Z6664 u111 111),Z1571,Z1571⟩,⟨(R u52 Z2684 52),Z7660,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4196,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R (R Z5624 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z6971,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4718 u120 120),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5860 u114 114) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2224,(R (R Z7289 u64 64) u110 110),Z2224,Z2224⟩,(R Z3258 u111 111)⟩,⟨⟨Z639,(R (R Z5179 u114 114) u120 120),Z639,Z639⟩,⟨(R Z1415 u32 32),(R Z6400 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2467,(R (R Z7483 u110 110) u111 111),Z2467,Z2467⟩,Z3505⟩,⟨⟨(R Z914 u114 114),(R (R Z5436 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u1 Z1663 1),Z6753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z7691,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5512 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1790 u39 39),Z6822,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2758 53),(R Z7762 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z4436 u32 32) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1127,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨Z2044,Z7173,Z2044,Z2044⟩,(R u57 Z3010 57)⟩,⟨⟨Z531,(R Z4995 u15 15),Z531,Z531⟩,⟨(R u10 Z1302 10),(R Z6090 u111 111),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7399,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3355⟩,⟨⟨Z742,(R (R Z5246 u32 32) u96 96),Z742,Z742⟩,⟨Z1485,Z6512,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7582,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5568 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z6873 u64 64),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2845 117),(R (R Z7837 u110 110) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4463 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1160,(R Z5759 u42 42),Z1160,Z1160⟩,⟨(R u121 Z2115 121),Z7204,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R (R Z5048 u15 15) u124 124),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1349,Z6262,Z1349,Z1349⟩,⟨Z2320,(R Z7433 u64 64),Z2320,Z2320⟩,Z3413⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1533,Z6602,Z1533,Z1533⟩,⟨(R Z2663 u116 116),Z7643,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1070,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1070,Z1070⟩,⟨Z1935,Z6934,Z1935,Z1935⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z365 68),Z4624,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1189,Z5822,Z1189,Z1189⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7244 u110 110),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5119 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1388,Z6330,Z1388,Z1388⟩,⟨Z2413,(R Z7465 u111 111),Z2413,Z2413⟩,Z3470⟩,⟨⟨Z864,(R (R Z5404 u114 114) u120 120),Z864,Z864⟩,⟨Z1593,(R (R Z6692 u110 110) u111 111),Z1593,Z1593⟩,⟨(R u53 Z2721 53),Z7667,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4248,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R Z6978 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5923,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u111 111),Z7301,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z680 78),(R (R Z5209 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1422,Z6422,Z1422,Z1422⟩,⟨Z2476,Z7502,Z2476,Z2476⟩,Z3531⟩,⟨⟨Z935,(R (R (R Z5440 u32 32) u96 96) u124 124),Z935,Z935⟩,⟨(R u65 Z1700 65),Z6773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),(R Z7717 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5516 u32 32) u96 96),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1805,(R Z6826 u111 111),Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z7786 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4442 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1132,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1132,Z1132⟩,⟨(R Z2052 u39 39),Z7182,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z3014 57)⟩,⟨⟨Z540,(R (R Z5019 u15 15) u42 42),Z540,Z540⟩,⟨Z1316,Z6174,Z1316,Z1316⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7410 u64 64),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3373⟩,⟨⟨Z752,(R Z5282 u124 124),Z752,Z752⟩,⟨Z1497,(R Z6532 u64 64),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z6902,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u52 Z2866 52),(R (R Z7845 u64 64) u110 110),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z334,(R Z4562 u42 42),Z334,Z334⟩,⟨Z1165,(R Z5766 u42 42),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z7220,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z577 68),(R Z5070 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,(R Z6292 u64 64),Z1367,Z1367⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7440 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3420⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1543 78),(R Z6618 u111 111),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u52 Z2671 52),Z7647,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1087,Z1087⟩,⟨Z1948,Z6941,Z1948,Z1948⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),(R Z4640 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R Z5838 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,(R Z7261 u110 110),Z2196,Z2196⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1392,(R Z6338 u111 111),Z1392,Z1392⟩,⟨Z2454,(R Z7473 u64 64),Z2454,Z2454⟩,Z3488⟩,⟨⟨(R Z888 u2 2),(R (R Z5418 u32 32) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1597,Z6714,Z1597,Z1597⟩,⟨(R u53 Z2726 53),(R Z7675 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4291 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1115,Z1115⟩,⟨(R u103 Z2010 103),(R Z7000 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R Z4972 u15 15),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1268 121),Z5983,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),Z7320,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5227,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1444 u124 124),(R Z6448 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2497,(R Z7511 u64 64),Z2497,Z2497⟩,Z3546⟩,⟨⟨Z942,Z5481,Z942,Z942⟩,⟨(R (R Z1734 u2 2) u42 42),Z6784,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u117 Z2745 117),(R Z7722 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,(R (R Z5496 u114 114) u124 124),Z958,Z958⟩,⟨(R (R Z1762 u100 100) u114 114),Z6800,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u117 Z2751 117),(R Z7740 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4371 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R (R Z5637 u32 32) u96 96),Z1120,Z1120⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7023 u110 110),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z514 u15 15),(R (R (R (R Z4985 u15 15) u32 32) u96 96) u114 114),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1277 121),(R Z6014 u110 110),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R Z7339 u110 110),Z2249,Z2249⟩,Z3319⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z5239 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1469,Z6462,Z1469,Z1469⟩,⟨(R (R Z2502 u110 110) u111 111),Z7552,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z5548 u42 42) u124 124),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u4 Z1827 4),(R Z6838 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7820 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4452 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1146,(R Z5665 u42 42),Z1146,Z1146⟩,⟨(R (R Z2082 u100 100) u120 120),Z7191,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨Z546,(R (R Z5032 u15 15) u120 120),Z546,Z546⟩,⟨(R Z1337 u74 74),Z6212,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2304,Z7423,Z2304,Z2304⟩,Z3382⟩,⟨⟨(R Z757 u111 111),Z5297,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1507,Z6545,Z1507,Z1507⟩,⟨(R u52 Z2623 52),Z7635,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3879,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6911,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z345 4),(R Z4583 u42 42),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R (R Z5776 u42 42) u114 114) u124 124),Z1177,Z1177⟩,⟨Z2164,Z7233,Z2164,Z2164⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z592 68),Z5083,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,Z6309,Z1375,Z1375⟩,⟨Z2356,(R Z7449 u110 110),Z2356,Z2356⟩,Z3428⟩,⟨⟨(R u65 Z840 65),(R (R Z5351 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R Z6658 u110 110),Z1564,Z1564⟩,⟨(R u52 Z2679 52),(R Z7656 u110 110),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4112 u15 15) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1099,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1099,Z1099⟩,⟨Z1963,(R Z6958 u64 64),Z1963,Z1963⟩,(R u121 Z2938 121)⟩,⟨⟨Z384,(R Z4695 u120 120),Z384,Z384⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5853 u114 114) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2215,(R Z7282 u64 64),Z2215,Z2215⟩,Z3242⟩,⟨⟨(R u78 Z635 78),(R Z5134 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1404,Z6361,Z1404,Z1404⟩,⟨Z2461,(R Z7479 u110 110),Z2461,Z2461⟩,Z3498⟩,⟨⟨Z901,(R (R (R Z5433 u32 32) u42 42) u96 96),Z901,Z901⟩,⟨(R Z1603 u96 96),Z6749,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7682 u110 110) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5508,Z967,Z967⟩,⟨(R Z1787 u39 39),Z6818,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2755 53),(R Z7755 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),(R (R (R Z4430 u32 32) u42 42) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1124,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1124,Z1124⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7031 u110 110) u111 111),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1288,Z6061,Z1288,Z1288⟩,⟨Z2269,(R Z7382 u64 64),Z2269,Z2269⟩,Z3351⟩,⟨⟨Z736,(R (R (R Z5243 u32 32) u96 96) u120 120),Z736,Z736⟩,⟨Z1474,Z6493,Z1474,Z1474⟩,⟨(R Z2506 u110 110),(R Z7574 u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5558,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z6868 u64 64),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2821 53),(R Z7833 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u103 Z316 103),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1154,(R Z5696 u114 114),Z1154,Z1154⟩,⟨(R u57 Z2100 57),Z7197,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z5041 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,Z6234,Z1341,Z1341⟩,⟨Z2316,Z7428,Z2316,Z2316⟩,Z3388⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5324 u124 124),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6568 u64 64),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2660 u116 116),(R Z7639 u110 110),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5609 u32 32) u42 42) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z6926,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z352 4),(R Z4608 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R (R Z5786 u42 42) u124 124),Z1181,Z1181⟩,⟨(R (R Z2185 u74 74) u110 110),Z7238,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3199⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5115 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1381,Z6322,Z1381,Z1381⟩,⟨Z2402,Z7461,Z2402,Z2402⟩,Z3445⟩,⟨⟨(R u65 Z851 65),(R Z5393 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,(R Z6672 u64 64),Z1590,Z1590⟩,⟨(R u52 Z2689 52),Z7661,(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3725⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z4203 u32 32) u96 96),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1104,(R (R Z5625 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1972 u110 110),Z6972,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),(R Z4724 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5866 u124 124),Z1235,Z1235⟩,⟨Z2225,(R (R Z7291 u64 64) u111 111),Z2225,Z2225⟩,Z3259⟩,⟨⟨Z640,(R Z5183 u120 120),Z640,Z640⟩,⟨Z1418,Z6402,Z1418,Z1418⟩,⟨Z2469,(R (R Z7485 u64 64) u110 110),Z2469,Z2469⟩,Z3506⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2738 117),(R Z7696 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z5513 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1791 u39 39),Z6823,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2760 53),(R (R Z7765 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4438 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1128,(R (R Z5646 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2046,Z7174,Z2046,Z2046⟩,(R u57 Z3011 57)⟩,⟨⟨Z532,(R Z5000 u15 15),Z532,Z532⟩,⟨(R u10 Z1305 10),(R Z6098 u64 64),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R Z2290 u100 100),Z7400,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3357⟩,⟨⟨Z743,(R Z5268 u42 42),Z743,Z743⟩,⟨Z1487,(R Z6517 u110 110),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1018 u116 116),Z5571,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1871,(R Z6877 u64 64),Z1871,Z1871⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7839 u64 64) u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4464 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1161,(R Z5761 u42 42),Z1161,Z1161⟩,⟨(R u121 Z2117 121),Z7205,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z563 4),(R Z5056 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,Z6270,Z1358,Z1358⟩,⟨Z2321,Z7434,Z2321,Z2321⟩,Z3415⟩,⟨⟨(R u78 Z786 78),(R (R Z5343 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1534 78),Z6606,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2665,Z7644,Z2665,Z2665⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3935 u42 42),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),Z1076,Z1076⟩,⟨Z1937,Z6935,Z1937,Z1937⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z366 68),Z4632,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1192,(R Z5826 u114 114),Z1192,Z1192⟩,⟨Z2189,(R Z7247 u64 64),Z2189,Z2189⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z626 78),(R (R Z5120 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1389,(R Z6334 u110 110),Z1389,Z1389⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7467 u64 64),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3471⟩,⟨⟨Z882,(R Z5408 u120 120),Z882,Z882⟩,⟨Z1594,(R (R Z6697 u64 64) u110 110),Z1594,Z1594⟩,⟨(R u53 Z2722 53),(R Z7672 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4263 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1110,Z1110⟩,⟨(R u103 Z2004 103),(R Z6981 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2946⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),Z5970,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u111 111),(R Z7306 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3293⟩,⟨⟨(R u78 Z681 78),Z5214,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1441 u96 96),Z6426,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2477 u64 64),Z7505,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3536⟩,⟨⟨Z938,(R (R Z5441 u32 32) u96 96),Z938,Z938⟩,⟨(R u65 Z1703 65),Z6779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2742 117),Z7718,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),(R Z6828 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2787 117),(R Z7790 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4443 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1134,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1134,Z1134⟩,⟨Z2056,(R Z7187 u64 64),Z2056,Z2056⟩,(R u57 Z3015 57)⟩,⟨⟨Z541,(R Z5021 u15 15),Z541,Z541⟩,⟨Z1325,Z6186,Z1325,Z1325⟩,⟨Z2295,Z7411,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R Z753 u111 111),Z5285,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1498,Z6533,Z1498,Z1498⟩,⟨(R u52 Z2575 52),(R (R Z7627 u110 110) u111 111),(R u52 Z2575 52),(R u52 Z2575 52)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6903,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u52 Z2878 52),(R (R Z7847 u64 64) u111 111),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4567 u42 42) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1166,(R (R Z5768 u42 42) u114 114),Z1166,Z1166⟩,⟨(R u121 Z2125 121),Z7227,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z580 68),Z5073,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1368,Z6294,Z1368,Z1368⟩,⟨(R Z2346 u110 110),(R Z7443 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3422⟩,⟨⟨(R u78 Z799 78),(R (R Z5347 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1545 78),(R Z6626 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u52 Z2672 52),(R Z7648 u110 110),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4088 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R (R Z5617 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1951,(R Z6942 u110 110),Z1951,Z1951⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z373 68),Z4656,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1205,(R (R Z5839 u114 114) u120 120),Z1205,Z1205⟩,⟨Z2198,Z7266,Z2198,Z2198⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,(R Z6340 u111 111),Z1393,Z1393⟩,⟨Z2455,Z7474,Z2455,Z2455⟩,Z3489⟩,⟨⟨(R Z889 u2 2),Z5423,(R Z889 u2 2),(R Z889 u2 2)⟩,⟨Z1598,Z6716,Z1598,Z1598⟩,⟨(R u53 Z2727 53),(R Z7677 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4303 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z5633 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u103 Z2013 103),(R Z7005 u110 110),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96),(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R u121 Z1270 121),Z5984,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),Z7332,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z5228,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6450,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2498,Z7516,Z2498,Z2498⟩,Z3547⟩,⟨⟨Z948,Z5487,Z948,Z948⟩,⟨(R Z1735 u2 2),Z6787,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u117 Z2747 117),(R Z7726 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R Z5500 u124 124),Z961,Z961⟩,⟨(R Z1763 u114 114),(R Z6803 u111 111),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2752 117),(R Z7747 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4372 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1121,Z1121⟩,⟨(R u103 Z2026 103),(R Z7024 u111 111),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R Z6018 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),(R Z7342 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3331⟩,⟨⟨Z732,(R (R Z5240 u32 32) u96 96),Z732,Z732⟩,⟨Z1471,Z6466,Z1471,Z1471⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7556 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z5550 u42 42),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6842,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2810 53),(R Z7822 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R Z4454 u32 32) u96 96) u120 120),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1150,(R (R Z5669 u42 42) u124 124),Z1150,Z1150⟩,⟨Z2083,Z7192,Z2083,Z2083⟩,(R u121 Z3040 121)⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R Z5034 u15 15),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R Z1338 u74 74),(R Z6218 u110 110),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2308,Z7424,Z2308,Z2308⟩,Z3384⟩,⟨⟨Z758,(R Z5303 u120 120),Z758,Z758⟩,⟨Z1509,Z6549,Z1509,Z1509⟩,⟨Z2639,Z7636,Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6913 u110 110),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z346 4),(R Z4584 u42 42),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z5779 u42 42) u120 120),Z1178,Z1178⟩,⟨Z2176,(R Z7234 u110 110),Z2176,Z2176⟩,(R Z3181 u64 64)⟩,⟨⟨Z599,Z5088,Z599,Z599⟩,⟨Z1377,Z6310,Z1377,Z1377⟩,⟨Z2362,(R Z7452 u64 64),Z2362,Z2362⟩,Z3430⟩,⟨⟨(R u65 Z843 65),(R (R Z5378 u42 42) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R Z6660 u110 110),Z1566,Z1566⟩,⟨(R u52 Z2681 52),(R Z7657 u111 111),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4140 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1100,Z1100⟩,⟨Z1966,Z6961,Z1966,Z1966⟩,(R u121 Z2939 121)⟩,⟨⟨Z387,(R Z4699 u124 124),Z387,Z387⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5854 u114 114) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2219,(R Z7286 u64 64),Z2219,Z2219⟩,Z3244⟩,⟨⟨Z637,(R Z5135 u124 124),Z637,Z637⟩,⟨Z1409,Z6362,Z1409,Z1409⟩,⟨Z2463,(R Z7480 u111 111),Z2463,Z2463⟩,Z3500⟩,⟨⟨Z911,(R (R Z5434 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1604 u96 96),Z6750,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z968,(R (R Z5509 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1788 u39 39),Z6819,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2756 53),(R Z7758 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R (R (R Z4432 u32 32) u42 42) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1125,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1125,Z1125⟩,⟨Z2030,(R (R Z7033 u64 64) u110 110),Z2030,Z2030⟩,(R u57 Z3002 57)⟩,⟨⟨Z525,(R (R Z4992 u15 15) u42 42),Z525,Z525⟩,⟨Z1299,Z6070,Z1299,Z1299⟩,⟨Z2272,(R Z7387 u64 64),Z2272,Z2272⟩,Z3352⟩,⟨⟨Z737,(R (R (R Z5244 u32 32) u96 96) u124 124),Z737,Z737⟩,⟨Z1476,Z6494,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7575 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z5559,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z6869,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),(R Z7834 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1157,(R Z5705 u124 124),Z1157,Z1157⟩,⟨(R u57 Z2102 57),(R Z7198 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z5042 u15 15) u114 114),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1346,Z6246,Z1346,Z1346⟩,⟨Z2318,(R Z7430 u110 110),Z2318,Z2318⟩,Z3390⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5327 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1531,Z6570,Z1531,Z1531⟩,⟨(R Z2661 u116 116),(R Z7640 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5610 u32 32) u42 42) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z6931 u64 64),Z1924,Z1924⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z353 4),(R Z4612 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R Z5792 u120 120),Z1182,Z1182⟩,⟨(R Z2186 u74 74),Z7240,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3202⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5117 u32 32) u42 42) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1384,Z6326,Z1384,Z1384⟩,⟨Z2404,Z7462,Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u65 Z854 65),Z5398,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1591,(R Z6688 u64 64),Z1591,Z1591⟩,⟨(R u52 Z2690 52),(R Z7663 u110 110),(R u52 Z2690 52),(R u52 Z2690 52)⟩,Z3726⟩⟩,⟨⟨⟨Z175,(R (R Z4204 u32 32) u96 96),Z175,Z175⟩,⟨Z1105,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1105,Z1105⟩,⟨(R Z1974 u110 110),Z6976,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),(R Z4727 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5872 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z7295,Z2230,Z2230⟩,(R Z3260 u111 111)⟩,⟨⟨Z641,(R Z5184 u124 124),Z641,Z641⟩,⟨(R Z1419 u32 32),Z6409,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2472,(R (R Z7487 u64 64) u111 111),Z2472,Z2472⟩,Z3527⟩,⟨⟨(R Z916 u114 114),(R (R Z5438 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1692 65),(R Z6763 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2739 117),Z7706,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R (R Z5514 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1802 103),Z6824,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2761 53),(R (R Z7767 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4439 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1129,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1129,Z1129⟩,⟨Z2047,Z7176,Z2047,Z2047⟩,(R u57 Z3012 57)⟩,⟨⟨Z535,(R (R Z5013 u15 15) u42 42),Z535,Z535⟩,⟨Z1310,(R Z6100 u64 64),Z1310,Z1310⟩,⟨(R (R Z2292 u100 100) u124 124),Z7401,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3359⟩,⟨⟨Z745,(R (R Z5274 u42 42) u124 124),Z745,Z745⟩,⟨Z1495,(R Z6518 u110 110),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z5585 u124 124),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R (R Z6878 u110 110) u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R (R Z7841 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4468 u32 32) u96 96),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1163,(R (R Z5764 u42 42) u120 120),Z1163,Z1163⟩,⟨(R u121 Z2119 121),Z7209,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5060 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R Z6278 u110 110),Z1363,Z1363⟩,⟨(R (R Z2342 u110 110) u111 111),Z7438,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3417⟩,⟨⟨(R u78 Z788 78),(R (R Z5344 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1535,Z6610,Z1535,Z1535⟩,⟨(R u52 Z2667 52),Z7645,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4056 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1077,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1077,Z1077⟩,⟨Z1939,Z6938,Z1939,Z1939⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z367 68),(R Z4634 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1195,(R Z5835 u124 124),Z1195,Z1195⟩,⟨Z2193,Z7251,Z2193,Z2193⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1390,(R Z6336 u110 110),Z1390,Z1390⟩,⟨(R (R Z2425 u15 15) u39 39),Z7468,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3472⟩,⟨⟨(R Z885 u2 2),Z5410,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1595,(R (R Z6700 u64 64) u110 110),Z1595,Z1595⟩,⟨(R u53 Z2724 53),Z7673,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4264 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R (R Z5630 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u103 Z2007 103),Z6986,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z431 65),(R Z4959 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5981,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),Z7308,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u78 Z686 78),Z5215,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6428,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2478 u64 64),Z7506,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3538⟩,⟨⟨Z940,(R (R Z5442 u32 32) u96 96),Z940,Z940⟩,⟨Z1712,Z6781,Z1712,Z1712⟩,⟨(R u117 Z2743 117),(R Z7719 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1815 u100 100),Z6833,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2788 117),(R (R Z7791 u110 110) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z277,(R (R Z4444 u32 32) u96 96),Z277,Z277⟩,⟨Z1135,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1135,Z1135⟩,⟨(R u103 Z2058 103),Z7188,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z3036 121)⟩,⟨⟨Z543,(R Z5022 u15 15),Z543,Z543⟩,⟨Z1329,Z6193,Z1329,Z1329⟩,⟨Z2297,Z7412,Z2297,Z2297⟩,Z3376⟩,⟨⟨(R Z754 u111 111),(R Z5288 u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1499,Z6537,Z1499,Z1499⟩,⟨(R u52 Z2576 52),(R (R Z7629 u64 64) u110 110),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5591 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z6904,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),(R (R (R Z7850 u64 64) u110 110) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4574 u42 42) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,(R Z5769 u42 42),Z1169,Z1169⟩,⟨(R u121 Z2126 121),Z7228,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3158⟩,⟨⟨(R u68 Z581 68),(R (R Z5075 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1370,Z6298,Z1370,Z1370⟩,⟨(R Z2347 u111 111),Z7445,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3424⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u78 Z1546 78),Z6630,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u52 Z2673 52),(R Z7649 u111 111),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4091 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,(R (R Z5618 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1954,(R Z6945 u64 64),Z1954,Z1954⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),Z4668,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R Z5841 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2207,Z7272,Z2207,Z2207⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z5125 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,(R Z6346 u64 64),Z1394,Z1394⟩,⟨Z2456,(R Z7475 u110 110),Z2456,Z2456⟩,Z3491⟩,⟨⟨(R Z890 u2 2),Z5424,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1599,Z6719,Z1599,Z1599⟩,⟨(R u53 Z2728 53),(R Z7678 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4320 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1117,Z1117⟩,⟨(R u103 Z2016 103),(R Z7015 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),(R (R (R Z4982 u15 15) u32 32) u96 96),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1271 121),Z5989,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z7333,Z2242,Z2242⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z5235 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6453,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2499,Z7525,Z2499,Z2499⟩,Z3548⟩,⟨⟨Z952,(R Z5490 u120 120),Z952,Z952⟩,⟨(R (R Z1736 u2 2) u42 42),Z6788,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u117 Z2748 117),(R (R Z7727 u110 110) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30549 ok30549)
