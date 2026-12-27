import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 1080981567239487574) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 927853687049044106) (lf 8486511182484352008250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803301) (lf 999890386271125518) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3457383) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 918836583665713180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595533) (lf 9298194954321929224270) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 84672461881366) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422773267) (lf 136348502523932) (lf 3422773267) (lf 3422773267)) (node (lf 1515673) (lf 139649654046764) (lf 1515673) (lf 1515673)) (node (lf 66526426882133) (lf 9150666049822886068324) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007269) (lf 104464342564896) (lf 2007269) (lf 2007269))) (node (node (lf 10478020865789331144716) (lf 1026922978682372154) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161600707) (lf 8855364992568851546158) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 1802339) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211529) (lf 990895284463042616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375437) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 139653278367749) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 1144046259230605370) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 990900779202691086) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849681) (lf 1117004865827602460) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906933904) (lf 1117015860944044116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 7674701301061115166742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981046451145187332) (lf 113254932512773) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150619963546) (lf 1026933971449659436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 1022420478901846028) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440295513) (lf 14765293604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12819030159) (lf 112155823800325) (lf 12819030159) (lf 12819030159)) (node (lf 1026932878649892996) (lf 1144031964773924910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 5903651734897633214476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 990906279847919676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 139654083772421) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 9298122895628379537484) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 990876590349172756) (lf 1859787) (lf 1859787))) (node (node (lf 11745222795) (lf 3375485) (lf 11745222795) (lf 11745222795)) (node (lf 12685041829) (lf 138546787287068) (lf 12685041829) (lf 12685041829)) (node (lf 12544308434414017740820) (lf 139654889177172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 90170288537626) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 17046757420) (lf 5972959257) (lf 5972959257)) (node (lf 1564859) (lf 1035951066443415596) (lf 1564859) (lf 1564859)) (node (lf 138553499295948) (lf 124809469280294) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 990896382766727206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455625232) (lf 1080977167783411717) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 9298276001523035996206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 14899724350) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384583) (lf 3318163) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 123151745122332) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1080977167783460942) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 999902481301864468) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 102263507337244) (lf 10805715087) (lf 10805715087)) (node (lf 4228325427) (lf 1117018059967332380) (lf 4228325427) (lf 4228325427)) (node (lf 135804250415255) (lf 1144052858179518550) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 14765211674) (lf 2056371) (lf 2056371))) (node (node (lf 3959644171) (lf 1135002772535476270) (lf 3959644171) (lf 3959644171)) (node (lf 12685090977) (lf 7527109347266800336942) (lf 12685090977) (lf 12685090977)) (node (lf 193520556769360) (lf 120958896332860) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548160517701820) (lf 103365904662576) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11476983971) (lf 125351037140999) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9150512904345811009594) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 14899314700) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 999917878491414608) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1135024762902249558) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 1144037463137452090) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899561) (lf 999895883829346318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 1008908577555300380) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 1144046260572782670) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 6936723451720333836310) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 17045880837) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1008908577555300396) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1144050660095754340) (lf 66526963769429) (lf 66526963769429)) (node (lf 991351) (lf 118757993938976) (lf 991351) (lf 991351))) (node (node (lf 14966595739) (lf 1116994970222804997) (lf 14966595739) (lf 14966595739)) (node (lf 55530505183301) (lf 963865983540953134) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013430876934635680) (lf 15571116136) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326217) (lf 114361557975096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 927853679062138956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 118756785979406) (lf 811051) (lf 811051))) (node (node (lf 79174300680324) (lf 3424627) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 963883575726948380) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 1080989262411497556) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 108861718052886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777027746147745798) (lf 125353251864620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064438813) (lf 117653516222508) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867454570648) (lf 16845488142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 8560081975002093977638) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 855771900466610318) (lf 1035940073407561804) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98530627489893313900199942) (lf 9298167915131978907694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 6493974566855176880140) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 122060556173372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3473751) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1135043453861691397) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 9298167931624653324364) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 7674566191972782178324) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 12685090965) (lf 1035945568885194780) (lf 12685090965) (lf 12685090965)) (node (lf 48934106587159) (lf 9150593984532266614870) (lf 48934106587159) (lf 48934106587159)) (node (lf 679987) (lf 91269800181786) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 918829990421299246) (lf 12416393367) (lf 12416393367)) (node (lf 2089151) (lf 139653009899564) (lf 2089151) (lf 2089151)) (node (lf 140202833862871) (lf 138003474677808) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089211) (lf 108862791794726) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 1117005966346223694) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 7896125300132025040954) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 7231970430594467725324) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 8560262135479863541828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3473761) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 837765192095219740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 8265105228598277226574) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484325) (lf 999903580813508628) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 8926167068) (lf 11879456909) (lf 11879456909)) (node (lf 4228325399) (lf 1135033558256893980) (lf 4228325399) (lf 4228325399)) (node (lf 135804653068487) (lf 1144039664710877280) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 990883188224344096) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 139649654775854) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222612656) (lf 8264979110216524578862) (lf 104466222612656) (lf 104466222612656)) (node (lf 1585320401054597152) (lf 138003474792510) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555360443547838) (lf 990899681972748336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348921001831055364) (lf 131950321729620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 1026922976333430842) (lf 14564335817) (lf 14564335817)) (node (lf 108807456308923179341512744) (lf 6936651389728249266190) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260721) (lf 14899871824) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 139653010219104) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 9298185936127558189114) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579048063144) (lf 101164599672846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 1116994970222805020) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556881) (lf 1008923970718318676) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 96767089967126) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 95660598984709) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051498) (lf 1135009369000722476) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103971162662587912732344344) (lf 1144046262183395430) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 127554087092256) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112079) (lf 1135009369605242938) (lf 12819112079) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 1116988373153251374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 5682263784414951669772) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 14899675192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3490127) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1135033558995271782) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 963882476215369804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 127552879132686) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 1117005965339246620) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 1117019159478976596) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 122060555862038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910037) (lf 131948911886341) (lf 1677910037) (lf 1677910037)) (node (lf 1423171021246398492) (lf 1008923970718318636) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 23220338762) (lf 1022420479841370138) (lf 23220338762) (lf 23220338762)) (node (lf 136905775325369) (lf 990893084231794726) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999903581619536014) (lf 1117004866700378188) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 127008023060679) (lf 1144039661355434030) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 8560009903114404757516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335879) (lf 3227993) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 139654889177093) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606491847) (lf 9150666036628746534988) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389533805) (lf 6789149498030877360148) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 8925708295) (lf 5435957263) (lf 5435957263)) (node (lf 16443187349) (lf 139652338728988) (lf 16443187349) (lf 16443187349)) (node (lf 103367511405016791359471638) (lf 9150621006130030886998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 990895282449776666) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 139653278367788) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1022420481854636088) (lf 17114603743) (lf 17114603743)) (node (lf 1711436585663037500) (lf 122060555993126) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813457) (lf 139651802243150) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 8855355991966666555450) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 103363488743436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 8560226107782356140102) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3391845) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 963865983540641820) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395921) (lf 8855446074954330406990) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211047) (lf 999913476418306068) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 123154362794012) (lf 14027202705) (lf 14027202705)) (node (lf 4228177943) (lf 139654083772444) (lf 4228177943) (lf 4228177943)) (node (lf 9076798002144061571270) (lf 9150666047623862812768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 999895885037305888) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 927843786880041018) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366442483872) (lf 9150422825756193669166) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212065) (lf 15235317828) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 990906279042613296) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 138547391594580) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1135009369000935482) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 84671925010446) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 127557845188696) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 1117018059967332357) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 9298194943326812946490) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 104463134605326) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 963882476215304220) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906966728) (lf 1135024762163740756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 101165136543766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 102263507337260) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 1117004865827602476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 990895283120865316) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966546583) (lf 139650459451399) (lf 14966546583) (lf 14966546583)) (node (lf 125907840344261) (lf 8486466139891008454702) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 8560172059089269456956) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1613957) (lf 3375445) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 139653412872294) (lf 3959775267) (lf 3959775267)) (node (lf 43435743043599) (lf 139651667624012) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 82473304375316) (lf 1958115) (lf 1958115))) (node (node (lf 9961593105863866925062) (lf 3473785) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550824083) (lf 123151745450012) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 1135039055815114836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 6936696432321592819738) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 138546786959365) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 1117010363385823276) (lf 2072765) (lf 2072765)) (node (lf 139103322218701) (lf 1022420480512458788) (lf 139103322218701) (lf 139103322218701)) (node (lf 136904835801273) (lf 999902482509824038) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297054836503805968) (lf 139651668041804) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127008023109831) (lf 1144040760867078190) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 990883186882166796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440925) (lf 990910678028714046) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 102258474057756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 1144052857508429900) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 96766955749396) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 8925839388) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675520901268) (lf 1135030259721961500) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 122610110881991) (lf 9298239994716249522262) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 104463939911706) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1080959577006932014) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 139654083772460) (lf 12819308721) (lf 12819308721)) (node (lf 17114587343) (lf 1022424880169648188) (lf 17114587343) (lf 17114587343)) (node (lf 1711436585663037500) (lf 101166881374256) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3422855203) (lf 123154228576340) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 7896134307331279798330) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 114358605185036) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 118760544075846) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7379454317793767374980) (lf 3539301) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 1080959575597105180) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 9150611994532729618510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 14899380244) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 131950321729564) (lf 1812111379) (lf 1812111379)) (node (lf 8120639529) (lf 837765192095219756) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 1144050659827318880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 990895282852429856) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477269) (lf 963872583899070522) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 1144026467215704110) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 120960775381080) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 14765391920) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 17046757460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 8855401027962940342330) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 87970459942926) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 15571075176) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 1117010364258517078) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 8855446063959214129210) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 91268994875406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812062219) (lf 3506535) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 927843783054671900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858316945) (lf 1144040763014561870) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194287) (lf 6789122477532624715798) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 138546786828293) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 918836583665713196) (lf 2039993) (lf 2039993)) (node (lf 53332287348809) (lf 9298240002412830916708) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 990899680899006496) (lf 2023543) (lf 2023543))) (node (node (lf 10805797015) (lf 1035930177802911802) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 9150512897748741242926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 1859804) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 103366441533496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3440973) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 139653278638180) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 9298276008120105762874) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 108861181181966) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 1135019264605519900) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609772716176) (lf 1135030259721961556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312604388730732592) (lf 104463671476246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83572884127876) (lf 8926167084) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 1117005965339246636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 15234859020) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528306077785) (lf 14899511332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14966513807) (lf 112159112200268) (lf 14966513807) (lf 14966513807)) (node (lf 1630279) (lf 8486511175887282241582) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 114361826410556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3359063) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 139654083944560) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 1144031966787190860) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 84672327663636) (lf 1859755) (lf 1859755))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 12685041813) (lf 17046339612) (lf 12685041813) (lf 12685041813)) (node (lf 12544308436063486509076) (lf 8412724221582542372950) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 6789149501329412243482) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 837765192095219717) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1080987063388209196) (lf 17114325179) (lf 17114325179)) (node (lf 16913244364) (lf 15235072038) (lf 16913244364) (lf 16913244364)) (node (lf 1121531562716496056) (lf 104464745218086) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10625756950164750401552) (lf 1080977167783411719) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 1144050656471875630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 96766418878476) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277089) (lf 127556100358206) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646727) (lf 3375457) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 125351036813340) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 1117005965339295822) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 8560136008302017871892) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 102263641554972) (lf 11879456911) (lf 11879456911)) (node (lf 3825623079) (lf 139653278367772) (lf 3825623079) (lf 3825623079)) (node (lf 122609976631495) (lf 8486529217773582450784) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 14899429402) (lf 1859763) (lf 1859763))) (node (node (lf 10404224881745549475850) (lf 1135002772669693998) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685025441) (lf 7600896323561772761134) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 12617277500) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204310388959) (lf 990896383437815856) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013854883) (lf 126450682986501) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9298086856935755857978) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 118761215164496) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 139652338728965) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 8486529196882861523002) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 96766553096206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365801) (lf 1026922976333217820) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556937) (lf 9298276019115222040654) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 7674593214670058078230) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 17046741020) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 1026922976333217836) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 1144052859119042660) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 122060555943968) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805764239) (lf 1116994971095728186) (lf 10805764239) (lf 10805764239)) (node (lf 55531042054213) (lf 1008901980485746734) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 5903597691702104670220) (lf 827491) (lf 827491)) (node (lf 3178765) (lf 118759604551736) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 1117019160351539302) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 7896134317226884448332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 122060555796494) (lf 614443) (lf 614443))) (node (node (lf 918813498284261508) (lf 3473779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 483379) (lf 1008919572671741980) (lf 483379) (lf 483379)) (node (lf 712787) (lf 1117018059967332436) (lf 712787) (lf 712787)) (node (lf 132506789224625) (lf 999913476552523798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429659287) (lf 126450682658821) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 123151745450028) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117012018962432152) (lf 1022420479572934678) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 96768163708966) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999887088542466190) (lf 1080976068271767557) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217785703672605851654) (lf 1144037462332145710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 6936696424625011425292) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 14765490236) (lf 3277079) (lf 3277079)))) (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 1135043454465704056) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606508239) (lf 1144037464345411660) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 990879888884105236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 3506557) (lf 1140973581) (lf 1140973581)) (node (lf 16443220153) (lf 1080981565829988380) (lf 16443220153) (lf 16443220153)) (node (lf 48934106488855) (lf 9298167937122211463254) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 96767358402586) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563877015) (lf 927837189676056622) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 1035953265466703916) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 11811971120) (lf 15101321431) (lf 15101321431)) (node (lf 2056379) (lf 114360350015526) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 1135020364117164037) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 8265060181606887161914) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 990895281510252556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 118760409858116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3490145) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 918829986595848220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 8412679181188222074958) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 104463537258516) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 9060384796) (lf 14026940557) (lf 14026940557)) (node (lf 3825524759) (lf 139653412601884) (lf 3825524759) (lf 3825524759)) (node (lf 122609976533143) (lf 8855473106447699329120) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 91270202834976) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236565) (lf 918836587491065914) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222612640) (lf 8412553062806469427246) (lf 104466222612640) (lf 104466222612640)) (node (lf 1585320401054597152) (lf 1044959920871243838) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555359906676926) (lf 8560172052492199690288) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15369281699) (lf 136347495596037) (lf 15369281699) (lf 15369281699)) (node (lf 15638077641) (lf 1035930175722389562) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 7305586271203111387150) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 127557308317776) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1035953265466703877) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 1144039662160740410) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 990895281644470286) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 1135009369000722460) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 1026938369496236116) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 6936804516513626652694) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 95666437472300) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 139650459451436) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103972048106303450790821912) (lf 9298276032309361573990) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130791) (lf 8560036937906308562980) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595727) (lf 1135009369739460666) (lf 14966595727) (lf 14966595727)) (node (lf 97926681115941660810297348) (lf 1135002771931168814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 5903624713299868942348) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 7674701321951836094524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3244369) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 139653412601861) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1080976068271833164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 5903633724897170210836) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466531) (lf 1135020364117164060) (lf 1466531) (lf 1466531)) (node (lf 117661905731730) (lf 1135033558256894036) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367919390896) (lf 14765178902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797335) (lf 131950455947308) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 1026938369496236076) (lf 1548475) (lf 1548475)) (node (lf 23220338714) (lf 1022420480244023328) (lf 23220338714) (lf 23220338714)) (node (lf 136905641238745) (lf 101166210285606) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999903581216882830) (lf 1135019265209892940) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 118211393151171) (lf 8855473078959908634670) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 87970325725196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 108864402407486) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598023) (lf 3277145) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 139654889250940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 1144046260438564940) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194637) (lf 990883187419037716) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 9060057093) (lf 2214731789) (lf 2214731789)) (node (lf 12684927125) (lf 1035951066443415580) (lf 12684927125) (lf 12684927125)) (node (lf 12618104419007622332438) (lf 9298194958719975735382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 999902481704517658) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1008901982968873006) (lf 12416458905) (lf 12416458905)) (node (lf 12819341497) (lf 1080990361923141676) (lf 12819341497) (lf 12819341497)) (node (lf 140202699579599) (lf 138003474743352) (lf 140202699579599) (lf 140202699579599)) (node (lf 208915598835772) (lf 14765309990) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1335331) (lf 139651802259534) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 9150503897146556252218) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 999903580276637708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 114362497499206) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384601) (lf 3424613) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 1008901980485435420) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192777) (lf 9150593980134220103758) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 114359142055956) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 125351036682245) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570687526) (lf 1135043453861691420) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8191327264458147414166) (lf 9298240000213807661152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 96767761055776) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025429) (lf 102263507550266) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 16845946950) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260675) (lf 114361021104176) (lf 3260675) (lf 3260675))) (node (node (lf 3154452519) (lf 17046339589) (lf 3154452519) (lf 3154452519)) (node (lf 630859) (lf 139650459664442) (lf 630859) (lf 630859)) (node (lf 136904835916005) (lf 6493974567954688507918) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522871) (lf 127558248792168) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 1117018060839911524) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 1144040761672384570) (lf 130306155323589) (lf 130306155323589)) (node (lf 893027) (lf 999906878945787918) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 1008918473160097820) (lf 132503030849705) (lf 132503030849705)) (node (lf 8265082710607389065360) (lf 139652338729044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 7010609507207108591638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182728842672787832836) (lf 102263641554988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105016045559963) (lf 139651667558444) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509721) (lf 1144050660901060720) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 999902482375606308) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819062927) (lf 139650460082234) (lf 12819062927) (lf 12819062927)) (node (lf 918844288368394372) (lf 8855401021365870575662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 107764756545596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3391829) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1135039055815114757) (lf 3959775243) (lf 3959775243)) (node (lf 12322920481182758551622) (lf 8265105227498765598796) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056431) (lf 5903651739295679725588) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 3506553) (lf 11745239183) (lf 11745239183)) (node (lf 12685090995) (lf 126450682986524) (lf 12685090995) (lf 12685090995)) (node (lf 12544182333624451366932) (lf 139654083772500) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 7674566195271317061658) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 138547391594540) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1135024762163740716) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 1022424878559035428) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 103365233573926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756950164750401552) (lf 113258623828046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 8560036924712169029644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490077) (lf 8560262132181328658494) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 113254932512796) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 963883575726997582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 990893083023835156) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 9060057116) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476094877844) (lf 139653009899548) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135804653084887) (lf 1144046261109653590) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 114359544709146) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397643) (lf 1116988373152940037) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819308705) (lf 1135043453861691436) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621446862) (lf 1022425979681292348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1139548161054703836) (lf 990895283926171696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11208532131) (lf 123151745449991) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8265069188806141919290) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 118756651761676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 14765572166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1116988373152940060) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 1144039663502917710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449731119) (lf 127553281785876) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 131950455947292) (lf 3422724115) (lf 3422724115)) (node (lf 8120639513) (lf 963865983540641836) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 1144052858850607200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 8560136014899087638560) (lf 2040053) (lf 2040053))) (node (node (lf 33537319477261) (lf 1008908580172857402) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 927837186387722286) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 14496325720) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 14899609648) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427555) (lf 1008923970718318599) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 9150548933142830039098) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))))) (node (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 1117010363385823239) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 9150593969139103825978) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 7674638246268285353998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885902347) (lf 3539303) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 102260219002908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573321) (lf 9150666037728258162766) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 87970996813846) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 138547391594524) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 927843783054671916) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 1144046262049177700) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 990900780410650656) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797007) (lf 1080966174076698682) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 2056412) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260681) (lf 7674701319752812838968) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 139653278367751) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1144050657277182010) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 114358739402766) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3359091) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174686353) (lf 139651667558428) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 139653009899604) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 7969885235038023893014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 117656670355500) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1135020364117164076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 1022420479036063758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 990888686185218086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966841495) (lf 963882479369502796) (lf 14966841495) (lf 14966841495)) (node (lf 47834058006599) (lf 8855446057362144362542) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598382910851810972958756) (lf 990876589812301836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 990910677894496316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 139654083772423) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 8486511192379956658252) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 6789122476433113088020) (lf 2056395) (lf 2056395))) (node (node (lf 13892968591) (lf 3416479) (lf 13892968591) (lf 13892968591)) (node (lf 12013838485) (lf 1008923970718318620) (lf 12013838485) (lf 12013838485)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 6936723453919357091866) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 10268893333) (lf 10268893333)) (node (lf 1564847) (lf 1117015860944044076) (lf 1564847) (lf 1564847)) (node (lf 138553499295948) (lf 16845684774) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 8560172046994641551398) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1319065) (lf 1080977169327194190) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 1144052855495163950) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 990893082486964236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293473) (lf 999907982081310788) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1187973) (lf 3408225) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 136347495268380) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 1135020364117213262) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 103364025614356) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 112159112134684) (lf 14026940559) (lf 14026940559)) (node (lf 3825623063) (lf 1080990361923141660) (lf 3825623063) (lf 3825623063)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 127553684439066) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 139649654046725) (lf 12550627475) (lf 12550627475)) (node (lf 12416589985) (lf 837765193840148526) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769312) (lf 15235252284) (lf 193520556769312) (lf 193520556769312)) (node (lf 1148555360443678942) (lf 104465416306736) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 126452763508820) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1144027567532654650) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 999880490666328078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178801) (lf 122060556337232) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 139652339114070) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 8855464078357723643962) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803241) (lf 7305739393590442262542) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 1035930175722176540) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 1144050658619359310) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 990883187553255446) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 17045880839) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1035930175722176556) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769417) (lf 9150666050922397696102) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 14765260832) (lf 974951) (lf 974951))) (node (node (lf 12819112087) (lf 1116994971229945914) (lf 12819112087) (lf 12819112087)) (node (lf 55531042086981) (lf 1026916379263664174) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 6493893502061884063756) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 122060556140600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3440975) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 1135033558256893957) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 9150512914241415659596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 14765113358) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 112159649513604) (lf 3506547) (lf 112159649513604) (lf 112159649513604)) (node (lf 417827) (lf 1035941170838618140) (lf 417827) (lf 417827)) (node (lf 679955) (lf 1135032458745249876) (lf 679955) (lf 679955)) (node (lf 1085498367919587536) (lf 114359276273686) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 126452763508780) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 136347495596076) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 138003474464790) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 6936804525309719674918) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999903581619568790) (lf 1080976069681348684) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821732469624815622) (lf 8855464071760653877294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 990879888347234316) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 14899707964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 139271) (lf 3178841) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 139654620815480) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 1144039663368699980) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 8560009907512451268628) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 3539325) (lf 2214731791) (lf 2214731791)) (node (lf 12416491669) (lf 1117010363385823260) (lf 12416491669) (lf 12416491669)) (node (lf 12618104419557713788998) (lf 1144037465016500310) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023669) (lf 990893083426488346) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 927837189810274350) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866543) (lf 1080989262411497516) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 15235153968) (lf 140202833862863) (lf 140202833862863)) (node (lf 2072701) (lf 990910676418101286) (lf 2072701) (lf 2072701))) (node (node (lf 1843361) (lf 1135020364855738446) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 8412634134196832010298) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 999902480764993548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 14765555780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3514795) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 927837185984806940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 9150548944137946316878) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484301) (lf 8560172037099036901396) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 117656670355484) (lf 11879587985) (lf 11879587985)) (node (lf 4228276263) (lf 1117024657037197340) (lf 4228276263) (lf 4228276263)) (node (lf 135804653068439) (lf 9150621011627589025888) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 7674638256163890004000) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 918836587625283642) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222547104) (lf 8486340039101441851438) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212121) (lf 12751495230) (lf 123710025212121) (lf 123710025212121)) (node (lf 9408965512754617893054) (lf 107763951239216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15369314469) (lf 136348368306260) (lf 15369314469) (lf 15369314469)) (node (lf 15638143177) (lf 1080966172667183162) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 999881590177972238) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 14765719640) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8855473085556978401338) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 103363622961166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 3539307) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 139650459451420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 1080981565829988436) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 7674674279463350894614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 95666571690028) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 963882476215304236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103972048137830297584074776) (lf 1144050660229972070) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 990888686051000356) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966841505) (lf 139650459451397) (lf 14966841505) (lf 14966841505)) (node (lf 112713432342723) (lf 139649654358062) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 6936642381429482881036) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 990896384243122236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3260753) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 139653412855910) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 1117004865827668044) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 6789077440436839301140) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466515) (lf 139651801792540) (lf 1466515) (lf 1466515)) (node (lf 48933972369477) (lf 139653412601940) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367650955440) (lf 14899396630) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410071) (lf 136347495268357) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1035945568885194796) (lf 16980091067) (lf 16980091067)) (node (lf 23220273178) (lf 10738229280) (lf 23220273178) (lf 23220273178)) (node (lf 136905641238713) (lf 7010609516003201613862) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 139651667558405) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 9150620984139798331438) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 90169349013516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 990906279982137406) (lf 3277083) (lf 3277083)))) (node (node (node (lf 139269) (lf 3359067) (lf 139269) (lf 139269)) (node (lf 90673421184014633310388236) (lf 139654889177095) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 9298276018015710412876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 91269397528596) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 136348368306183) (lf 3288473613) (lf 3288473613)) (node (lf 846777896962130068) (lf 1080987063388209180) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 122610110882003) (lf 1144040763551432790) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 103364428267546) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 14563942553) (lf 14563942553)) (node (lf 12819341489) (lf 139653412601900) (lf 12819341489) (lf 12819341489)) (node (lf 14967038159) (lf 15235219512) (lf 14967038159) (lf 14967038159)) (node (lf 208915598770236) (lf 14899527718) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 2617548835) (lf 117656670355540) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 9298077849736501100602) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 104463000387596) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 990910678565584966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646745) (lf 3457381) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 1026916379263352860) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 122060555845652) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 126450682527749) (lf 1204243) (lf 1204243)) (node (lf 11437512784544167936022) (lf 139654620708892) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 9076798002144061571222) (lf 1144046261780742240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 990893083829141536) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 102263641767994) (lf 33537051025421) (lf 33537051025421)) (node (lf 4765294659) (lf 1144016571610906670) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 120960238510160) (lf 123710025179297) (lf 123710025179297)) (node (lf 3416479) (lf 118759067680816) (lf 3416479) (lf 3416479))) (node (node (lf 3154436131) (lf 17046741076) (lf 3154436131) (lf 3154436131)) (node (lf 647243) (lf 8265105217603160948794) (lf 647243) (lf 647243)) (node (lf 128108608659657) (lf 7674566188674247294990) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 1818844) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1117018059967332359) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9150666026733141884986) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 8560172033800502018062) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 1026932871938015260) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 1035951066443415636) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992432) (lf 990895282181341206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980732527781374738436) (lf 112155286667269) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 113255335444524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 1144052859924349040) (lf 136903762043081) (lf 136903762043081)) (node (lf 1144050661371723990) (lf 103365099356196) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14966546575) (lf 927853682350473292) (lf 14966546575) (lf 14966546575)) (node (lf 8412634141899923931268) (lf 9150548926545760272430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 64328477483077) (lf 990874390789013516) (lf 64328477483077) (lf 64328477483077)) (node (lf 3195157) (lf 990900782289698876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1135039056419192944) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 8855401037858544992332) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958091) (lf 6936669407425293664276) (lf 1958091) (lf 1958091))) (node (node (lf 13892722831) (lf 3187075) (lf 13892722831) (lf 13892722831)) (node (lf 12416606373) (lf 131948912214044) (lf 12416606373) (lf 12416606373)) (node (lf 12544308436063486623764) (lf 1135043453861691476) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 990879889286758426) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 17046011909) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 139652338729004) (lf 4228341807) (lf 4228341807)) (node (lf 15034196172) (lf 15235055652) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521933496) (lf 7305766428382346068006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297089471455658008) (lf 963883579015348302) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 118760007204926) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187975) (lf 3490139) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 5637505052) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 1008919572671791182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 101165002326036) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 95666437472284) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675118133396) (lf 1035953265466703900) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 122610110881943) (lf 9298276023513268551766) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 118757591285786) (lf 2023603) (lf 2023603))) (node (node (lf 3959660571) (lf 1116988374025961518) (lf 3959660571) (lf 3959660571)) (node (lf 12819243169) (lf 139654620708908) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 1022431477239513148) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 999902483180912688) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476967587) (lf 125351037140997) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 8486430117691059191866) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 122060555780108) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 14899789894) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1135002771930857500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 8855473096552094679118) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 6936669408524805292054) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 136347495137285) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262794264) (lf 1008901980485435436) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1777753) (lf 9298194966416557129828) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 103364830920736) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 1026922976333217797) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 7896134300734210031662) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 15235481688) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 127555160834096) (lf 3383707) (lf 3383707))) (node (node (lf 783718705347707014) (lf 1026938369496236039) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 9298122885732774887482) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 7305658328797149446158) (lf 136904835915977) (lf 136904835915977)) (lf 3391803))))) (node (node (node (node (node (lf 548875) (lf 3309885) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1117010364392734806) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 990888684574605326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033385995) (lf 3178857) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 963872580610506780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 9298239990318203011150) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 90170020102166) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 138547525812252) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 963872580610506796) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 9298276031209849946212) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112091) (lf 1080966174210916410) (lf 12819112091) (lf 12819112091)) (node (lf 55531042021443) (lf 1144027566727348270) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976446263456) (lf 2056414) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 104465953177656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 139653278654564) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 1144052856300470330) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 999917874062229518) (lf 811083) (lf 811083))) (node (node (lf 112709673787531) (lf 3391859) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080961229026295952) (lf 113255335444508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839167571) (lf 1035953265466703956) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 999907978994302998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 125351036813317) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 139651801792556) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 15234875406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 999895885439959078) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966841487) (lf 1026932871938015237) (lf 14966841487) (lf 14966841487)) (node (lf 56630687948871) (lf 9150593962542034059310) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 84671790792716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 118759872987196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 139654083960944) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967751) (lf 8855446073854818779212) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 6936696429023057936404) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090981) (lf 1026938369496236060) (lf 12685090981) (lf 12685090981)) (node (lf 48934106587207) (lf 8855446079352376918102) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 990883187821690906) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 837765197262700590) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 1135030259721961516) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162959) (lf 124809335144496) (lf 123710025162959) (lf 123710025162959)) (node (lf 2072827) (lf 7969885243834116915238) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 1117005966212005966) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 7600977394952135344186) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 101164465455116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178789) (lf 999913479639531588) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3440993) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 17046011932) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 139651801841742) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177933) (lf 990896381558767636) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 113258757996572) (lf 10805715085) (lf 10805715085)) (node (lf 4228325415) (lf 1117019159478976540) (lf 4228325415) (lf 4228325415)) (node (lf 118211661586583) (lf 9298185957018279116896) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 6789149504627947126816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 139649654759470) (lf 12550627467) (lf 12550627467)) (node (lf 855787295642878112) (lf 7896044228741662457902) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 193520556703776) (lf 16845865020) (lf 193520556703776) (lf 193520556703776)) (node (lf 1148555360443678910) (lf 7969876242132420296752) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773096719422698307588) (lf 131948912214021) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012101) (lf 1008908577555513402) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 14765654096) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1117015860944044039) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 9150611983537613340730) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579048063176) (lf 7674674275065304383502) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 1080966172666970140) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 1144052857642647630) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040714415) (lf 91269531746326) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 17046757404) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1116994970222805036) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 9298240003512342544486) (lf 66526963769369) (lf 66526963769369)) (node (lf 974935) (lf 14899478560) (lf 974935) (lf 974935))) (node (node (lf 14966595735) (lf 1135009369000722437) (lf 14966595735) (lf 14966595735)) (node (lf 97926090784102505085681668) (lf 1080959575597416494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 78074720927756) (lf 811075) (lf 811075)) (node (lf 3244301) (lf 14765457464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1135033558861054054) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1144027568740614220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 14899331086) (lf 1958125) (lf 1958125))) (node (node (lf 112159850864772) (lf 3252619) (lf 112159850864772) (lf 112159850864772)) (node (lf 417811) (lf 1080977167783411740) (lf 417811) (lf 417811)) (node (lf 14430134467) (lf 139653278367828) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 990910675344359446) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 126452897726508) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570745373) (lf 17046339628) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117015867454455960) (lf 16845553686) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 7674674288259443916838) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581619568782) (lf 1117004865827602437) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 118210990497987) (lf 9298185929530488422446) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074085041039229124) (lf 999887087601975308) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 127555966140476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3211609) (lf 204807) (lf 204807)) (node (lf 33538393350157) (lf 139654620831864) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439695047) (lf 1144040762880344140) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 87970862596116) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 16443187365) (lf 1135024762163740700) (lf 16443187365) (lf 16443187365)) (node (lf 12618104419557713788950) (lf 1144039664039788630) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056437) (lf 101165404979226) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 95666437783598) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 1117018059967332396) (lf 17114325179) (lf 17114325179)) (node (lf 15101321423) (lf 16845766704) (lf 15101321423) (lf 15101321423)) (node (lf 208915598835820) (lf 118758396592166) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15100813465) (lf 139651801792517) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 8486421110491804434490) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 8560136003903971360780) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 999913479773749318) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3375461) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 95663149137948) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 1144031966921408590) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 999907978860085268) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 117656804573212) (lf 14027071633) (lf 14027071633)) (node (lf 4228276247) (lf 1135039055815114780) (lf 4228276247) (lf 4228276247)) (node (lf 135804116066455) (lf 9298194964217533874272) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 990888685782564896) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477275) (lf 927843786745823290) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954111648) (lf 8855274920576303972398) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212113) (lf 15235268670) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162371) (lf 108863462883376) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 136347495596039) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 82472901722126) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 14899937368) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1080989262411497477) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 9150620990736868098106) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579047833768) (lf 990896381156114446) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 927853678659469340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 1117010363385823316) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722499121) (lf 990893083158052886) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190509587) (lf 102258474057733) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584825526706189451290) (lf 1026932871938015276) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509769) (lf 1144052859253260390) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 96768029491236) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819062935) (lf 139650460065850) (lf 12819062935) (lf 12819062935)) (node (lf 125907840311491) (lf 8265105211006091182126) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 990873291277369356) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 104466221613116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3342673) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 139653412601863) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1135019264605585484) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 990874391325884436) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 117653516222492) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1117024657037197396) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 127553416003606) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893719) (lf 136348368306220) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1080981565829988396) (lf 16980091067) (lf 16980091067)) (node (lf 190221015138330) (lf 15235022880) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905641107641) (lf 990895283255083046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 53328528777233) (lf 139651668025420) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023044291) (lf 9298194936729743179822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 114361960628286) (lf 3375389) (lf 3375389)))) (node (node (node (lf 204817) (lf 3391835) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 139654889267324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 1144050658485141580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 8560081965106489327636) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 17046757381) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675520901284) (lf 1117015860944044060) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 119311441748119) (lf 9150666042126304673878) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 990896381961420826) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1035923580733145134) (lf 14564139161) (lf 14564139161)) (node (lf 12819341473) (lf 1117024657037197356) (lf 12819341473) (lf 12819341473)) (node (lf 17114587351) (lf 1022421581634715708) (lf 17114587351) (lf 17114587351)) (node (lf 1711436585663037500) (lf 127554489745446) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2885984291) (lf 117653516222471) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 1144026468021010490) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 8560172032700990390284) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 999917877820325958) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646761) (lf 3506533) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 1035923578652311580) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 1144037464479629390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 14765162516) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 126452897726492) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 139654889177116) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 9298276029010826690656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582645) (lf 101165807632416) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 963872583764852794) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570601027) (lf 7896125293534955274286) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 15235416144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3482023) (lf 1044956071641022512) (lf 3482023) (lf 3482023))) (node (node (lf 6912598055) (lf 17046339591) (lf 6912598055) (lf 6912598055)) (node (lf 13893214411) (lf 8486466146488078221370) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 990879888481452046) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 15571058792) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 9298239979323086733370) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 107761669537806) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 1080976068271767580) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 1080987063388209236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111225344864161882050265136) (lf 103364159832086) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10182981044251920580612) (lf 112159112134700) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 1008919572671741996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 1144052860461219960) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 104464611000356) (lf 2039929) (lf 2039929))) (node (node (lf 14966841499) (lf 927853682484691020) (lf 14966841499) (lf 14966841499)) (node (lf 1026930679425286276) (lf 9298122879135705120814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 82472767504396) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 108864268189756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1135039056553410672) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 9150548943038434689100) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 7674539170375017906196) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416606357) (lf 136347495596060) (lf 12416606357) (lf 12416606357)) (node (lf 102762974708232082422267924) (lf 139654620708948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 87971265249306) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 17046741036) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 1026943867054456876) (lf 12819325103) (lf 12819325103)) (node (lf 16913268957) (lf 1022420480646676518) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521802424) (lf 7674701309857208188966) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455658000) (lf 1035941173053407310) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8486466154191170060422) (lf 1144046258425298990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 999895883695128588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 14765506622) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253511) (lf 3539291) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 117653515894812) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 1026933971449708622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 990895282047123476) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 95666571690012) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675520786580) (lf 1080989262411497500) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 119311441649815) (lf 1144050659156230230) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 122060555894810) (lf 2056403) (lf 2056403))) (node (node (lf 3959644179) (lf 1135002771930857477) (lf 3959644179) (lf 3959644179)) (node (lf 12685090993) (lf 139654889177132) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 1022435875286089788) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054572732) (lf 8560136023695180660784) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013838499) (lf 125353251864660) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 8855364999165921312826) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 14765096972) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 127556637229126) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 139649654046748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 9150621001731984375886) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114734831) (lf 990876590483390486) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 136348368306204) (lf 1812127763) (lf 1812127763)) (node (lf 1515689) (lf 1026916379263352876) (lf 1515689) (lf 1515689)) (node (lf 53332287348821) (lf 1144040764490956900) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072821) (lf 999903581618815008) (lf 2072821) (lf 2072821))) (node (node (lf 10478020867438799962124) (lf 1026922978548154426) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 8486430111093989425198) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 16846094424) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 7010609525898806263864) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 1035945571099918422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1144031965579231290) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 990883187016384526) (lf 136904835915945) (lf 136904835915945)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p32327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc37d830305aa0b6c193833305521c340fb893b132216f4119833d228545162de9143a22e0c428a0c63f0d6544fe3f08800a27b1a0424386aca27719fc3b351358df644d289cc67d0b9944de2ab90c2a26b361c52987110cfe1cf435783590ecd215642a88cf10c61582899c7150a321cea898c683053e1aba897c593225d21fe43f88b7105944be37c86010b5d44b618182da90eb228443a512b855640d2894c54f0b0d1e0e457878300b111ee23d883390660162893c751224b21cc45b88c6a233052403c484d909a1e9645e87a4a223148c03c4d7fa1d2216a6b9c1532221229e46288a70d9535160dd8d2fa2321ea24a8cd7f1a9e1b7c36b86470c7601140218047009234bc6948d45050235cc27b826109962542427c84f0f3b22fc3ce51238f82070a833c0f702511e36833878ca243125c03c511f984e0cf45e247ef916e1fba454c8b711521b2a428c8af10a144763de8791917a1e4288dc1bb10a2446645787c0a22f43a440048498e16133442485baa22b22fc3c6511382aa44460768078a21f0c0c39e4d878d9e1b5c181873d0c161cfc8878d870a3244326c3c5271b0a15b46c3510f8d9e1b5c181873f0a46443629f8d84a21720e425e47eda01e1fb2419c783115e20ca884c35f0d5d441e5118a2700f144160728078a207055c03c5101853e0dba87fc2a5054601e287ec23506560c5287dc683050543e67ff86f321ef18743a750f585720adc84950a18e921a348504805900a202c42f50f38e921c5c3428766a1e3159c24fc49f10a9431e11a823903cd22368638766908f22dc42347e38c5a1a6c3f1888c906321b441850ef82ae08ac876c0f100f140f60ae903ca1d7202c40250e991422202801c5512005439e4328564a1cb40a446050e3918a2192414c8c1119e20a2841c58d210543861d385baa1bf175c34e475d8cca1d7286ec09d071a103a86dc48108b143661f38078a1af11842ea86aca1ab0fd4869c4ab0a611ec645e87b0a1a31f0c3c2c78500b1433e3e087f5915e1fd23fcc8610ff1433625584cea1971d2c1a6876aa193199c35650c78dba0c72862c6830d652246448862ca18719fc3b250c1813a378285fc7190ec942f61d38fdc8eeb1dd4461507da0fa42ee30e8754a1730fcc7ff50b7847e192a85ac74b047e0d34346876d0dba0c92859c0c508b542c64678854a15f21942b3486b8cfe1daa3bcc77910d541b602c906d05f942b635d874ea1573d541758eb4a15315047fa452985ee0a241b345258a4a01d429450a78e960d3c3b644f98e961c641a1876889e713e436d84f2a14b0ffc1fe80288b7f16342df50a38b2a1a1c1dc871b0ba51d663798758a1430d343b3509f844608742d85095a12a18b23bec77d111a18b284ec54b0b0d426e3ab90998c5a2304467888ca12f0a7c1b65095912614c442ec77910b9215e4628856a1270fec1fc8028a123165c2cc8028904b2284412508f8caa11941f8809d0819423637887509e031a743fec8c3118a226a3edc655210a1a743ed87e3919e22623eec6f10e9d1dde7808e6b02ee375221cc58d0ffa20043ba87770fba21f4448826d0b7e10e4316477b8ef61f8a845c7df211322dc43f5087846e09a2842c233051a09a2803d0070c59420e1d385be909322044508848a10314d483fc62d10b62284448507d8a621aec3a9507b85560c4212ec61f0c561a8412e843ca0f308dc1558318a0ef129c26650758a62103442a88cf104141ce42a88cf11811f8645087e0a0e307f43448200a0df011c0fe8689209541b63fb8785912e1e1216fc37907790b5616a86d505bd09ce023821f04e607f2835c13901f2046c0de90698f3a419e45f87bea0cb034c0dc41078212041c373506385620c72830c6dd0dca13c226ac4d509b61b9a82fc035029e01e2828c5c507c2414282ec1db03de1c0416c505b83b607ba82cc04906fe0fdc1dd50578cd6199c309444f889e0dfc1dd4ffb889e3fea82ac15707da0012829c68707ee192a828c04720a10016023822100f1000610880050002092c0f387e78fce0a52828c201004e0efa271c4e909c61b9a827c3dd088a1282826c04907c201e2788cf110d323c1a054c0330151223e1ad83651ec91b0e36386c30c5a16f444788c510f91f9e3f387c9917e1f22824c0472091412e10e804703b60802824c201002201e2823c047043e080a40cc8bd103141163a48711207d410e3be88c10ead41063fd88030efa1de4460885d0a6614d435d861d0ead40fe34683470ecd40f618b86c90a6d40ee3a386690dfa1d7281cc305060e01e281bc3eb00f140d681a875711821df43fd88a5062218a436550358c36187c3658311115222dc3ff5033a01a40c6315840ea05f01b4293502d904e18b43bc8892a0571a3c22f5029919e1fea24fc8cf10c5126624c8071093d4036330900ca04f1d2c19a83410eba18dc18e50258cda14f2811c2b105b9408642a84a9071a1df441c84b8a03f13fc2b0501d8b2616ba80dc7a9115e1e5280cc28904ad405e19482350629405618182d8a0270f9439d475f8e8e1d7a808c3970051403e46287fca01b027412c500b8e8e1d72804c2ab062515a60da8568a00f231444750058dd619743a850038e920d243b5500185560c5a7ffc4a90a613ff61bc83db0df20e7a7fdc37f078518461f883a70875183e30780770c21) (ReplayFast.packedGroup 6 0x1a3485f51b1868e46be346876aa35b16848d5c4b92353210443b51a78a7a1d6a8d2c65d0e9d468e38c903ea34341cc3a9461188c618428cdc2372335467e32e918b233b41cc3a7519b865a1d448ccd0e5062944de1fa91371ffd465e417885aa32b19b480551938d1642fa8c8c5051fdd463e2848560a31b1364296518b895646261f98530a30f0e8c2dd51858d1615343b2513790b620bc21e509b846e0cb484d50e1836a0dba863c6f70e7942561168612a10b0fd42985079897241ae41e8858a0cf1bbc2848726a0bb0e342d0503d8a0a1c9a6d1c7111ae71a2c3b2482d905a211c2664a158466224222bc63d08ad24b67c887251fdd233e1bc83be918b0fcc84a48bf87e6224245ec5010e4d22de50a892c887319ec21c425d8cf609723a2c05f0e8921262c68848916b0fcc81e47db851a1f6a457c16b20d522b601b905c8b5f164c2d748ab8e164382446c7491119184633b86108883104c22048a582f2368a450c03d20cd227e3a49136912f08ac6b94895805e431a444c675210921ee19e90788b43162c2d0411b805a046a2ddc58d0b7507a601781e883cf00bc0f3439180620e421c7c031071d0e4e0188392814700ac051409f8056027a050c02b0141029601580a4825300f4094411f805a047a059c03b016502d601d80b4817300ec05c40b7807602da0fcc03f03f104860168120823b00b408e43ab80820eaa1d6c04107590ea602083a88b7b16342de483b918a20ea438c8c510e11e26467878890db233c43d4843919e210a005c8970015204e44b88128fd3225c3f44797912e1e5a41ac8971069207644b881c903722bc4444811915e20423e6c8af0f991ea645787a88f3f22bc3cf480b915e206a3f9c80b0fe51f6640587d8909721b4425484190da2102413c86d104d1eee43687ba91232284448488b9142227a439c8b7116920f645b883c902f22dc43948099012205a41bc809106d207e404881e90c32184445480790c2201a3f5c8610fd51f3e43087ce8f9721843e54771917e1dc2407c8bf101d1ece45f87b28edf22f43b746cb915a1b2a449c8ab0d951e2645286ca8c5b22543164787912618b202cc78900b11e063c380588eff1e0402c47738efe0162005c77300151dc63b8800a8b47162c2d145a58b1616922d3c58b0b4d0dfe024837ea2db165c8b6515b8e92456a89dc749227544b637d912ca273165489c51458902451289ac6672269456633391589b0f1d1c6c3486b8e9221aa3aec7470eb9430e3a490c2a1971a3486550bf8e9242fa837c21d20dd41c60239070a30703a4054509f8b26427a16fc04905bd418e3a590629ff701247fd444f8092113a82dc21d20b541461119050a303022c054503f8e9240fa0fec04703f907fe02381fe8403011c1004205808e08121dfc049077d0f0e02483c2877b01241de43bb80920eea1e0c04907811da63a487688ecf1d243b3476b8e921daa3b2c7490ec91db63a4876c8407011c10141ef806e07ba192c74b064902b601980ac8707165c1c14123806a048a063c043018d174e2ca85d2825f011409740ab806602aa057c033015d16c62c985b08b67164c2d945d18b2a17422e7c5950b9d17362ca85cc8b9716542e5439d80720e721cdc03907350e7e01c839e874300e41d0431d8e960c7218fc74b063d0c863a5832086471d2c19145b58b2616d23b0c7470ec11d6e3a3875aa25f198c8974ffd80723ff28bfc24f049636d23b7c76f0015025604a864aa2fb016408d879d0f01230e39388b3118a230c3a7517b9eae1a647a551798c86091412186e7096312bc258802888873bf47d1855f1f4d1106221856f09350dfe220837f077945de37c86010e7545d602484f2a2e738641308f428b5f1be480985aea2e33b2c0b68dc2a2df39740b58ece8e8b04ac28f871509e613d41ee838107791d0e3a186cd0e8945b61ef83e5070544462909110a2d705ac0bb8da4a2d3052c0a4873ea2c3148c2c351458d020fdc22d4e718a3e13ca737ce7502ee37726f2ce711bca10dc73751358d02120435947fb806e00d43fd8881864e0c0c16a47fb910244c42fb9045226a00e489786fb225a0aa449f8a230cbe41143789145046a242c3abc7571182233c3fd815d062d4516035806900ca019c8a29045132d451614f8683047e0cfc824827e910344d401c912f006a016c008803700d2361c8b086fb060644b416a82a90dba07f4193873d1d861754440833b22b628548a2833d12cd2856489833d12312206496865f228a08d418887fb1002233c45088c1110228548468954942b423450a91638b1a19e43869162a28b197c4bf89451306162c37881f70cf21c342de9043a08621ea496c92d122624642c686790e1a07dc11b9144a1c7438c4615167839a0dba8b2c2352295458e0fb85bca2c31bec158912ca2bf422c134515d8de2195c3a84ec38b2a3b0a8adc71122751f5645087d4a2b300cc01c848f0865455e1fa8ffea2ab1a04243845c9dcf1ec40b14ec38bee1c4c89c4e519d8639440b58ee6a2a7393c6d981711d7d454634084870d65453e2fb914d8cfa1aba75cc4ab0a6520be450882e9b57368c6d581711d71368e0b581771b45452e1889149a0861fea896c035006e44b289ad135208a294a8a3c237067a0c428a1c34506dd44d689a85f7145e258433c85d5007244bc50f858b006a)) (q (ReplayFast.packedGroup 6 0x40ec53a85df14de0e3425483f324514dbe2a4922ca6db15349165079a0f24a528f1c1cb23c541e68dd8a6b07e629bc254935b0c9a19a43328a7514f20e3483c871314ee175c914d2290a614dae43a885aa0f329bc8dd907914d54da64138876a0f319a453a838d09524d6c93484fd20f1404e1d083e720254d9e1f383a0a6b74d6c53a86f514dd4d96417843aa6c7421442e88cb0ea94d8619c875ea6bb0fcc204535ba6b629f4334935ca6bf11bc34d535da6b64a5c53e535b8de629ba9acc66d252d4d5e2a78584a6ab1b7416b53538ca21d529a8c3270ea94d3e158902305ae053c091534d8bbe1682438c87111654d2e1968754a69319443a753478b723fda9a2c46f0ac115a62308568a2f31d2c8bc53438de61d3a9a0d16303ee22143f982f4a67f18343fd8078a67b126425180e508bd4cee25085f707814ce6399872f0dcd4cde06681b8a66b04bc087c10f021a1b9a999c08901be02a23ccc81f0f314cc625b843381ee047a215c62f0c7a10b2213c4330c6a10aa20bc427082e192a997c3c706ea0474987838ea65b0534091532b8b7207e22d4c02b01ae1dca20dc5a908360e72994c6370c9210ba993c023003e05a2992c0f902d60472983c739260e198c30a53238af21aca990c7010b691ebe40f87ae88bb12dc1ba838e88af115c22e531f8d0a1db298ec55f1fdd4c6e07884a2a63301b429653178842128a98ac0eb09414c4e1f083c0a62318bc31e842ea61f20243d1530d82aa14b2985c6991ff14c2603b806f09414c1e39c8616a60b048c29793038df6041a780c6511e014c061e68782a5ff0bfc1b352fd882a108c32552fb842600bc01e81350f094be611783ed0e72186297bc287054d4bd601080aaa5e743a444952f182221b9a977c0f702394bb62bc8526a5d708740fe52e989be04ba973c4c50a4d4b960828122a5c7111427583baa5c3022c05552df80fa02d405091150f254b7608d92c102513c06780874ea5b7089c0f752d982664b4c07f87950f5204a286cc03921b14b5e383850509994b563c488b09ddb033c0668eeca5a7020c05a52d181b603446f94f6787aa0f3c7b352cf8f0221842f752cd8dba1b9427a426b846e09aa467c3db119d4b2e80e8399119d4b2632b865f16654b1e32f8754a58b129c25e52c381ce02ba960c79d0f4d4afe06f80aea57b1bfc19b82b1201618dc19152bb842a1e1295cc34d047e428436e8324a56f1bac3a952b5865e4ace37991c4a5630c7c19086dd255f18fc3b3528d8cb24a32956c3f3081d4aae3c288530a2532569548c950a12335a954c50509fe32da953c6f70e754a9632e8754a5472f7c2318bd0a44b13f491252a180da048a94fc6870e360ee42e5529d8de61d4a94dc6ff2015491e1a18335248a491c80552998e0a22a294bc6ff252b0ce48055293872e10b2948c6570cbe2d32947c4a90a654a361c685a6a2f30ac48bc9062a49b0cb40ae924ca15742ac7c8528b8a3249d2944c47f250f0fdc918c68724614a1633592838e024072910c6f924414a063138530a4ff1c443b4523d8d1a48f293ec65f0e9d49ee1a1833324f31dac31f9062a4ef1c4c934525b867e496a93ac71524d149ce3889268a4e31404267526f8a0212e2936c501219949ae32f832f04a549a637d83030e7d499e31f922ea4cb1c6c2e652638b1a1c34454526185620c7a50ac67b1429497e1228320a4bb17542e6525b847e48ba92cc6eb0de632da92bc789118149568588534a4a7036c868d0d1037149462c6870d23d9405637d9014a49f12ac2548c94a49b4104189524ba08221ea924c2210405491e31786371119491636686d50ece18fc18e5243a0e614d2920c06d094548fe15882d8a47b0d1c3b651fd894e47f291dc6f3234a41cc85c523985621b9a91bc235062d20ce41984788fbb195c3ee5235811a02a2919c5391fe948863899220a4630ee422a522f8666418a916c7170d0a1d92915c33f239d48a642d88750b41489e1d184cca44b175439d52238baa0e8c2e552218be6486290fc85d0a6548662e585d10c5e1a2484f921903f948762ea84fd0e4d486e34485caa433076c2d8521786f20eea90ac825107d484e378865710b6217443a88cb0b461d440f2832705a947d63a788c1216214c28e9c6eb0e0e474c2808fff074621648fa85caa4231bb4255850123d546ee29c91baa41f0f7c1f685caa40b1bc4902520da33a3ffa905c5210bfa1cea904c34721e5481e11181fca40b195c8ce52038de64692900d07f231547fe1c7880900b147f628084cca3f719a437e875aa3f322ac39391f790da22c28fac8730baa1c9a8f9c3030e8516be30385ae873319ac1cc901ca3e3215c8c551ef847e0a1a8f6c85d0d9546f633491bca3d70e3483c51e98dee431c1f6873ea3cf1dd445951e587e2426a8f1c4890b0d478637685d90e51477e1178616a3bb13fc873d1c321cd476e3758509238622cc39551d990ae455a8ebc8cb0ea147561418285047a08028e9c4ab0a023ffc8e8c4cd108e21628e7c23f06391fae3c087eb052d47362ec905d8cb2417283cd0792171472e23f85390b09472642b90b8925b24b47fc4fbd9d46132c7de51c7a0e61d428e2c65f0ea1470e42b877521f14706334901ca37f1dc43c951bd8dfa40728ddc66d0eb546e623f83f708a946de14e829900f146d627e8742a367) (ReplayFast.packedGroup 6 0x4c0e9818122859f041c09142bd859e0af437353fb80da01c429753f9807a43422dfc8a710fa16fa9fbc425073547fe020837523fd4fd615f82d10dcd4fce2449110a64b04e499253f1811a023c32553ef87d2052c26e8526a7db099c05953eb886e02d29f4c26101654f3601693cca7cf0dd42dc83aa814701f420380a2a7cb00cc0738078a7c71a2c3b651938aa6464a13bc663227909c613882770c954f862658128a7bf01cc03a85c50c2d4aee0178137007a0f6495d53dd87820f0c0388021018d4f6e0a88122a05f01c481753d9841207540f445eb81b217aa9ebc6670861024e0498271018d4f561ed8453242d40de0789036a7a700c41e887849b23020c05948a5914a36440b78d94a5b3033496c537d89524df29e8c5db194d4f3e09d811aa79b1e143d0811ca7971e1439287f705f9027e069807f013d4c5e0a8852ea5d305140818122a35b03940448e31884202aa69dc031005e34ea714c089018d27861ef89e0996332ac2eb8cb09c4704a442685109c3f032c3c24d7d8f2202ca6bbc78d037534de2ec85db19c934a600e80aa9a4f04cc0944a1d817a116a507c317140b18ac29b49fb8cb20e348d649ef8b26165c1cf49e18b2a165c26c83be93b7445404f48dd91ba237c03c49d79afa35dc2af8d3691ab0f8c1ce48d187c603ac20e84a2915f03ac98b45eb8f06013a2e4c0eb093513be42f90eb0625139e1f586ab089f03c4250404b807a012c6f7410f8c5e18dc141405382964ba2026c379073d012e0208e2300a601340208e230096043c714844f00ea0f6c0978e1f0216040c6f88de70df612dc4f789d70a0a276c0e688af1bf1113e0878e290082388c01f8e0320a238c4227812f028e05140a48de71c221d0c39289ef140a12dc27f8e1f1c5a283c1bc92170736153c20c8586889f013401281031bce1bec380839f1c3e12dc4f789e10e4a167c70882cf1bf5043e0208e23009a052c1ef86fb0a55013601f8e030082388c6948d27009a052c26f83df025e009408785c9077d01360208e2300a600fc701844f0442088c3a18e111c5238c439289ef009a37e450281cd09fe27ea227cd271a520104711803f1c0601346fc814709ce3844227812f0046043c2e48200889f00fc70181470082388c6948d27089e078c1008183076237c40e48361057e001470a8de702e62342273c04d1bf207240268df9028e00fc70180411c4634a469384e70402008c0f1844f025d139e714803f1c06010471180451a52349c2e285c90b8e38c40878725025e23541d88078889f139c27786e6809b01340208e2300a713ac71740518f7e1e7408d404d9c5200fc70180411c4628742db85c50b92171c0268e30809f1f040e0404d9a4e34a4087844f0082388c026804f00a601449e48e110e4a27bc0978075028a379c0e084b70f82387c40d83790bd6166c1cf53c982924cd250ece29007e380c0208e23119e387c9e4904b20a237ec2d98e310b3e27844fe850114394f2682893c902921d0a9e4c12f20a2008c3a192e3844208024fdce29007e380c0208e2313f6276c2808a0f0b8e233c70f84b71bce38960818145025d171e2e285c90e75113e01f8e030082388c6948d270aba157c7128e2f07ba111497184eb089e0f0401280270b8a171c097807300da07f4827849b0cce1abc13793bca5af12ac96b53c7856e090c18e53c58ba6481c2e553c38b6a08a480e534d8dda4d329e0c71126f13d7607780f106d93c6e6e68f1b049a3d729dfc667091a0e5421653bd8d521a943255393808a010c0d951f5a3ea29e49c993b914fd4eee2558536a7730d0c43553b78d6a0d943a153b5a07201e43068742a767150c2c253b187ee120491853af89f6052c29753ad8e3645e29c9d39314fd4e9e33e85f70d59439e28490e6a7274e9c9c98a70a75719fc9bc53a98cca4a6e19b929aa74f47d453c8a7f0aa20d3c2ac8a7314da12ac8428859108e12ac8ad90f314f629dc1d392d6a74b0d0493053a389564e5a9d0c665252d4e7e9cf87430a42148c35bd0ff0d6b1adc31786b4a73f125c2b9849520721d0a9cac667091e1ab2455c58d11554e3e37b875ca3eb47d42528a7f26b64e54536938f273719449cbc74f20e642129cad1f50db64dec53f537d90aa421224fc49f231d47d69ad939514e212ac9be8a7d0ca247d49be8a7d272e29ec328939514e229fc9ad83f514da1a2c9cd871714ee176c1a1939d14e615343b5539d8e0e1414461539b94fe0fd4536868b26fa29f49cb8a7b272a29c4383865109564d6c9cd8a730a0a1d3c463884710e64b5c39383a30baa176c2e58a76a7370fd4536868b0a9a429a9cbca7f0e224de49ca8a71095629fc9ad86390d161a145368a770b1a1c2c9cb82a911524e6642c9084a72f1c443a586fb0dcd4e5653f93938aae29fc38c8769068629fa9c8d3730d354e3e9238a7ca71b0e8c2308454a3f319cc2c685db23f14e2e43688c0a7132324445869aa70f0ee438d84f0a2471e0c891538585120dc29c1c5d50d354e062ef8726a6ff022c190537da48e29fa829c59520a54dee345937986861d9a9bbc3850b4121c643885a2a6eb21c43934a6b8dfe29aa9b9c87311394dc638d85caa52b102423086aca45317c433e86ac94d729ac53c8665252942fe0e390798a36161a53ac67f217d29ae83c8a7b237629ac9ad86530672))) (q (q (ReplayFast.packedGroup 6 0xe349a65533811605a2a98c39f084d54be0ae94f6941f42c48148a0e917b1c1c45e552d822605a2a95c0752a5301cc30c55278c9e177c34d552588ca1a6aa91d48d29ed1eee3dd87d6aa431ffca8fc5370c4e22a2a8ec1710981546e38588a8a30f43a48c3525d8fc2222c134869d03e24972a8cc58d0e0a532aa8bc6850e2e1732a8ac5010979544e42c885f115243ac3148318aa130fcca84439ba6420e6c2d852718e0e49c21cdc3e7073554461fb842eaa1f1b1c448550da66606baa85c09d0cc2095aa84d07f29ed541e72f8dcb02ee3be2a82c6611121540e0be8ef8aa03053c97254ff895253f61fa8536a99f07dca6754fb847e0c82808c701202153e668185d91a1d53de25494f49b3305e40bd8d98a9eb0fcc29b54f3a7e202aaa78c78910dd53be1fb90b2a9db03a405754eb8c5e18f4214536b8dea193c2ef84a9071a0fcc2d0936b0a6d53a633a869ca02319ac80e90110b6107ae0f58028a9cf0dec1cd54e5869652f2a71d3f1230511de02c883708ed538638385010e550ede02483b70051537e11081fea9bb03ac8c054db8bae345a436c86d113153662ed8cfea9af0264045842ea9ab12a429b54d3808a010c0d854d1a83a40741f093c3a786185c80e54cf8e0a19c42ed85bd23ee1ca2a66c8b3299712a44534fd78dde3f5a2dfc70f0b1a0e9c2df86cb05e2212c26954c98a9e03140d7501183d64042a63c6670d020fdc8a284552666013421650b38d1e42caa62c23f06960c92a61c3f70cce4514999842ea9830fcc316889121d6216c45a50278dfe0ac481354bf811602b296dc2b1297e041481192db05b152fe158934f03de01cc113812305b11fc617982690fc21fc29aac6cd26a952f611f9062a97702f422b51b38a9246caa5cc2890d6952de32b86f10b4552d609281aaa9670fcc92187dca92f009c1c09496a9630cb41958a5ca2bf07dc8af94a4a95f199489d86cd201552b63888766a95717648b154a98cea32eaa53c3f329214dfe056808d26fd448624a9120a94b175c8b154a3839a0d141b654a185ee0da29e8c5df27a116fe2c685bea67f182c99f533b8ae64cea289c13d0a2547fe1e391fea0eb0fcc83a547187b251c26a2c0ff1a894fa604193e8a93f04fc99b53418e1a4d02965c66b259547ae37a91ea8fb719d43ed48ad843a22b2a4bc685292d51b601b946c824304ec090545f87c6517a9f5c0d127d54f9e1e993e6a7c304dc9f040a381a2028a96fc0cb25bd11761e5845ca66304dc998532b841e4caa983c3ed260d42fe2a590bea3c7153c8f1520b8e26482a8f0c70523c1522e38b948aa907052ca41441b87d6106a223c3e1088d500e0aa9402a7df15cc9f754278446509a9fbc3e527ed4efe1fc93bea69b193c9a6409f82da027a455c677115548a63319228a93b08940f74eed81a23bb2968c0dd25a14a463289290914304c4450489f8e32227a6bec0cf052e1f966be87e494d347d4534549b829a4b92025c03b009501361ed804c9c53037c714549987ca27ba98fc717263d485e1ed921686ff0f741bf506f83b641ba16fc3db05bd416e01b905aa92f1c5c9e25455856a5152a4ac7112185524e3018398a923057429a548f8c9a2cac32f9297194522361a1888ca91b201418b548b8aae4c7aa44c3ed0a5d4bd660f833d1779440e1159102873b4bd41ce548787d61aaca42c22d0c31520e270812e85a3053c168543b873650ec1cf548187aa03743b9547f81d602baa3ec3dd088a0f02168c2d1059d51ee03b807503fa008c0975479807a04dc3c15477a50607baa3ac6f90b61024e07180c70126025213dc24104f60252a39c68f08b151c610d946f82861e0aa36d05b0e020e62a14d429024551ae0749180a8d318fc324845ea8cf1e34832546581d610849705463868a09f299dc44509b24cec29654618f7e06e2a2fc03901d6107403c801b0739517607280c6a06f08b481b545b8132025c325545981e208b435582a6a8af03bc25144478b82111c1de5455856600a2975c1db25d5514e226945181ca126a9aec68107ee199c32547ed8cba4d7217ac2ab05ea1fb4188544f8e3244ea91cc74b247151361f88408a8971bdc8dd531987ba0ef2142c071263109f6142863f04f95126345868d0d0a2dfaa23c58d0ce21df2634c5510aae31a2a22c55917b5510e1588333202951061958a88a3f3232443a85a6a1f70a7c87d4fe181ce46027ebc70b0a0247e2713ce271fc210dc7eb543f8152109aa1ec3a70bae2122977c13125dd4bc633185b08227044c978543b8cd616c2a1cc375282150de01883cf0f0935de6bb80a0a86b157c0e0543387be01e29f5c08327d550c60b6802b01b64fe609993f8820f1cc439b8106909f0f7422483ba8a27047442785129c6303ac7185301a6021e54969542fa3ce1cb2a16c1550a5d50ae2db8200a853007405454278b8a0802028c051037550960b89414a8470f9c1cf542182ae1ce41f6852aa0d3046c83481b8a83f039c054541d86f20f6c1cd541b883a126aa0cc3e50a4d505e06b84070141505603f80a0a8271c642a993e2a8230f241d44d458266351409447f9845e01e23d6c7f90f59503e03e80cb01695036300940b8cc61abaa04c10b025d501e0818052a80b1a2c3b5540387d215fc2965401820a4f6a980c04126014ffe007801700f14ff6006801500f1) (ReplayFast.packedGroup 6 0x1daaa22c501094e19c42ed8849074e5112ad2c7190ece56663179296a733176c384908910e6554c1738728a4db1554062960aa4470fc434d9223087549469d081be974701bc05d91d4837f569493681bf05560cf49288ba3175233cc8d18ccb2c1e06fc8d18ccb0d1a12a498f87170ab257049cc8c74837b002c0de4ba3ab4a49b492881bf2b322e8c8d1871f0a4a0aac38486ef2c0a231cb0684a70a0222a429f8d7897471bbc5d155998dde522c98f86850e2e1564adc86510e9e231c46095c12b3149461558709037e1bbc38f886b21e6513c254852524a214042ac84a90a7e35e4454885922ae14cc0ae8aaaab2b12a48e1884511665722928ccc524a25652ae4c7090a02538417484ce837f1bbc38495c919f506f63e18057837a015c0df55c9abea12a415588c7118222a485886272b925352b07ccef2c071634b01560d918e21cc46490e9198a331caa982e72af5581637795c32c0a163456945bf8cee16fab04c6630be244c2afad5c315b52e960f2825897470cf45d28ba30ca21d3c938c8c9118e43a44399608a4db56943778709181212a4936867f2bea513c17782e117ea49c428088451086215c458915721721cb45ed8bcb0baa56fe24090c8a4db3024384926d2b7d582e347929f077240aca34845707ee0a0c1f5829f26355826aa482e72aa5581e0959488ac0b2b1456a8ad32c07176cac356018bb657fe43d95fda22e458aafdd13104fa088c8ea55f9829204baaeec6632bb957de1f5849aabeb12a438486ef21e6300494c88592b7e21ac8ab9444940b05745028318ab7f12a43778c0718061944acbc74f2503231c46088a921624a02aafc6ef0bbe557aac9c235065656fc8728310a6eb177c9ba934ca4db1bbc1558c07180619443a788c7118221cc858926d29c22fd4a099596a4db1bbc1558c030ca21d3c46090b1119243a436482e305ca554c600871724da4214ac955f3866e418c31b929aaa0b08d41f89504a39b1bbc8e655f18446080aaf7c1f72aa557b634585590ed557ae2ed85baabd3057494755e7a8b605a2a63c481298d543e19482350caa543aac3c6ef094e561aab9c4a72ae555c63c48839116255c2af2c83b10f955be34084812ade01342144411813a0e3432d8875104a1f5482e84112a161754a5cc4612971431614f90c4a2171bbc25385010f12442aaf1c28d0d3941ae25e906b0a6157863248282abbf41fca7f55dd8be21abaaedc67b07e21df287ec32b21fa4acaaecc85b2acb0fd4ab255d78ea21874a6a55d5853e09f2ae9c0c50361574610d90d0ab9f198c80e55cd876e572e1cb8382a43b4a7c90e9386ab93057456d50f790ae1dd487b94d4ab8f570442c55c5a162455a8ccd1990ea549b646388c1216249b4342931f2b825652936c8c7108e2324874926cab870cb43a955c18e0e1404253884710e6133491188bcab7f0cac95955bda0e64a3aaddc64f112156e66388cc707ea474aabdc6ef29c25524662526da4da554cabd8cc4a4db33ac663870524d9224e948874e9083222c44947d790821f5aadbd47f29da1acaadac6650eb543f687290fc83d70e6c0f555b38f2e02caad8c037006a0b72ad7c3b90e361a1c9e255ad8be24a7aad5c0c504f94a5632c838d07e619fc33290b910b621d4412905d0baa4a52a8ec38d2a3956a673b8fed096e3f32ab7c4812ade5442136c0b104d9569e0d881ad0122031aad2c53f1f7d568e7d38f9b096e3992ad0c3e50a5d567e71481aaaa7716341fa953aa16f1d2434690b6ab3b3c3473b81771bbd566e2ab8768a33b46748ab5599a1625652acbd15717b5530e24094c2a14f1c642ab90a6ab2b455c63455118cce1204a885593a8262f6a634c55918d1564624083f708590e861f183a0ab1f12a442b877529ee14dc87b8c48ab1b0d449f1c55927c554b6a2d952c9b4305f46d0449f88d6127c8ab5529a9120fb4a94558b869a473aac4c6850b95561e38392d5117956161f283a0a05b40b4a265583911621a2ac0c6690b6955fe2ac931e8d83142437795350bbe46ac43a86c111721c9a42ac46310aa42e21cdc039006e16d20f5c1eb073555e61c29578aafb052c27d51ab8dde0e348d59534a3d712a48f55515894e5452028c16b00a155ee2539270aaf320f425c55778b1a19dc1fa8890aaeb315ca978af4a533163494c55738a0255c645e9569aad212e2390c83d0de6162c82e838d11521c8425c556fa6661162a8ec8c1216253dc25488c7107a2324412951d2559558e15586f32ac5543ea878316a9df153ca77551b8de6129ca8d5563894e558aab6c59f072155ae1c6944caad317541c2901ca9df11fca7755678e26172a8f2c65d0cf64792ab2c67b1121558e3879034aac30574a7f555f8e4e12d49a6555da05242c4254815d2a71556e0b584bcaab3011c02485d2a2571c248955557918e1d4aaaac3f3081922260fb8888aaa719c42ed87050b795546311840caa9f00c401584109aef01fc069816d1aed5536335901c80a303e409c8050aa9700b401884c0aa93176c3828728aa8f19cc34e551b8b1a546aaa2c4652899550e08a84bcaa8302ec079553f8e0a16eaa9ed50b15ed4da69b492aca99b162ca6646cb8972210436548ad915a0b52a9dc6770ef922f637788bcaa7314dc3158314a9c31bbca70526f894e49baa8cc6ef2a3154de3399524aa6b)) (q (ReplayFast.packedGroup 6 0x2bac8ab926d15694dc625486ef0e120aacb31833b067a59a49b894f19a3a2bdc62c815d07e654bc42d885910be22a487586212cc94dc638484a905564dc45df8b7929e2330c5d853718e120aac2a581cd09520ce481d836b2946595417b829d046a4dc45718c4d02ba0ca4a9153718dde162ca6588b30e561ca48f084fd0baa177c688858726e24a7c1d8849cacd3598c19e93591a3a2bdc5e2815d29de323c33983f52ac2599e42d885f21d65996a878b5eacc712a438482ab140a2bdc578935919865932ab8c15d0952570c46388c12ae222a286bc509118e232c439877920ce435c2b051e7a3ce419ab30c7dd271652aab2fc3492915597638485db2bde47de8fb9066acb719a437e85090dde20f44399568acb30e142ea91bcab371c641a4959aac7f1424254961d8dde532cb2c5391a722419aad6d61d0d692956b1f858b0b1a342c68b95ad14aa5714647563f8e121bbc25482ab0f122952ad7c3b90d0e414cad781e10ba529565288a550a121bbc43188b12c7d533638482ab299a19acb2d51478556451ab2dc4a90dde1c2415594cb0f1222cc41c8727097217541c29282a99b1bbc68e8d0b299a4d5ab2cc789116620e4ab4d56920cd4d7e377965920ce22e4459888b2996162c30d86211a0a4d7c6265659895214242ea96571a0a31342ed885519fe4a7c63d56578dde177c3658c52acab2d645a894f116354b562c592d526ad594e2a48a74a5bb03dc96e5651846e0c42a93c67308d6549ab27ca9929e22b1ab26cae329e22a92b15c71b2c5546263629188ac971754833564988d61a82b23c46f0ca61a82b1fc7090e4e58fc3954a9d8cba195c54e53778d6210a42ea9376ac7f1c942b2856101b60f5cb1f4e23826e388ab22c46d0875590e02b8d34ac430bdc17f83012c41590637f875ea70f15549c3563f85f60be48685381846a19544484a0582ba28129abc6ed27014c1e2439356940b1bbc2548a04a463121c2c3837122a21ad431a9231045e4c1ab1ec6ed0cb2168ab1dc3f5292158e62828560ac6f0f643c15611839a5842b1ac29f2c670d148b35627891e589ab18c649050158be2ed88aaac5b19948a8526d868a49b2b15c3b909f556fe34095beaa3f0574a8f56298c6a18f435756278cce4312b12c1751b655886b108728a9031a7434d94810e4d09ce1b8827306d5588e24786b4a5e716349799162ac3f152cb0e961f091e146c2a18582ac43175489086b4ac3f0a8c890961d8a9642fc2c3851721fd586e2478584ac330a7ca5146cb8b160e343655617835606b41a28e28a513151c94445298ca21d3c46388730e5214a47805615818206ba156c591055a1e22ae6c4b12126573401456138c8e0a0ab02c66b212658140145611868a5322b07d5350bbe22f4621560b8e0255cab02c397085155ce3779572aabf08cc146950aa9e31bbc2c594f083d7198c38081eaaa4321cc377858b2abd06fe0df83412a411f6e2ed81f70fb555be1fb956eaa431c240df833b0dde0d24a9055dd865a44aaaecc3390dfe4a5c812875eaa43302456d82ab09520574502d5132a422812adec2372295557eaaf88a8ab1f4ad45a453718d124dc2804d02902ba4022abdc15d10f55456aec9156a99f19f4aee54459af6495a90cc6ef071a4dd287bc67d2b81339e1db85d298770cbc7d542e18dde54520dfc1bf06660b82449c62f262210c41f184a085c306fc9e382e1248e1c24377925b0562418c18f863702b2339c87b88931f764b6cade81ed243248fc17b8c3b2b1e22ca61dc6ef0e5255ec2ea8717187543de67381bf05620c7c0ac9063048a1924321863724b64f1c17092470dde1c7c29f88932b623eec96d81ed243248fc17b95bd288a1c5cabd88b321ee33bc5d494cf19e555eea70957b198d51163a5923902265112adec63f214d339e0df82b1063e496c9e382e1248e4ee48798205033214fc67355718c4e42c4a6a54458966006c1cb9497202210a41f593c2a4a308ac82f4ce79f7e3acc1788f52912706fc92d82e1248e1bbc3668701227655c43779445112649445a34893895219d43778655051a14cc42d885d1116232c34e88930bbe339aab8d251175151166799251ab7a224a90cc10529360b340918367239b01b41534fbb85620b74082934e9ac3215c25485370c4e532a170c1bf2be60b821cac48d072a10a2672c6612a110bb618082ff21fe01e424986b285c312a438481bf0dde33ec672853f15b60ccc5a493c7065e4ad47ca8d61118e22a417082ed1f023cdc17f81fc9a6f162c92b87dc99cb496c0df4ce387660e0a3ffc045008606a20dfc1bf0ffe330e3349296988b1404377957098774074a0e92188fff5114155870924a21bbc38f960f0a4a1ffc6748ce5198643cc280860f19c634dca8c8fbb10fa22ccb0295528fff583c254944505561c2492881bf0dde162ca65878910fa22cc43787ff21e64d6438f860f0a4a1c2437791cd0bbe54d461d8c450a02554cb028fba8fff12a415586ef0e12162c45488590ffe582ab07d60f2c1a33a2b07c4a9288a0aac38486ef0b1622a43ff88592c16583638c959aac1712a456d815d0a6e18ac800832916915816173872cab7314048d554f1a9e254d2ad2d2e909e547366728c47239a33aaaccc8592bd11fbe0fb87ff0fde0bcaa22c1bf181243cc6009251180656945fa94452b32) (q (ReplayFast.packedGroup 6 0x1bbc38482ab02be34dc3a6815b10aa1c7c31381bf0a4a142436586290b1a186c2c785911af21d3c2a288c71182232c201883d108e21cc81487792a9612f425c90670e560e141e985d505f60be41c88815101a203c43085e9250a045c0de85b10efe2b740db84750ad5045e56389fd022d1b2e3778d371152231cae1927d0e9e19349a28a628c4f057c0ad88550e120aac365861b0c4e1bbc906815e8d971bbc69b88a9114e1e2446388b31072570c93e874f0c9a297cac385d52c16194454e87d315bd057e0af88550e3e1b2c0df85250a1235ea365c15f0b1a056c42a87090556360436585011af615b48d8922d0fae2edc19e83491ad91f5e2c6858b067240ec6b18add06522d2a365c58d0d962b3c66990f306762812365c58b0dfe0ce429c903b1ac61d743eb83291665057e42a815f037e142438f85252bb214fc7f6415f82b62e94155870902b61bbc4538a552b0e1e2441c85010972175488581151166538417b8385201a057c38088871889057e28087090556057c365500d8dfe0ce494b875f23820b5416c862f0dba0acc3b281ef0ae23586112837094ab056c3778855144a29525d2c67f2005295638482ab114e21f41a490030aa246c4879867f173e334caf78cd8944b4a5c443c62f20051f5eb278aca8fa719fc9ca46cb8dde53e4b0192d519f916c638b92272b11057e342900282b712a40af86910dde1c2415587d31ac216c469b86cb118e230441e88731152498c81482ad2a9612f425c872b0e4e18a42c7838507a60be42ea85e9110e056c331928282b72b8c5128117865a045c18b815b0edd1b2e8d295c3154916c66b087d302be1bbc38482ab22562e9457b8c5914aa1b2c314858d1a16345c38086630be216c480e8b5f03ca0e14194900d0fae12e2895c855274233826b0c15f10aa1bbc38482ab0a022b445d28ce11a6e570c1968ccf118e44ac931833d19aa58245d04ba5a742057a52ac15f0dde1c2428082ab0fa631643658d0b0cc61c0462247d382be215437787090e3e0aac33387d314aa35849b08525174a1bbc69b8ae30e0231142c6861b15d64d0c2f888c72af240729b0c6ef1ac21c24155815f2c4e55c41558a7f067a564c5334d619ac21f4c42a87090e3e0aac9b085251af62bdc37788a92b314d869b8815e9ac3057c333929694ab1f4c0af866710aa1bbc384871f05562b4452a8525252e33845d2d4452b8529563339627252e2e84670833d2bb91f4e0af88550e120aac2848501037e2b44b1396551741057e25486ef0e120aac0af88a90fa6231c52a415f82be06fc284871f10aa14946bd486790ae434a3e9cd6102be06fc28486ef0e120aac45487892b0e1f4c41c85d509720e144338d1d25aa342c5d2866b268b1c049b0486782be06fc28486ef0e120aac45488671ac2561ca789657268a1bf43349360a68b31349a28d04a9e30aac37787090f1220e445388b31ac2057c0df866d29e21bf4ab954f18a121bbc38488b3108a0aaca8992d529e22b8aa89c8b3108a1c241558af129e357245024d6182be06fc284871f10aa149437787090556336c5688d6119c2511452a4d618dde142496a8d61199d4d86284961c9ac319a40ae9664974b347457b8c591a16194c3808b5f0b6608d404e8329174934d637f936094ab1d3cae1865115e114a633a8528837b010401e84d082bf295425486ef0e120aacb3494f110aa12a42ae86ef0e120aac0e6960f0b1618a4313858f0b2234d4b21815f1ac214dc459885f2a265384875833b05ee0c5c193836a82bf05740b0815f121a24240de56439986333ab07c6ef1152229c3c48859116621bc41c96432c1e592cb2686fd0cd255cab26cc4d2a5e5932b25cad12a5e310ab21caf12a5e314a3b0c5390cda1d82b10d6210fb90e6e334839aab2f0e34acb563fa1ca4002b10c5d923cd587e3b79480a0570314815476186721d82816c3f12059565e231944caa47177c9ab937324d95466036849ca72319c42ed9390a99b43948a3535f869244ea42ad59b10a949b6339846b0d3521563778709055612a442a8d372ae22b8c52a866324da06fc380963f0c36565a936c6ef2ae2242c48784a91a6e2b8c3a681cd2c3e533c5759519253222cc4638753064e58841b84a5585561c24377957109522424486874d15e219443a788c7118222a485882ad0c4e163ca6a816102be1dc43df8a550a7e360252ac55d039a590a42ad35f09521bbc38482ab299a06fc28495232742295462c8a052a5e215419e8859191e2f14931926d1a2d548e37787090556199c94b8a55140a057419e8d612a462f12ad7c461231d548e459964b2261533638486ef09524d7c155937127422bdc2a19522a6e31c2415596270cce4a5c57b965517894d7e25486ef0e120aac9b881bf299a14f49af91fb15ee548e62c952f1b0247b2a66d371037e1424a91853f1b025332a91c1bf0a121c2437784a9055619b4a91966325aa56bc502815d067a59945d855af8cda1d1c254870914fe2b8cb2e965b15d6216438d91572b5e2ad2b31c70905562efc5789655867a2812a91c6ef2a4605746b088651166419cb3296552cc55996254965b10b214dc37e86272c7d598e68285db19fe49b463d846b231d595625486ef0b16177c2ec88a91a22216493691571911548e28484a90dde2bc496a8ae30dfa58fcb2d858d10b2) (ReplayFast.packedGroup 6 0x49b4b2f8c1a8edb1bec19886cd06924f8c61686570dd212a43b6939719091db625486cd171a0d249f183310cae1bec37487dd1192231c46088cb10ea222c41e90b10ef231ac639876d0aae4a3c63684ff23ba407c25e955b01b603e463cc13920d11db619886fb0dfe1ba4366876d263e18bc31e866f18fe175c2d0869b070a1184a814c6b866212a432b86e9272d30b63668b8d0dfe14ec366834927c62e3424c86fb0dd230b465b8c3518c611947f2919f0aae325a616c3310df6481485c91571859317e19886fb1a3632fc3ee88c9118242c462f8c252aea1bec68d8cbf06621f744648c5f184a23048588c6b191a558457a4c6b8df6346c65f83310fba232462f8c2509520cc43ee88c70df61ba436982ab1a6e498c3878d1519be15549448cfc98bf43a437d8a4f149a0cc432b858b0daa1b3492d833306820c749e3831f178608c431f824502ca559401494a5191a34541da93c4975f0a9c1b74887868a341c4434b8d86924302198c6fb06621c045d78cab09521ba43668d0906924f8c89d8c7927363402198c3310e0232bc6d18baf0e020cc46538ca90ca21b346358b8d0dd22fa411b834927c6324c62f4ca78d9a4d7a649c74f118242c4a9d90d5194e522c6494c6b8e020cc46578c0d8d9a40fa511c6e90da64872198cc0d144648b419881bf144615342a48c0d0d0a2ebc38086e909523ffc63592c9272d3ffe37486cd23a6570430e88c70e9d340e328934299fb4a7c9c396072c55288e3808cb10682288a513d4f720e6480a511c7011962499c3808cb1175e1c0460686e916a249f446090b10e02289c51186d50d9a496c199922f278e0c7c12293c502b20594a7f8029076a31ea606ccfd068233f41998c0d1a06096c5d78701278e3ffc1028b5103ee3cec1978ae29fff30343808cfe99fb30343808cb0981b0cc40df9003181a0cc42a881be981b1c0437d867f0c1e49ec6068cfd0bb63fe2773d2e905a90cc608b833121ce2eba403c343245e18fc3b643318a122ebc37491c310ca463c06d83308f8b0ccc18f433189520cc446388c1107a42c425e928f027205ac773433189524a7493e90f910b220f425e8179027206e419888070f893b9e25488c7118220f485884bd251e3ffc07c811b010e3b9c3cd4d038e02340c5d88701022e2dac6d1c34306664912681cda30e02340c36690758d1a1d9a6d1c70124b60d1c6584d0785960a7c8b34d03a4b632c267ec11704b9230e38286510bb6230a606c117181932b6328955327161d3a608d5c722ad2ebe38086fb0dfe341c6568c11037e342c36690752276340c6d190f3175e597467e4da38d1a1d9c1a68da2a0eb0d0c6d14c118e021bfc68586ff0e021b3483a8c1121df0d3c860c5510ed141d637f8701195a1bec08b8d069b47045c6084cb1822e304a60dd3d11961305e65c8cbd0bbe32b22d7c6f90b5d302e30086b48b5f19fc38885ae980311545fbc3df077d2fae38a87408b5f198c300940d22ee16bc35690ef0e792f3e1278dde951b10dc75647f987d61fe212ecbeb181609745468c0117ee48cc5e74bf797ee305c605956d1835302e5468c010aa2306a5fbd4a717ee129c12e85010dde368c25c838d181619a437e9573239222ca6d1c839216242e260ac68b20052f7690a84b896db198404e9074961b0d243b34a8daa262f74546855918352a36a898bdd182a1a0412e866516da100c58690c1151930565b694a717ee30548f88864982b30545b6846f2a262f74a538bf70ac2306c2ac8da30a0a305aaa8c5591b45544e5b694a717ee462c858886317d6118c80f4855a05e21525b6cbcf26b2097660d8c192a26097460b86eb0e9e2304858834916da57b45ee4b6da94e43545fb478788d619442b090e30e9d097638895511802529c5fb8349208a49fc89d876716da156460a866f17ba11ac32884ab07ea43549cb885b10ba1ae4417888b04ba1e1aab8c34922b5554660d85512aa2305cab6c34924fd554660d85510692529c5fb8fc12b2a2faaa8cd5c51041544e32f8b0ca18356dc86055038a7e10a2a78c3e908ad529eacd8c1aa93f031422c45cd8d0e1b3436785cd20a6511610f81e104de07f29f4c07d01654dc637b875aa6c30f9401c804301c6440a9a2cf751cb212dc7b6528d8f42047a941cd6d071a4da245dc501116622ec42b883b0ef24a3c170816b0ac947b68c584ab23d936ee2ec81f71b754a0600587b502c5489e0748426a41b554434d51c185c64a62895d53b1181445e42e94a6a033196c1fb84812a221a049bb809b2031442e44588008bd3199c2f4439587f20e5284bc6f32b8541761e9956ca09b05dca81500d819e4fa2737c16f293d35ee37a928c9af3199cac84d6d8dea41726b1d04d00f2010c22b447585fe11d2622c5d50bb2172c68b4adf87d6186403784a295bb17542ec85cb1a212b1e2ec8d04953b1964acb4a639cde3c2a52ad147222e57ba3f7c2ab0fde451a502c12f003a042c06381ae93fb08d45af48a78d9a430a443c345212d21561f4849a901f1da43b586cd0faf18bc80547d389524a043a8861b0c3a22a442c8ffe8d971c5cac44627891e10bc213931107f2508c9ca45e9891e1aca2d8c85910be22a48758629062d10e60fb84388b230fbc1d185590b1f120422a447584520b520dbc5d524d9057e03a951882b71a3480141178952))))) (q (q (q (ReplayFast.packedGroup 6 0x3472080c6e90662104420782e102020fbca5986e90662104420782e102020fbc91d858b0cae0fcc3ee88c90d621b540ac8f0917e6057456146b186620b843748411081e04041f7923b0baa319c94f919f193504062f185d90bc2313c51b8a33196a0e3425486572406289c46488c72a3a21d4412883d0e421fb495690690972040406b813d22f9173635686af01e2126a2e5c64908510b86198840f0cae10442ec85df0baa162c36682e10b96344465d8cf50b22232446388c1108e42c48ab91fd19122b7494f83a325ae336a2e5c2e10662103c32b84110bb217542c586cd0b9a32d4652867d0b960e8c3ee88c9118e230442390b125ae326c597929f18ce0fd450a8b9524b62fccb1d8ac28b9b10443848331081e195c2ec85d50dd21b5436692330952045c9a188c9118e23043ea883d10e642c425c84bd0e56455c1c2859f022a0bdc2e68c8317ca44e419988ac8b9b199c36886cf0d0212049ae8d790d6208c404d82890b9a09545aa42e18baa35ec8f884110662177c5ac84110662177c6bd8cbb240a2efc11982e098570fd4aef427383fa0bfc13942e188220cc42ef85d5197648145df840f0cae0b8462f8c2b19b5481692d8c44a3fb1a1c3448c89177e0fd450a8b58a24f3db42cf8f16a1ef05745784fff8a961b4c366851b025613d2784d4c5165e28545ca4d7b881e0cc420885d9196a48146bd9157190535ee19884110bb2177c8bb8d10988b045c6104c2ba53e32225eac70723f921de784817b1bb5174608b8bfe89a3045c613440f88221bfc660840f246606fc19885df1a3a176468b867d0baa1344647915723d642c41f788630cce56bc35644d1a53e56fc670921118b1103e36686ff08220cc42ef8d1d0baa33042e886b505122d7c38084d1009a1ba414f8bc50bbe34742ec8d170cfa17549ca8c590cb2103c43b882707e62f52207c2330bbe34742ec8d170cfa17549ca8c59071a19646bd8c2b107e20943ea8c4507e6449c2074c45864e54f2615c38d1856323c94f926f19c130ae11986590b160fc4aed882117ab437457b45d186621bfc20885df1a3a123c62c8659090e323c2308cc10b161744ab5882117aa2f1411995da97ab1bfc6608411022e496c61345d18dfe2d7a268c5d90bbe347468b867d18890b8612d84a708221c1c28083310dd21b345ea87dd1a6e231c41e884710e60b8445e94e1022a175417b8c2b06660b5497585d107460b942684c2b88220cc436687070a021f74463887326ae43dc6104bd5822e10421f7cbd5187210441f7811717ad2f5619886e90d9a2f5432b8c2b0692522c9f18c31274630a2615cbd50662195c34284110dd248b42ab8559233a3ffc6154c378b22231c439870920cd2f561f784110dfe30dc08b8bd487df1bfc1f786cd18b21a149bc8c58a6cf177c33a828d1e010fbe1a0936707de1bfc58d8aa50a860cbc1998f94a6cf4e6c19886d506861f7446090b126ce05643e243ef86621b341f78c390d0a1f7446090b126f6429c61490d518614d9e299853509560fd4618941318510fbe19d8331273626e44db87dd118242c4a52815902ca059ca6a94ff07de30bc9b38029048648baa52c6d50f894e6e19884110d9a1a143ee88c711825704858937b214e455c61553678d0e1c0436986cd076a0e0c9b385caa70f02749415125aa6a449490153698bbe549280cc53f20314b2612c80d504a54b162f18213296d498e06e80d704ad49160e6836a85db472445942cb839a199c36a834106661f14917824504860b2c1b5816528d618fc01493bf05d90b2e0e682cb22cd48ce28481bea43b21d46b652158cb628528f8c67d2729474e46387dc9447151c51151c98eea1f72860c32f06562a1267ed25b23e91db62aa8cfc8b23195c9a144118b221bec8608cbf0662195c9a1876d21821bec8e48c570cce32fc208855d0dfe230485891d3070a455c646848107ee540a8f6c4ff2589477611a9000a3a71bec86086e9197e164446488750662195c2d085d5118242c43b691c918ae56fc8ab8c8ca3931bec8608cbf24761642208d0c10df62d7437d90c115ea164437d90c12392315c1978410a3931bec8608b5d0df6430467c876d22ee323465f83310b22195c8e4832f15e9472637488a6a2ef1c042a794c6a10348bc3e2823102b24202893c2511f35221e0e68886a06308cc80344118662164432b86fb218232fc3748751119220943b6838d16ba104404e9030a1f308dcab250c1994e1db2453d1c722ad1646860876d0dfe1bec68f867f197a1b3462a8cf70b22308c1a790a70a7e337429284ff1f71164615586fb0dfe1b343b68d1f18aa33dc65e83310b161ba42c88cdd0aae1bec37f876d114e347a2c8c4a90e1e22a442c859098ab15448614591a9962114254867f09fe47b48ab90d3099a31542c88c8aa1831db437f86fb1a3e1b3419d913aa0d312a41c684c0a03f0e349b48d7a85970b2c1b64fe58b160cac9c088c922b9341e83f91569957195c8ce4ca988d64d0c871901e992f03c424e4c93a24e35b263fc4ff1ee9317e2c5956511921f72616c657272d306e2ac8d728edb0cc42c586fb0dfe1b343b68d1f197a34641a493e30c9e322c33983f522ae216c4488231245e308c11a8b5a8edb0cc438086fb0dd21b3432b8c5f06924f8c5c6876d196e318c65087dd272e2324255888b192e) (ReplayFast.packedGroup 6 0x104436681d722760bec236811706862d9a236c89f0109075e0eb8239010a1044366846d17364284256c11717f111b604286cd232640fc23684ad1701154e08b8c1e83af075c236c239010a104437f86cd207e045c6d18b728493045c5fe41d78dd20cc432784110bbe1f7446488750b46222c2c585530ce60fd4780869b11220924108846d0fce075a2a9c0850d9a104411c8553037e461419887dd118e12a437485d10eca152481f8b7c8ba321cca249299195a0b8c8f04553866208e43ee88c91116231c20885df0c9e1ba49368376895b31ac11c438b871617842d044798cfe43221bbc509095220f425c838b097a47ac3ee90e72386230409c88652162463c94780db2ab603e408d87a1106a11e42ef8c36847312b411c86e906621044042837702022fb43ee88c90cae162c38482ab1a6e493c8d19193171e43e463044ad994e0212202c32d229508e611c80850d9a56341bb8411080a0cc42ef86570fba2324445926d0dd24e7404282392346316a202c23906ee0cc425680850d9a1f7446090b1247a56342ab8c5d21aa3242170c6c90a6508e61bb8411095a0cc4374823917164d9c595423986ee0cc43ee86e9066210440808377095a0b842ef80850d9a231c4398529080a2dec11c8d72880b4d9c58e919316510b862ef865705c2101493642e18cae162c5f38b8b05c22ae2283d0e522b90dde1bb84ad810a1b345c643898aa248f21bbc6ff010a0ddc36683891ae631921c4c3770dfe328c0808bf1010a0cc438086fb0d9a48f45c9823706924d7c98f8cb9182e32cc327926d2a7622621bbc6ff1946021420883310e021bec37f86e90d9a4d7c2ac85571972305c6328c990c9e49b49b9852885f7303404242399712154c5bd41019b46021619886ff010a330432b81010dd210441c48ac305f6457446488750b4252dc4609029118e21cc2c587090e521c9c96283d104722e5492d8bf3055622a41bb838f102a1f2c44a847182ba400211cc085165e08cc19886ff010a33041c48c39158608e417d915d11921f5443a86670cae162c374956518ce45dc80c4405a392226a11cc08515861bfc660823905f70cbc5974239810a0cc408086ff1982457446488750cae1ba42d088c12052231c439888b19762b0c4fb89f30822162c3848729258a08e45f9925b080a2e5211cc8730e121ca417d815d05560c5c4548625047608e425683772c3d101665d8b2f2952578a1c4c6ff010a330437483890ba222ca1c4c4050712021408084110dd21c2439482f708e2221c5ca4471810a0cc437f8cc10cae1ba40e681d917e60aac19e82372962452a1c4c6ff010a330408084110df61ba43698ca5234a231c439850708c6319c2948c9b0eda32d438280850dd210440808ca50dfe33048d288c710e614a464d850708c6319c19884710cae232443a85a10da6100c2aa853b071227dc4f986cd0e4e1ca427e81430abe4b143b9879129664b4c71584f503163c2a294c7072079141e19886e90dfe021466091a51192209432b95550dfe040420284030a0e15147bc8ff70d563f9a283c41102020cc437486ff010a33048d288c910ea141cb1e440586621bfc0428cc10cae040420886e91976101465291a508de232443a8825111658f4351920d0a0f0934597440586621bfc0428cc10cae104465d87dd1192231c439888b0d62319c2028671196a14a464d94a9172a0cc420886ff010a3304374870724b62fcc15584ab1a6d1016042833108221bfc660865711161ac463381010dd221d42d083892c7a43a44fb89f30b161a7434d80dd0422101444881d70f8e1f2440c877f0a0e326ca1c85292a7e32d2283c7070a0e1c9a358c67326d117463ba91a48a5310443848a228a17162c90a41d7842209240eb81e6881f1c14b1043ef83ba091a176c53f1fe90b2e0469182810b0cc408080850cae104416593430dd248cc46388730e121c9a042c411059648cc04281010662162c38086ff0dd212a44fd8c590cce045c613834124b648bc29f8bc516be55bc118865b2a2a323a170c3f50cf6426a165c411022e021408083310dfe0b8445c88b310ea1dd46b6840f05da0fbc52b8a5305950bb63ee8c2685c3104408b8709010a040437f86e9117a1c9c39484fd05ee07340ec8bff0a96160c2c3848f0a850766199834106d50216080841106621bfc374808505c21c2408b90670e5230840df82f706660d0492240858e420cc417683310e42474c19887210fba1ba419881010e42195c40b85a303ca10449a683870062422429485d10a9644942c586d30d9a2324460888b21621c2439395210e5213f428581d905ee4b1427a8117055e0b8caa986b1294e2f5c4cc928917ca19cc1fa94ff29022244042876e8d630ccc77345d186621c8432b841124664d0c46388730e124d5a294c3310e42195c08084110e1214a40df91e7268514a620886b10e42174438481010dd2496c1998341039a14a45d042e191661dd4170472188221bfc26883310dfe347432786b119c204043f6889d0e411fb6198864f0202104437486d5102e21cc2d181e50e124d5c394923305ee0ccc1a08fff05aa4b9418f46b18202104419886ff117a22e4459888b0eea0b8432786b1022e309c390c72124b62f12390c6750d3a0a345af46b18662104408082ed1179103e3ee8c5887df1f7419842e18fba)) (q (ReplayFast.packedGroup 6 0x50406d803f0412016423d8837086e11f46929333181930de195832915ed30ae0748c1da7fa02a260cc93f128225ea527c5930b2a293c5a84c178c7218c41af86b2982318e43189108980b164c2ca822f180930366908d59080e3572602c3e70c292fc632b8c9297db088c0ff4a4f96ba17645aa4a39947217645274bd9996a176465f4bbba9b6342a5d3c6710ce6320a5c9c5951726177c2eb8d149727164c2ca94d91a112e3e2c9859929392e2e39f83ed21292e269fd8b7d87d212825bdcb0705f514c61f5853096af14649534b458c6e18fc3574b2b810a2ca6ad89178963b15243b44b1187d6161a583c1bf19492bb62c6867718552b761f4910495af06fc17d4a759e1a3fb42af8fe6946f48cc3954a2783925502511c65d0dd6176c9c491a492f7182c306807892db1b3436987ec911b12742bc95b4894b288c0218049111a12944bd896d139628744b84a23894a25ec2bc888d1fe9272e23f845691871bac461496d9396261c4b684a512f6223402e80490086018c511897108ae15e47fa4a23886a119424e8fe8939712944bd888d1396266a50ecfe91fba10dc71749cb808601248aa8971112a29d412e90bd12f112962ae888d00ba0124021806309fa266c4e58987094a27dc4b884a108d63fa2252c9870aba0174024804300c625b4251846f08ae25c4252856093f71c5429749f78d160fdc22f49cb80be018ca4a852e894b0fd4024804510ca215c84290d3094a25e44cd871909f525d6031805f0a4d22b6340804900860fdc86d488d915a25c4446805f00c6155429348bb8be60972456c8ad132622ec37989749303158443288b190ae4352456c747115a22c437c8593111a25ec02f806309fa149c4ba84db09aa4df437c846b130e180439e82bb207522ee45888ad111a25ec27e88e30f0e261c897838512ea571441c88631182130c2b281790ea522c644688b0915b260445689930de232ac4ba48b180be018c29748ad911a576244ac6850e2e5562446c5511335221e1a3854d235d210e2fb9566906b197c818480f87be014c26f802507751fbe1c68dc88fdb011402484fa8fcf458c12e47c789963ad23e2c04928651dbe07480f126511c0615887c48dd3346c3749247183a1c048798d0d0672203c2ac8c850cee1fba380caed1a361ba49238c1d02ba0cec3f6876f10051ba668c86e910ba232c57687e70e011ba668d8835183a0d0c57686e902b20adc5ab87c7065e42d498f8bbb1a1a08140fb83331e711ba63748d1a906b346c576815d2c76321441a94131d72335a41acaed065a057468d834724962eea3f7caed207634042c58b57065208d432d94c126b231423f6caed02ba405c5ab47e7865e2d5a3b7c85d0edd1f6e1fa90d30f9735fc19847c78aae156466b90d519091dbe9478cb684d319e413446ff85f6346c2a883490dfd1db61ee849c8ed708ac15347658cbe0cbc3a847018e021d52390c3f521aa465c21f47018cbe2d5a37fd31f1a1a46c43b58769177619bc34587030e32321466b81f7066221f4442900f0ef61fcc179927b18390bce19e82ab210e451c17986fb85120c9ca5046e98a6614d425583f519ae504c64246b1895653f2312c34722010cc638583308bc31c343f745d186525302061c3ff0186117a236c58b2b750bee17d8c0508da217456b95e91941168e2c58657213245722c8d149062d163e87588cd0ea914c62ca85930c29070e86781c288db2b5c17d8c05168a0ca4298880305f611b4602453185f60aac60244cf8ca21d42256c32b0cbe08d440188cb02ba1d4435e831688db2d140ae9236882319648464269867a451c0fb913f04d10e1e19993a486ef021497581fd04420b5a192c22903dd0ade15b824306490bee67c8333248e33dc5a28ad7065e0d0c17d853f1f290cc633b908285f7496c5d3833119e219d45a2833b245e18fc17d8cf70cbe2b5c1978cf9214e33241bb8c730ab249ea1bbc2b107ea4354840885d0d72475a198c2b1168a0bec67b865f067633e489d93b90e2e15646768c730b1a19dc1fa908085f7491c67c42e58cfe2232156d23319f213fc66f4249810a00dc01a82da8473120c50e4127810a0ac4ad893ac8203021416b82d105b9021e8728316810b02141a486cd26be104411c8b8d037e04049f184a70e0e140419887010dfe1ba412482e5116622c442b8843037a133c17d864f2a464dd44e583870a624a3c45d8117055a049c043928085f7455c64342e58e0e140445e935729f2321c3428c108493129c38385010b2234dc463884710e6133c17294e082030cc42088239049206fc0808591118242c446386e922ae0dda080c4110472045c08041d787ee163a080c101010a1b342ab88070202021419884110472075c12481bf05f61bfcb2f8c1885f71c242ec91f72955092608081d70472021420886ff0d9a594c2a48807245a1da419d82490aa6045c12e87db1621092619884110472075c08080850d9a1524403922d022e598412e410184921b3404293ab0201092608083310492195c0eb8239010a10442c587010df61b3417d81170e1219fc0df92330a4a164420788c704ba21cc83385d50d96435c02686671f960e345e441018472104408084ad0492075c11c841106621ba49b38117160d092637f84110472040412442fb822e46145ec951504662c1a0ebc239010a) (q (ReplayFast.packedGroup 6 0xa343f789b10a723ddc7b4859f1e291fbe01980391305174647287ef0ec217444fa47ef91ca23a22e8c8e5134623944918659248e1fbc472858b046627a44b986750ba11fbe4728691194e27d447489a3248e25cc3f7892291cb23949d0890b073600d4019803900d201ac30c8a430bbe4d646598e6d1bae05f419c8f9891cb0e6c2388065006a00cc034806b0ec24e8430c82a711da32ac1c685df123e239414683391cae37040be8f5e91db0194238806927420a9c035839b0c321d84476847100ca0034008803900d2464c2a480c7245a07fc5148f451ed6098470e48ed8952249447c88e52b7223b2492c06b00ce14ac664850114022694492864f0bbe4e1a664c06900d60e6c30c80391f923324514c5df0bb228a266bc6af0cfe24fa664c4710022004c035936d0d0a1c5c65bd22d0a920eec9e24cb3936e0e344fa4cab93d20e344d64ca987ea341a3f7c329013a00cc01c93a106721fbc4f44ca78a7245620f5c28d1275016e1978754801f016c007800d002607aa421c67d1085220601a80371101328601a8037010a0ccc8114c9986662462649c085221d321601b80390cd616d2630c66526e130b633090dc945705b40b58d9a93bf277c08b897e940712ac61649d989564d8a4b7c4ab0ca24d8a238c96f208a11c2277c4ef0a65271e3288ca888e327d44b78035006e0c0c92d82d5132e0c9c19c890b14a624fc95a8235118240a42384983871a02746de496fa4b625bc63049779b2a391c0b68e3c92df496c033801300d625bc4f6815b0a5e27648d183512362275487985590a0a27941df8a2b137525be4b7897702b60bea4bbc96f02b606fa4b7c06700d6157429789c7140625dc08b806b002613141dd850912de0d1c879898314570e9c7ec4977822e468c4bb4a038ab246c24e3c06700ca003c009806900d60d1c8d8903f21e61c648248a2b077e04bc50184ff0ab2271c1d38f471d4a0bc47d84c738e1613fc1d3907698d7195c32f892898cb1bac9ce4c6193ea293408b899687371bf41cd4c5f808e010c324863d050d316e1ba8059103e4b9c1d44c5181ca0f74224849c986f00ac01d8e1e982f0344a1b4c11810a0b3a606cd2f0371301656b8ab897e31c349794bb99f8e10dc7e24b9386ea0ea25c7c3cd0f092e2e3bf9115158f05b4a0a4a4f82d603e49e648a78de6229a052c78d014928e607f8e2290df08bc82f46d182624b722ccc3cb28dd164e19587508983129c260451180ea048a216c045009213da1c5c2631af9079e0a883e90a5903f631880fc824302a421640fd8da21d6a07dc0eb084202ba004c51124661452001c7c10fea1efc3e4879d027600b4109812102360bf4001800901fa03ec38486ef0f06079c0f487890cb621bc1c5427f81f204e408d42098086011c14341a1841235540d082e70b2a166413f8b9286471a743fe84ce84ff068419d82091472362431c86430b261654191827f053e293c3074405a1f223220d0c1a1080a0d546b74a4f8db2164c2ca86d117161cf2202c405068a28e431c864304fe0c8c6b54a3984121b6431886d10baa44c439e8ac6880b101451c8bc50b262ec432b86f103420c9c580833316ea0aac8b24a3986720682191c5950b32088c10041a1880a28e46ab81a104121b8c32183231aa2293c1248bf0834308246a88a4f0c72190c37185950da22e3c695824905ae0b648258103032e06340d090911a6234cc6928bb900f604fc066828101662dd43c8815d17b31ef40dc4bb98dc6164c2cc86d1293a0b5a5c7c2091aa21b8c2ca86d105d634fc82582d6949f01140238b8e9473101436886311472293c196832920162d7a527ca4f181a2dd2527c6d10dc618c49158b13201611ea51cc6e314722a549158a7e947328e4368863120162bda51cc32b14cd10162028341149d101620285950b32096c1028a391a852e3e69582eb1a7d293e321922e880b293c15585950b2610141939651100243ac87488cd22c633fc5dc8631252d10163688209046e0aac2ca859904b608142c9863120162e3c1b88369032a35040fb8cff1a2e2bac3788404971f1b4410486e3171e0b5a5dcd15d1a2d2e4e1028d42880b195c2024a4f8b2a166412d82051a861b6436882090baa1cf412d8595182e045c5ec4a3984ba07dc5ba453188f6299a268c4d1198108261048d89041218e43188b93045614c45278157041218e437185930c62165436883032b622b1c35682a507d243fc51c910697271abc1818ac68a6308246c48c37180a0d4c1af820918222e4c6a185311add2e4e2c9859517722efc2eb8bb0949f082436c86d10e76293c5c94c179a2a07dc5e14c058c72190c1af835304fd293e2cc8593041218c431c86af054607bc3718c110c860d6418e86d10d5a1b6439d8d3d1b12293c5ec8d6504a2348c60b830128be30125c9cd89158f2e4c2c985950dd22b1c6884c4f8cae1bc48fc87dc986f16542cc92e2982f32c46844bd98b2616545ec8cae981b190c37185930b321b4496d8322980b36246b8859f1a792fc60b281672121275e37a8bf0906f067c191453184be3532104c3030b2a164c307822f0a62185460b93a107da0f841e28691180a166410086390c861b8c31886b3064a0d941ac89d7063a082423ec47b16be299c1968b1288f730dc613832f1529082669d8d331abe357469c8d3f1ab6) (ReplayFast.packedGroup 6 0x10ea1a5c00d039e43fa096c0c50d1e0d2c8f740c3801a1a3c38d83b90ba640ac06181fb214a12c409684fa90c7034c56347fb82a230423f7c64f0e0e1414a91472d8a0a4d5a394c673111620bc23292228dff0fc4339843a84c3098c1308f408c33381c6ff825f1c2d1766237918b2162218cb1c45a18caa08cc14682528b3739940bb8dd08a0f00840128168898705b483244bb87a20e3a008c16d002112d604282b505b911c609b8128849311bc2328bda83d7130c35d84ba80d7200c875885d119a42ec29b4069801a01e4881822d0e79019e331860128e9014e0068045223100e626f8053004a0efa01bc6f3238e535201ac6670cfa1234019c5f90d59004601580d327f10036650800d00220aac4cb4011801a0aa412480852b620d7c1a9806908e200440fe81eb0072166c6508033006e01ac8798615055625144c58c9904ba17640fb8dbb1e260934794400d80ce003425a832b006912d601a806711b2003201ac067007200348ae88c1205212d44638873006a0bdc0348471002207f437891470e121bfc39444b583d611c48a3895c80cf019c00687dd0071019e65081eb13161c242388945132e00d417b8069002207f400680390de2195c2c588c9118e21d48748873115252ac12e95170baa168439684b512e500d60f5800d00721bc46508471006a00dc16a82490dba019c4cb8945131632649b3935f1309019e01b803505aa0c9c006803900ce141c12486dd006e00d416a832700d211c400881fd03d6003401c86f10b3601ac19d833d12ce257489d89590c32545c8ae927112ad141e28383108ccb141c8a341eb83d6003401c86f10cae11c401a8037060644b416a82a9064e019c3f7866512cd1fbe0f58037006a0c0c16a8067064e44b436e82a90fde1a4400680390de2195c2cd808500d201ac39e88e50c251fbe0f584710ff6259c4ac80670fdd1fee01b803506060b54193912d055207ac11b800d00721bc432b86648fdf00dc01a830305aa0c9c89682a903d6003401c86f10cae1fbc8ad41eb80d211c400881fd001a00e437886571942021401a8037132e251438883030e7a0b542ea832703d62614761825d2086458a0f5cca1132e00e42cd806900d61a443098065869243ca01ccca1010a11c40328033002200dc01c806903d625144bf9321190a16cc33181fd12d624641538985051a1fec4c585f311c2097404e81f71b6d1fee650847103d6251401c897f123200dc9908663130a0a3433a80850b66175400686eb1e0107ae3fd800d010a07ac4948c85123e220449b88b711b30cb446c48b7a28e43948024881855600dc01c80850b6617546508471110217cc45b41eb83d6003419587fb0b1e451a3fdc08508e200dc01c8955264216cc317864d0cc6244c033800d065611c44ac82ab0baa259c034806b0ff62324460888b20520c4419d9003295a254c30b926d2afe252a3fdc00d06561d520f5c00d006e00e4326932118d5003e3ea88c90ea90036650800d03d626cc2388961132208dc3fd914710021f5449d800f2a162412007c00d127611c44b089910ff6451c40090e903d6294c1468a3d001e287c47487170e2228bca558a4a91d30034529847112c224ec146935f14791fee006899112760ca448241eb801a021464281eb147a199c65089910ff6292c08b89f083d70034238896103d6003450f869100d201ac4748619001a11c44b0867514a600440348ca1132207f411b833d2a2e457c51748e98d2211c40328069054e00345298a1f0d2201a403588ff0c261a1447448ff801a01a4238801103fa25845299517145e175c0fb8f2891d30d24a5648e5a1e61fbe19d914a8dff11c44b385d50bb2545c4ab4665867a452a006c00d2bb1174626c852688033d846e182511e2d0e6e11b826880cf11c411b82351225004ea8c8a9c801b1d1c238800d0026174437b944b11ca162c1cd866526e21bfc3f781a112ce26dc659865900ce44f44e884010cf623a4230902d046208cc9de8cd691d34e9c474406791ca1744a2587ef136e19641cd890b0dfe019c03285d52506027460c48e9946a11c44b38065001a004c01c806b018e27441de88ed11d242e438a885b141a43a447cc1f7066123b65dc8e1a91d315b485c873b10b6175490e47ef8ba20e6c33293710dee1c448ad94950cfe15bc2b686b306b21cfa37fc5d107361bfc4fa439b91ca1744a25839b00ca004c034806b0fde27d44d189e90e22461447689bb093a27941de861308ca175c5ab8fd1074e27523f7c8e50ba2512c238806500d223a44b389b71486242c49f82a7051a1fba474c8e50ba2512c37b839b08e201a40358711230a23b4309873b09fa23e447491eb129123e68f5899c91d3174438888ed0cf623a2476d18508e20044009806b0d0a32da474c4a90ba21c44472944b0dee0e6c034806b0c261cec5ab84fd23d626b44d2943d135123962e8839b00ce0194034806b220e23763888b8c8dff1c4462a45d18736174450d806900ce0194035839b220e491c4ef45d1873611c4033806500d201ac2e8895d11ba1bfc30c88e50ec22522472c4710dfe25644a785df0c9e00d401c936b25060e340b88e6c8dff11c44b386ed194e252494a894e8ba3174452686ff194e26c44f686f525291bfe2e888ff0aba1bfc4f6806900d60e6c30c847100ca00dc01c82a7126e)))) (q (q (ReplayFast.packedGroup 6 0x46c457f83490b6e21ac93f8b4d0c1e2d3c19e85db1f8516ee9b2885a820304040428073044e0b3c16c44c78e0e422443992990b76131c393491183de0bfc6b042b98572059418f49038dde28da47ecadb15e211bc55246a38ca611bc35148f580ea4902479c229045e0b6a3f2c15923b917c62f895ce87cf11142ad429587ce0df41cf40018496033c1088263052a00043f248d985ae0acc0fe484d826e0f2c26580088a2b04dc28a884d08e1169e339846b0b4d235e19989de91a7216c42f90eb2a1d21e60a89418907f0d3c93c482386d2208611282d68fa31c4c2f986f90e791eee1ee844928a10c66155815d0631187e812900a86271b24189403787ea00dca7f861f29191ee60ae89488cd31424ab4465ba036503a2e1c3eb094516f62e1904a8b4f1584ac1869a8b4b07240e28078898319843ea8825013a40ca25fc28d29d1102e0128122839702b4057801d254106061a192672781003e199866906720c9c015802f005a003c481898f127208d40e58a3b0caa06020e5d57114a1003e007891711a616340178031189e249c49e90450e2216bc48889310ca21d5460d88c921f22482007c00f046a08cc4a190451329003e32f802b005e003a0c0c15d04b21eec0c041c7838e072c03c40bf8cd2169432d80bf0f71095607482a6817f196c2d3866904aa237451080bf2516282a13bc8ab116221f205fc8dd0df209dc05f86510baa27cc46e81cd0816273c2a784c10b0e20fc230847f104a553c4da440b9156476443e40bf8baa00c401684fd017e27cc4e786f3094e22acaf284be84ef23740e6858d0e1a44cc505830313e609dc15581d9132909de25386f3006200b43c48839060646d425f40bf91ae182430385d50ce200c401684fd0a46146451a8a5313e6282c37984a7097e1c2c41f90e90b7a16ec0f883a322c625943478a3d017e58c4a3942558cd2163446e802b005e00c451088d71482180433182772262205c49e89cf12ca26d432f823307e2576c3e8882104aa52e420548178df21804b119493144e148c60842778c0209da1a5c6630a8e121c89e91510c060d2c83c8a2689831bcc260465b8cd227ac2d28a490de6306441e88c724fa24d2260c031005a13022d3c6690b4a169c32d87b991ba294232dc02f0062313a2d3c6690b4a292432b85a710f21f6449a85a5149200ac017865b04b20cbc47e465b846a08cc4c4925b12b516962d2865b0ec226ba32dc5a519862864015802f135227aa2d2c5a50cb616349d08cc3204e249c50b88f313ba25f433888d88cb7512c66189a68b4b512c2d286590cb624722d2c3390f724e3c015802f00624ab44d4882313ce205c2d247b9a8960ce49c789ab1342169437a91a91831169601780310bae1692334c8f5177228b433487b904ba491c51947b9865224aa35ec6c9062d19a65dc8a2d0f72278c37a8a130cd21af494d825c8d7b1af435d802b005a05740c08a0f0f6d1ee6015802d182e06043dc883d13c63066254954a982f05640ae838704b9304618387429773278c5dc86f30952552c41e95568b4f00bc01886f10b4d2ee647a832f1255003e0078258972703fc0b14add8406081403b8027077920b638583a70cee0fd4255882d087500360068adc92f700344bd47c5801a1f125c5c00d2b5916be00685ae8d6f003435b4b57801a358a595c00d2b992c960068ce6963b0034b0243b7801a0eda582c00d20212b1e0069120953b0034a2a4a5b801a440a529c00d27e529360069036949700349da4a43801a4e7a258c00d096128f600691b6946b00348884a2f801a444a44bc00d112d28a600690f4944f003487f4a1f801a429250dc00d212500160068004941b003482a4029801a00a203cc00d00f128061e38c5a93eb2c14592832d14b509366e8824d1e3927c6101924904461d0a4f6c1c722c127a600683e921d927962a39230898704fc2614599808216624efc2b11655275632c956a93a31bcc8ce49bb8de234da470d49911c1030e2aa80c28dff119437f49b78076305a2c9c65f0b2526ce14e8a2693631bbc937423987ee08e24d6c6f520d126a632c901e934b1bac65645e1867a17824a7c131129d244e07c891293470f1c5c9427f82d609fa01cc3df0071267638890ee932f03346c849918e322c72257c4af19c5262e06593e8872b199c1ca4985810a48fa4c1c08524710b5e04282d685bb021416e42d9810a0b624bfc66726ed25ce04292da92d71c149c846278cce189a449c63d1125259e339964492c302147dd495d87d64cea4acc03123fd255e042934e92ab194caa24953801a0fb411691128bd7085c2f5494f81ee046a4a5c40710c525261969198928b017400a80a8927f18bc31a845892771b3436984f6926f1c5427b4929828204fc39549258996389a491cea7086e3aaa308d18b232e184248fc8cf1af124660a8931712321c54293491982a24c12489c173279d0b6e04282da9217446c00440358cce210c76185951b0e453c9d38035288a41649de49058bf6453247fc00d20711fe600687f88e4b00ac5c543a99b8e378c3928dda800f1e5c40e80b5000e0ea21c9c375078e0e4a474c02b01ae1e02472c123004a01bc03b81ed285254c2470c15107ca14bc29387370e621ce49fa82cd095e50ea46cc66102ba08d4a8448b7874e4b5a440c07100de185a43fc5bb10fe) (ReplayFast.packedGroup 6 0xcec060825314d215ac54a45a383ee26922b5c6dd27c62a0cb0690f3150e13de493825c876f1b7436a83390fae1d9a160c6dd171a2a52129c0c105621b7481f8a9481831b74060903f04a50966235867307ea10ec414934884a7030412c82c10dba2e3419d913b27c658343b3862f252e094c19e935b14f229cc5368a7b14e214143c342c18dba1b54887425981820cec36e825922b60b045c69045060649cc1f68b4e85830cec14ec55724fd096636e82588527183c1f082df2785096619e8259022e40fc5374259a07e29ea129c33d14f903062d182530182299c19c8af70cbe0aec193833d14fe0cec57b890f0dba0aa436a836f0e7a1cfc144829f0baa0fb45788a3d0a3e2b0c56887550de61c3c25388c11e0218843c4425381820aec48786dd0daa07140e4825315e2168c4bd873c84a7030415d833915ee07140e485b306c6299c32f832705822b6c19e8a7f06761b7436a87511192231c445825315c6096457a873d0e7e17541f6926d146656ac55a425990e6243c38495270e5a4e6455a84f715a1094e06082bb038a072448785a30dba1b5439e86070c1201e2060ca670182168a0efc5411f55030614e8af10caa03040e481b505822b6c15886dd0daa077c1818af708f6094c47e875511961de42b584fd0e8215042e18fa084a70a7457882c115b6077c57b82b108f60c0c32a82350182071419e890f05660ad4154840314361d544609029062e19543aa88cb0ef223243ea81b5121229fc15a812305aa0794129825925920a4c03f80a10f1e1e2c3c88d91076e064c0c7891d0aca37a4239947889ef030c57543b78ace118423590b315690a7619e8a7f06760a7c2d1829986060da2060c5a306760cf453f82c115b60ac436e86d503be0c0c57b836705120a7414c829f15e2299c328823508f6030455288fd0eaa23243ea888b04a61a8c35081e50baa19c416a874115d605443e2921a8183077c158833d14fe0cec181836714ce11ec11a8af7053e2bc4328829905120b0456d890f05660ad437286e30dba0aa437086d514362cac0ac8ac30eaa1bcc46488c70faa20f412981e505aa04543fd812325d247b43a0807503522b44060827109ee0edc82b4b2b846a16442d9c6f315850b0619d81cd0582163c2d1caf5022e2b0a2c7c30306d50b0619e8a7f18d62bc40e6833b05520c9c19c8a6715ee195411a82c1156a53240ac858f062d0b065338235067a29fc6358af10caa0ce457b82c1064e0734487833b05660ad415486d50eaa23244608825111642c4814831702b216cc55290d52a76168c5688aeb15c6152cb0a8b2a8b6719cc32a846507e2255434d8fe5070a17542d98ae298d758d415d961898ab238c1958906989f12ac8e890d49833146484e4c178e2e44ea608c0e90ed515362a694048813194c44588250812596434d47f982a603bc3fc45a387ea19cc2d14bb988de0fcc350889b10ae4624803400d8086003251cc0ff07aa28e49198514975f190431c8458875710dc9f58799075521be02483e110dd2eae20e947e96ff03ac1f1941a96db16b482d4b5782aa149a334c4a90dde19a25a8c07323992d3e817852700e605545d74b4d88ca2db25a5c28906dd2cfe347949e966728f4b194a218d1e2882590c15d062e201475c493d927a2c4a58bc1e304012c2e2af8eda95ff52ec5ab4a4b81c601e2524cef71f16157c7c44a3b90062174b1d4a3787ee1a1c22c4693a72606cc0d680e100f109a611a828d04d1144619c8510881b027432a823507e654bc0ae885b10be20943ea90eb081a542c349950e9467011c1118078945b39e40b58f0e944303148ea4a199f360e847d145eb827e17aa50bc15d1da9284e37a902129ed283e33a86730ce22dfa505c19b030a0db24f9c489090a01e24f5c6350c5e010c024845e93cf4c747f449e3833e0daa4efc46f08c62aba4eecee31f5a05d46f0475f95aa2a6c2328aaa8387086c09f81c305f9144618186f7201618c481d875f27421d1c4e789df05b2277493b8743064a08a430980230a21277e36e82b3064a431a4eec9cf27b61fec0a880230e2a07bc48880770af6149a4e7c30326aa0b543fd926883bf1bdc80586310e8e077c181935505aa1fec39f49ad871a216c42c8825107a4ab40be89ac936b15c47d649af80e201dc15349ab9e3645fc7bd49a984924a8c601424984922f2c2358bc6934f3b2c76d86991dc926860b4939283bf40ec19d830306d20dac11281ef0046077c99682d892870ca44a142098c6e18bc104498f98120cf45d54989a7fa4ffc0b4497d80ee01cc2934965a7fe4ff44adc1690ffd252630e8534928708d433094c08b3f167c1e992ce927b0cf458046bda01e215c0ae94910a6618ac35e4939838a07244bd4917922e2d4249ac2b303dd24c627e88c2925707440e7892b12f614842bf86b6925707440e78a4b12f612549db4917922e1c64495903f15fd245e599892b15fe245c0ad8b3e922f245c4988559164124c64958aff208a2d3c282903f0e2e2d2c25586770c220e9c58b882d1092118423585d508f22d32495c9170aae15645998b21124e01945a5492783ee1f6a48bc9172ada2d3a48bd22d1696249c9dc89171615249e38f91b115fe48b45a581f7169a183c2ed8f572492081482d81e324f60b5c585832714a9248637995d6923b159c8718754922f)) (q (ReplayFast.packedGroup 6 0x382a502c0d501ae3dca124ce35049246c42928789069215340e695a7029628122cdc59b1df9339e1a494049457454c5158deb1c8513be25484ee994f329c6734e4782f605e46cd4e458af212624edc9db1d65390609c813f1cb938f634884991b9138ee7708e7702e2377a71ac2492ad9358e34884991ac536b61f48426849336b4a0082489c37067c1b64dad9b5a154470d4e2b82ae149a70dce1b0d2240bcaa88b7c9c3b03340698d8e9c37387470d87390492067c0c48e1e8967525c2594e1d8e2209240cf87670a2238742a08e2a9c6705dc6e14e2b8e2209240cf81890ab21d9c9888d629c3f51ac1b74e1b8492067c38887671c363874288946b1b1138762888dfe9c37092470d902f25c1386e2ac8e1b0a2214ec6b1cf0d1bbe3f9c6b18e769c3706241244da39b463a12691d0f31a4509262a882489c2f07840fe424984921a448178b7d2aa21492001c0031e41383e73e82f11d8938160b581791da934be1fb947284931494388902f12ea092481f8e051a5e14441a487671c2e23fc1f28e0e9c2f0d2429285110a4a1c443b3853f1c2e2caca754dd79bae3df26c4c53f1b4135b66ad89a71ada05ac6c44e178a4a1c443b381a90296149c1f291e91c1f14fca754e058a4a1c44124851106921d9c6ffc53f26211f4e37987d29bfb2d441b84ca781b2329a6fac17102e637426f9d333035137ae0bb8da69bd304cc09f8e988d333adc74886991d59375e79585b91edd33c634c8fc2999333c46644dcf9d463a3c1738e989b9314ec6d04d93a5be377a124c5510a4a09246c983490b1d09266c986910aea149481785111b2a55441a4853b25623efc7d58ee11fce0c2c1244dc19f563b840ba8dde9b7b1ce46d04dbb9e1a3eac0b78ee080d303a40344db780422fda6d8cdc31bc61a646ec4dab9b5639626c9cd931b5b15442924dab9cf61a647394da99d0a3bdc6d1c2eb1dd5364e6c987111b4605442b682c90a4e47a42a249db8266377c4ed8e2c9b4b085c8684da39b261c443a48d989b433f9c7bc86991fed36666c187fa9b2f449c7be4d9587d2128a6c9cd930aa2554429e8691093235c43af8fe69b2715445ab83ed0e220d846c6c0850e79362e07180689b13396434c8e7a9af71f448254d799e0e39cc0b58eda9ae735bc779472d8e5a3c326b8ce771e1a05ac7704d6d934e356c0b58e728c3317fc03c426184c218646b68f629adf39640b58eca9ab73c447794d59a46a105a686c6710ce62ab25d7cbaf1a1a372c0b68ed09a1b05bc6ac4b17a0962c5c16d46319ab63432218c6310c8210c249ac93505b11f5e9e382b90fad24d649a82d49adb099c7924d6b8dd64e8a6b2ca9d05b1358e0bb875e995700f46554d5f87ca539a6aec2b305b51e26038806d0a551cb68b58e4102da365a371c7890dc61cb46d08e3a9ab736646e781771cc535660bd8da4975f3be46d681751d790296052906484c3098430c49e193c22eba6abc21b027e41b26aac21f162d35461a481ac9a9b35446a68e4a9aa3541c0bd81791b2d35368268dac9a870d3c0d84d0d9df639340be8db099f333e46864d418e9254b23afc6910ebe277c2358a9687830f7c1e04d3fa81206c2438c64f0dda21c49ab4d3d9d263dfc1788f2c9a7704e48684a4f8272293a69cc041007e00ec6fe4d25a37a0fb46924cab808232aa686cd0d1c6604d47224d3787be4632699cd331f0a3a841758f3e9a6734cc74a82e71d1534ce17482f11e5d34c617482f11e6134be2ac8e288b9718dc2e54d2b81062f62692c6170c1e08a4ac04cf181b233c2691c68d23a933266648cf09a43036c0668e0e99f304e467c4cc981ba33224edc07d20ca25dc3df828d13b5346e023821f00f1267e237846b133d34569758d1504e5346631b823d28ed326610d8c988b6b035c06d8db2857b0214317863b057a16d266bccd71479345615982dc9a1b04ec09c81311d05292e0218a4a92973b2c6e1894b1ed9342602380789a0f341c7f583cd1fa5341e1eb83c91fbd3406112822b05a9339e6738df3019636a267cc13f026638d267bc04301be01e2678ceed25a23812676c22504560b6a673c0d3019a3632671c3ed0a590c8e32886eb0645226644c869a8c6718cc322842e99af1a24aac4095848202541404cc9819e37d265bc01d025d32ce58b904b05b932b609c81b8995700ec6f54ca7819e03546c54bd9816a1e445ec4ca1831251a25c7c041171d32661ec93ca990b03ac2514c6b8df2407260dc8a125824bba5a7c3df09be052c2964b2b82aa5062411c2ff1045268e4d5893c8f3310dc9f587991345260606b87730f061e443c7940f08c60282162c085058a1b9a4bbc1b9223a02ca1c9d30f072523f608295e6914b53b4054866b27e122463e283ed243520a610f81fc8faf497c014478b95ae327a3c4c6e302f622923c3c341278d1cb60b981751b251b8e6d589768d473f9c6ef84071f99188670584371edd100610982171e2d0936200917f0499170e28289808ad7045c55342c1856215ac54982c127422a3a160c2b105822a242b58a930dba4d6494b8a591502193454a903f14d219d4146823317710b0615882c08ad70ac42b58a948b6707dc7aa456b856215ac54186dd207e29a41298a588ad71b7460d42538cbe08cc1fa867b04a6224442d88c9210a1aec93e42538d8a1ae49cb40c18562) (q (ReplayFast.packedGroup 6 0x351a4ebcbd713ae304a69cc3270a3e34a438a8d2d010a0c0c39e86010bee17543338d3913f232d4657897b22ba124c46490c521d2458c5ca4d399a520c9c28f87151b0e1fec696808506061cf45d8851d226a1c5404283030e7a180430685d51a72354c4bd910713a6484c8ab4d538cce124c0e490c506de0cec0ae90fd1602351e37990fd2336195c48b4d398cce17dc2ea899b162609744bd92b50926232486290e922c62dd25d8c5f70baa2b0c4878a6715d634e44bd92b3154a124c4648667218a43a48b18a7e96f32de44eb8bb09373180430685d512f6441c4eb89b89a73175430089d715c534b66948511064e309c5af82350a221c5404283030e7a17dc68b85d514ae24e41b782ab06760d1418895fd178934a619985110006347465d8af1064e30840ae8b59046a58fc95947258e4a3972693d46b1be5288e5118f0e80070ce40014cf1829606c2653c0431b1532162a08e6c980338b47598ee125b23c324f7c3b3005101364f7804d08d630ba5c4c2e91cb9000e001835f06aa0bb426e8b7d8a7e3a2a592ce851f1d288e73c81771bc128061aa81ac93df11bc02649e1a2e6097c1318e0293b73a44446c2e91ec90eae1e483aa90ff39ac6ea81711db1000e00187ad867214fa3c6c375078e0eb239bc3c921a11c960bb8dc68d9b38cc72c4697a66646040d946939142001c3d54645826606e2320c5110a7d182607f8d268b4f0a3458942b3a4920aca25fc655097d137e328926c886704c421944af81ce34a2239c9e10c810fe61fc95ca83af1a040eb43fd87fa12ba224c67524b910c68dd888c86a71bb496a42298cee21fa09dc0d30e4903f63388a2281eb1c6c592404d98ee1194625401199e23eda001c0030592000c0ab804d00060044021851d11fe144407287391b11004600183610022000c0ab8473002236f40014011800603d4a6e801081eb000c0ab83e90a5e1cdc398801101ea03f40cb84d72b3a3efc6c28d831d4903f61a981b081eb06644ed401186a63b9a001c00302a20044026d4890a5e0fa46d040118b4e000e00193330021000e001804d00223b1434880f51d861a4476280110006182407ac3e9262a14bc0aa843080070044999800300220d5c02680e70a3e147407a8d8914663e3c7df82e71ea503d6001801106ae3b1428f851d0d2223446428deb084610d42aa939303664f9426f820728d2130c829800f089239dc7c78f791c5a3f6c09d8fcc8007004476280fd0c8a147428f8cf71ae23c346d08e771f1e360407a8e410452000c0dc46459d8a03f4304cd7119923c3475087bd0f22012c7f38e771f1e3de47208609005a085c23490d081fb004499986910a3a004498a8555086a321421188d101d61c5428f8ec50356011426f807928d2130c82980fc8c133b849698e2c81fb003c07e8d8c8893010401d8e2081fb081c51982291a7203f47258ef51bee3bbc7818f05027704ec0678a0081fb30046b88ea11cee3e3c6c08002809b03f43a380110a224fec02681550a5e0fa41f2923501524b0ca7583fb0cda192a026c51123f600443488609257e19b43ad86cd0da611248a18e290aaa0fdc21483e5009a4eba224c3e9262a112429785552af9182634891fb0a2254a47628b890863155476f81aa81eb036406d8f70802303d4218801102a20ce46e494890b4f1c5427dcd851b3103d6218801102a2131421383e513de14bc38a80f488630044762869107d210c4a2b8d95093203942aa92e90355130e31d864508bd10c600883e902a213142978715086203d638f815125d2048c07a8d470ff634b46a981350252085c3d682fc886352642184473a9123682008cee50c123b143c684c3002238f4a4481551ac5004621383e50a5e05540a5872d180a3c347f38f8f1ef2377c7708eb308e6085c00844c38c123b145be851f0a3a130c3048ec5084e169c0c88193031613ec34945a789860dbc0d38ff48987182476285a716fa100c21384c307ca50b22d3c6091d8a2df43048da126223b1420184c30a3a4ca428f84fd06ae07241418a3304c236842ea8fe71ef238ec6c986970b4e29ca3c6c6090d2247ec288878c96fb3f9c71d875e8f1b54a46d046099d8a3b943c644fb8e2a3adc39e8609052a13ea3c6c6911dd62df424c84030987329c7708f0d1cee3e3c6ef94250f1a130a775c3e901de1282773c1a909ba06ba762cff503123b12772c5551fe93b7e2aa812b09be53c429744fb809a13ea5c4cb891b413b160cf836e9d870554a448d888cb7377c73b8e2d0cb63aca75ecf8f1d660bac7a9465b8cb622824edcca713b53ade38a86d31ffa13ea4edd59d1e1a276c7bc4eb59eca3a441748f5895bb171456e4b7d81ca2df2320c6410c72116a756c3df07793aae2aa84569d4f136c27081b09d4b03043734ea1995a06e409f8e5a9d2b22843d287bd19593a3617482e71d193a4e1f6872f0a553a2e7c78eb31d0b0ba47df4e839fd24c2c7bd4e7d9d6a3e441748fc09b27364c7164e078d1e5784a394c01819a0364703459797860cf461245958b2e16543208639180139ee76f8e7502d63c2a159d2eb040a0acc16b4d4987ee24fc2144d479a92351c3fd4e73803e02a2190d235064139b67868ddf02da3b82731d1b12b3d34a6694932c9caf022c08281689c9b0c0c1b84e3586920dba6f5c3e90afe4c5206ec0d101ba) (ReplayFast.packedGroup 6 0x574358498f931e3022623c60123e5263e67d8ccd065a311c155870f16f6329425395631376263c6748ea18d060a7ca0641f183e20cc2663d15d0ea2197c48b43238bb60c8a623cc0919f633d419682ab08e6311a662c6f3094e495c84b4c6991824d4a60bcc1710d62b4c2ac8bcf15552d0e601815d1685275e6348ccb172e2cc466286eb13ae1d925a1ccc719e6300c255853310ba12b45a14e7b8c7a10a2130c2610a4934de0a88d368d472ec40a8852c84c309841a486a284c32b6c2888ccd1cf6098429f8dbb06663a845a44ea58e1e0aac4544ea199f612ac6048473243e12b20b5ce651dfa05ac76a4e9ba2e23bca742c6dd266939ee56d8159194a4a3c42e88cb2b1e144467d4759865a19443ac4e3d90ba12b2703c53310ba232c9a947318e620dba6add0eb119a4d4a516ca2d1dc534fe71e8faa934f269c6ad816d1b611b5e69f81ae8d9f1b3c36b873c988f33ec9a988c120520c5c11a8b4884c3149418182608d471a8c93f426184c20d04292851104c20d5c0ca8c469ad30aac9264ceb84c6099c793463d8c6a18f43564cb3810a0b64638c6dd0e7909861308524988f39e47d6426184c214441764261988e0982595cea31f0e0bac7a142618a4a31c413081890326063c38085111656150473c8cb2965714445ab8b2b0a7e0f7c6a44ce39efe3a6c1758f3499673e547c082e91d3931c6130818902aa13f46598ce30ab6092487992b118e252bc23c8e7903bd32ce351855a84c30984623c3e916ad1a8e27e82490ab255c48798c7088e70574604401180223d92130c26108b319042924261996609842ad83630326381c1ef8b5684c332cc2ad845904c221e42138cb306c6064c0aa847319d639ec9868ce3194e36843518c4699d71fec3a5898f1ad10986659855b031211646598363032633ac13085251cf71cbc35a8da119e90986130920f16ad33ae1b1868704c309844be820284c3098471d8a7288b332cc2ad819319d6039c0aa92c307ee11644be87c499d732cc2ad819308a24b0c5958d4899671564124836309fa43cc6389571194e4c32638ccc718e233ac61ac70b179f0e9c6274baf844232ca585ce1d019637e22e5c3e127be28ca284c5cb0a11279e03a806d094114266188509187d262e5858ebe91ab279c78746058c0a180c03c41dd83ba5272426c07f0106363a1c5c0830715120624086812816235209ecfab179e3de208dc13d0235172e28284ff1869022e352808a816f4ef424c40079fea001c05b81c18a222dea05bc007016e0e1c0e09333175e2b6a0e0ce791df23e940a08ed11c2603340e087bd0f224b4c21a855a816f06740038199033e172c3c3855b086a21347d28ef91d3a384c7ca8141019a0bc417481c11e6e3e043de82210f2207f412d80b6909b2b6c67d832f1691172e0cf81991cf23e9477c8e9d1c263e540a080cd03821ef43e0879110a221347ce898f04b602dc4c58435297e51aca6e92170b9653ac1414e799cf22c2673d832f065a2c2273dcb470652301a73ccad9288229826f5c4ff1599364e6c98abe800f59040034dbd8056050a6c9c505156d30060758c008cb74c9c0f743e78cb63ee2003cff514ea364c1f381a5000e03c41b58149045638940298dbb07c604bc15c8af71f5656a46f540c181820b626c9c3e7034a0db21f3cff5000e0f9c0d4855b089a29d2600d47f246a4bf21f3ca750ab60f9c0d38435000e300458ecfed1d66132c7ed465b9d5e0bc47a6408b8d5236f2003c00703323fd2003cff514ea196c045855b033a067c1f3843506d63d741b69251078a3904003408b820a022c0b4878729ba52fc58e89728cb73fd42ad819d086a196c2018e531a9a364a729d4dd14e9196e53a8e530ab610d40ce83e71fda3acc7ed84cb0cb5394e7198a749c97132c34940a581a60292003cf0d1fda38b47598fdb028203340dc84cb000e1f0a4efc75f13bd39067d58f0d02f6377a71ecf0d02f239da622cc450dd136061958a5e809b01346c04bd9819a2f6264cc28d1729050e0a18c989c6703ac9704e21935e4c6a19fc23f067e43ea6fbc0a9083a007ca3b4df3a4d21b7480a4deba1822972140c3e307ba0e0a0fdc1fb050113462688d1e9317372c4c58e12855b0ab464d850509fe32fa6e4c04d19e936fe249848d00f1167e10a859e9a5703346954dbd81d653ca622cc45197536b66b18af49b3318d431e86b29b2b4ccc056947f011e116a531ca63230239ea079c49301e5362e7718de102e239e26c4d2fd0d65360e6dc8e5302ee3ba24efc9df153d312e625809d1691360662984631911358e6a38ac29aa70d040d64d47822e2a5269cc6832bf534b606c80d31b7d34a60a895a0994f0fb41f486b497630f946d64b798cce2de2150c511054214fc6c149b98086012422b4965895241aa28ecfdb268e3d4a150c3332b36147214dc29b054201e228ecbb11372147c28e836306aa0a9451382a312c92ec62888003197626e428e851f06aa0d8c38a8003064e2ec40ac8ee7010a329a5d8d28f10ba232c94e8d1c8827104c3594b7988561aca202d15d0cae10124dcd59b1371275e32f8233225526e619987151a52147c28e83271a5a0214181873d0c022ec469c89b917e630e4657915d222e232a4dcc715010a0c0c39e86010baa0c9c4dc805d13ae18042ea893906de0cec1a28b7902ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c1308cd2816702cc189833182ba33a4402887a8627322c640826182ba5802059cb8512be02cc5db40bf838208ec05f826117f223745fd86eb26922324874831302b62d9a189cbfb17f21544761426191ba0984374831302b62e6a189c6eb046e0cf43dc42618aa2056c9168a0f0aa248b40ad865104920cb40e6858708c2098495b88c91182222c85890290d36176c5cc815d067a0c4a130cb9d0662334205fc1c10476154405f88dd02b648b412e826102b615449168a0f069248b412e8469074e19442c685dd0dd658bc9c593488bbb2dc456b872104ca3f02234cbe10b462d8a130cbdf124e2dba05fc1c1047623741969003171a19bc342868d0e0602fc37486eb05561b2413043318736178414482f71c690986155832d170212ac19e9034817f0cb432880bf0dd61d441558722817f194419680bf04c223043ac87510d72318c0598bb5046e2b5a130c32d216240a48a390d5170508ee130823b19b633845ff8c6f19aa2e9c19683f50b1a4d4c4649381167908ee13083311a2e323c5288c271a3a02ce1d386770e16163425583f519d2216c42c882f21d2211c21f843b12ce22ac26684d30d2a11a42ee947921f255dc3ca823b01650cc613087571912308419683310c9e1ba23e5c85d11964ada198cc21065a322468883a70cee1c2c5208a450e3e12ac1fa90d50e42313c42d885910ba20bc8748847119610ec455833109a645741eb80d1041e04dc96747578eae2f9432889d117e51d5e19684ab02ba4d4c03588c1216214dc315900084c309845ff8ce1065a336c6348c6f0d630fd40ae925484c30704130833b068a1ac46478c27178a08dc18c880519d11ac63ab8be5184219443588d6b18491ac618187d10d624e8a3abc261067635a237dc2ab0e1e1c8a130c2610df6309c6478d1d0ce605741fa966719d11bee37d8be5184230943288d6a8b630cb4155870f0956057486a9041200216c411a86eb16b91bee19682ab0e1e1bec37592b70e47230485888c70956547a37dc32d0dd225bc64646c9895605742d88ce88c9f1bac8d090d4880b162c20242618956098432783030fa1193e3878713039a0214181873d06de17541448c270556323c6858d1d1982162c32786730d3a1bd44204261839a1c4c042858f060649dc90583270fa20dbc39e85232522335c14485d504c22f943588cc71192222caa38c208d631bcc3788be884c31c3c15586b104c219cc34e889b201e1dd48a390971729098665d82611a091ac615589bb18f509862c58cc4838307043c5833f0382098435893a9067e2b6413081c1158a1ac4530865f069e456c17d86eb27462aaa358d24715aa2b643288aab13a22ae2130c33f15562b140e08a8904c21ac4569870b0692456c17d82ab0956435460b885b10b243a494c872311551ac63ab81c084c30cfc0e083491c0e0cfc3588ac50382098456a8ad3155649cc56c86510ce60bec375962f0bb621f484490e90eea227445c87510d3a1becaa4433f83820cfc923833f27420704364878b8ab2339a364c33f131e0cfc364851105f606fc5f346c9867e1ac428882fb037e327c0df8c9d037e05742558c5d07ea14dc6bf962e8d6301940e0433f83821b243c587cb19de1ac44eb81c1199631d49dc8927067e2ea2358cb090f96301c3c58cef0d9207040ae82ab2ae20bec5a18ccb09561c2c63a86b1074e216c42c85b121d2211c455872309991f2e3c586c90382252436e8943064e0cbc58483872b1605645988b4115fa4ee425581f70ab214cc3e58b1e93af15649dc4943838227dc4a4871105f61bac3c586c90ea6230485893b91286275c19fc33f033a4ae24a1c4ab128527de0e086c913ee2d0e2ac8a55869221aa4fbc1c112921c4417d86eb0ea6230485889f70b222fd24fbd0b10b2243545ed49498d924d7c0e0478b83821b243abc71726bd0c4e18995388b2305744a485908d931d5c364878a92870e1c0ac853290db06fc64f46c98eae0bec0df81c10d920d3c6488ca3291e12ac37593492746231c62e88732afe327460189a4898f57bc43684be85c7552417184c68eaf1b240c081c08d9307043648c071d5e2c2466582fb0e0e0574679875717520d4452a85592afe03146778b470b1a19c42ed8235128640046248801230e27da52ac15d18ea1ac433983f510b6217c875950f168d1d5e17d8cf3228e29544018cef10ba48b42ac86b08d930704757875706a22c2417d8b430ca21bac3a888c9118e43a443986c917ea12ac9d18bdb2afe0974aa98c03a3825522364c65105f61bac2c8c751118242c40ae85350a6618ac36485908eaf3abc17d86eb03821d5c196834917ea300c5b4865126924e8c4648bdb21d255fc75b475785f61bac3ab8bf518062da4328875113b223245ed90e90ab23b0e9168eb7abde09723abcb4305f61bac3288751118242c43ab4eaf838209849394b9790da1a6a224c8010d0a11223abc2ab02ba1d5c2c88b970c564eea3abc2370ead381e2888c048383070456d4c478dba1cfa14cc5b10a6d07060e0902703820e1c13081c1199a311c0ac84ab169233ec1a08333245e0a6429982fb10ba1bac4658764988f05642558cfb16920cbc7038cf495af0fd483f90d4853349a46238303053207749aa46b199961ac463a498f9922144456b47298ca61ca20e0c1c1131d08a61d3822899d3) (ReplayFast.packedGroup 6 0x258422a9477090e121430b40bda9a60ed42e985cf08be115436d80bd28b20e0c97f83670602436225cc681266645146ca44898b1a19e445f446d925a1ba21dfc027077d10fe0e082c7087e11a62a8927a887f0b1c92d843f058e07046708c8f08d243546478bc507ea216c52b82b1039a0d04917833303b20db431b863f10462d7c180850b144e2b1c68586030d5911a66478ce107ea435442d88251a3a2f1433d8a57056207341a0922f066607641b682310c6e1924122824310460ae45af8c11054e11b4014908f01e2342c9498c58887f0b1c92d82c7038207341a08333070e07642c7815905ee11a46378ba1167a0fd4921843e88d312ac299885910ba21cc465848909722c042348bc2897310fc5ae94e1165d12265938c8d08d31bac3b2443f87ea197c3b2843f0d76216c842443f8eca1ae450a4411891e199c217440d83ee3cf20f8c67703e10cc63448282858f021c3c5806a83af08cc3618bf080d7075c043806b03820cc41638bfe8663153c0e691ca858f2f5c5f984ab0a220b1c2888c250a0246ac18accc31825075e043878b010e01ac0eb81c085eb42c481488b483af4e8417a81d70a22045c37441d78a9e07348e58511022e2d740eb8c5685eb153c0e691cb0a220bd461c8b2f015e027419483391ba10bd63c491e2810f01ac0e08a25010e01ac0e082f517ca30845ff8bf307ea455c42d8859107a211c18a8c2513622f541c283a704ba02143b085f117ae48446094315904a512c9c78bd7064e0c54609912f00ce0e140f284c116250c566168b1285eb021c03581c105ea2f946128bff17e6129c8428859107a21cc4d883850a021c1c45e93570baa46f4609431387ea0fcc5e342f5a8962f945eb8bff17e611948ab885b104a20bc4aa89d50dfe0e1460983a7117646f2043c06b038228940358511010e0b1e9d08c44810f08ec9ac8087022e326c5978c3909562d32135c5df10e1075e194840c810f19cc66f8b5d02ba0fd44698ce880d707040438c1500d6309c04381c1182a075a11ecefd1ba205b476a41d780d6021c0e081d704d613420fdc23d03f509ae0e694ef0a8603142a785830a460d1436b4119810a046211ccddf1f5605f473b41d783ae01ac26841d78382021c035854f0472075c244847f0a86447c5e28d17046e1c340fb826b13e23d4a135c57f0a4609ac1638123004600741028ec71dd205b40558db8858f36ec3968327257e52d417a426ba64e38cc97282051b05075e0e0808700d6073411c8bc5046e0aac2a785850a86075c2c385210b2a26e4135831311fe28d41638315045a17541b88327228e200487491631a2d0c5636780850e7a4ccc36e831519da08947128a01139d0c561b889a7064e2c8466c42c7858e115a189c0bd29760b1e01c81aa84d70cf42a785870a4226e40ac850710f62fdc40091b9139652ec3f0866f0162066c47f8b4b04d508e634387132ab2153c0e68239091211fc24288ff0a86160c1638a528473153c0e686870e2655642c285870a86148411c88ff146a0b1e2ff8d8c80d707040438c1500d50a6608b8c3083af1a042a782390cce121c4dc89ed267e56fa059c6eb0e4d01ae043806b0382121c2a781cd260e150c0eb94c7228a48a4999891e80d702cc6108cdb065a0574255806b05560c5c11a8b58823323fc39f40b38382021c2a781cd01662ffc5f9829929de2dd41c4847f086a100c37986510ea2231c41e88c911161f5433a84a7133226542c384fd097212f408c8b1304660a3425f85a10d4208541e9926308ed0a661c48bd717e61bcc3288751118242c414c961102b253da14ccbf30de619443a888c90faa2f5c5ba955f162502ce19680b319361d644609029228e2e84b0887e5167902ce05994ef2c22056414c870f05560cb495288c1205240043148235198a2cba14cc32d18722c6c3ac82352c7d02ce0598b950de61bec3ac40b3846e0cf405942618de61bac5f740b3865a12ac0ae806b0629021e0e080b3174a02cc0e08261010e33846478c2719d2057442f90eb2c320c9c4fe900083e30e9c2c684ab210a1c8456b885b016208c487481f1050d021e0438bff17ca435442e88cb10b6586418983270c9e3092043c15d065a586414f96352c4e0d141818301058e021414c833118862cf466782ab082208d4043433182ba12ac2d88c2f164e38f4a7a42998d06198ca6792f1174634e4021860484c309846138261178a33841988c8e84c30704059826105322ffc5f28c2521aa1bac42e88cb080b1d945894299865a057421f8ba118de337c33d83f50dd61014667829923ca11a462142998d8a1afc363829888d31bac247922919aa163484d865f167910fe2d88c8d0dd61bec2c98b2684c30704059826117fe2f9486a885b10ba232c189c31307130cbc589431393364574609912f00ce205c589838503ca13045eb4261865a0984637815d055600dc64d426184c20cb40ae8ce9208221742569147160109865c3815d10f60574196880321d62174466892118cd08ee646811718cd02fe03c8a27120902ce0e0823b0aa202fc0598bfd17c6307c33984ab07ea09845b9835107124c7c381871104ba308c1d3962f10fa220c42b8831109614dc21f84d302b202c409281b284c3154491684f6816702cc6438cd919d2217c875957b02b62ef2059c15b0aa2237491680b319ba)) (q (ReplayFast.packedGroup 6 0x199c9d343ad86ea0eb21fccbf318ce05741fa86732a1e2cba149c029096225cc31b83f905262c124bbc9670b0d25be37586f3197d23f63a788fd24b11976328865d153d259e2ae854b0179154e2a986e892bf0ccc4c249558666163a014d3c700512526611832916b5250ea76823c924f0cbc1968b0e85c71bac9a488c710e619c42ed82e3134924862ae80bd133a0b1a48fc6712bd509869a982612691242e6b694ed14550986196826091fb4d2437986eb157d21464288dd291cb1b54623420590520812240c4810d690ab62ae82ac91a705b496f409b81362c2a3b1c0750ec507ee34481fa917b00c462d48ab80762602449c653177122460a0890a8faf01cc47247ad819a25da2cfc02f0b3d10c61f484308f3307345c546fd8dfa34923b1c0771121196632c89ac8db303c41f48a5a89c7053427142a18a320a82364c4cb0f311aee2ae854b058d1a8e031805d094519be00b805f0245174e07485d3015d142e04c80850eba14fc04c850b1b75193e9d0853e8a17142ca3580991c3518e629280068a170264042875d0a7e026472044e381ce50a204cc09903431b6431c8b0d034113569758d5d03f91176178917a81330ce429f8099031e0d8420bc3571d150b0e0118122816f4cc4987845c8133026419c910c81331eb405b809909c639b499992e90351079e375850a816f0ce429f83550676105c27182c305920ccc19c8327016e193c9998e350d92079c53a80eb0fae279ca1441e7810a34a40f384d51a6e35242ad464f813239b205bc3550676105c04c84e305860b24337833306720c9c0428667016e39b44558d890d0606943648a7501d602a400f82051d79105e04c84e3067215040e58e6c816f054465384d50a59026627182c90cde0ccc19c819d0c9e1aec08281690132155c19f9327082e15640cf8e350a7e43cc3a481050ec61a8c53a80f1016e4c2410092f68dff1bfc7df464f89c60ccc0ce82c3059219bc19c86bb221a193a425c2a31b7d193e29f864e9083373c17488408c9f067c1b78e1f0c9e109c69488bc8c9f04143b18169013202140f380b72bce19aca43804b1e1a387432747638cce05a4af386a529ad1aee0cc819f09c60b2419c85411d15193e6ef8f8f1fda36f47fb44178aae1d2404294bf230253744258763082e224a271c7ad11a64ccc0428d711b0a067c0cc918129ba387c06482bb1126131427184d51fce3f6c7168e771d661aec327489391260cfa209c7490cfe104a469c7ad2b391fa69758d5d240d104e33384130c9519be19c853f0cde0b243f4923500da01bc3239333010a0b3c46988fd0352040c276812e91fb0d140d28e171d79234e0cf8e1e8cdf0ce429f866e917f0214742466f9ae218dc31f86470fd2300491a94e3066619bc9fd88bd94ea2dea45dc4ed1c4922d6152863f0c6e289c30286ad07c6573a3fbcdbf0e511fa63d687e88cdf0d2431f86470c6e0214a2d819d1a824c9c38b82470cde0dba3f4c7e91cd9079e26a81e68fd3567431f86470c6e0ccc47e43ef87de357412342978fee1fa414b4893850a29d205bc0f10896224c05b48ab8cfe199c60094e30d6505c61748d9f1d0205c471c489d81da0a9a401c0ef209d1f864c58edc82d705ac40187e11c9d220e1f1849a90f7108424c486d8dd23254436487188421722433c6b30c2b1ad433e8614906f000c124423d906e08f23ebc44b180100a63eb81670051214673481771dfd083e1078b8e9097044ca99429b8d060a6c991476d81ca1db2420c2f11e6520de41b96251d7d20de0b7817b1b4d20c635a86b307c219f41de482581b650da40bc83706391c9640b946b0e4a3bda40bd16f1ded2016a32859a8e471c8c67148039c0a05cc75f47fda8d6166e2cd8e471b6605f472747e59f4637640ba8eda8fc305bc72147d1830639f23dcd2c31c751d9673b8ee102e63eaa236ce8308d91d2e3a58f728b4f169c5ba475981f635c23abc9e11eca3cac1338e0a8e3b1c747c6474b9ede382c7b687991d95081610281fc8e5318dc8a04205920a0812364c6c91182402460447239a7a0ba41738e888e4317145f6471d9d620bac7a846ff9a623a3474b46fb9cea05f46ee46bf8d7e3b32367cf811d9a05d46e246c985f64adc67d4695842e1a52363c9b913de115a2e7cdcb0b9e3b42361cf811cb605cc76646bf9cfe0bac763466d8cda52fa35dc3d507923f5235cd1cf054d172e2e585c511011a561058e508c330814101801f00de031a027c851009d08ee11d8be48bfb17f430c466fa5c609f2327c4370d25190e11090708c53157c51c404d809a372230ec61d02de05e471f461d9d7605cc72443b5876a3a722a9c5531971180e79b8f9504ce384a2ffd3c7264d17861ee84a08bbb3b4c73081711b99174e0748d588b9f05c472f45b19cba3b3c0b88dc68b430f74a2b45958ab63eb229bc46b2c7114ce34287170e51142e2ed93490ffa137a27bc46b0b85134e2948c651166187443344c78baa0e8c365825c84d3308c5ad86e9178209a468944c199322cba22dc46f013a3f8ca3f8dda86cf063c1b3443f9d3a3e041dac2eb1e6d0cd619a82c6870332ec6298a131a090d9e0c5845a8203176c26340bd83820b1c21f83410a9e0734a698333057248bc12282430052163c32486430c7e18dc158838724b61d2c1bb80bd0e3a260c080837d0702) (ReplayFast.packedGroup 6 0x1bcc8ab885d119657d22e7c54b0aae2c1a256d03b122d0c5e18b85cf18810a6618b829918810c5e3a683170aba12b405e8a98895b15440e68a55187a092433643179532173c62085d90bfe2f2458a82e1865a410411a84ad062e217417045ff8b9e150454c8c41070e0d0419982b124b617fc5bb8b15065e3ea40ce83770c05176654c815902ba0e1c5e445cf98860a662888c3f248e0a645e44491813200020ebcac7144e1aca052c06503ae0294288854e83af029428881d705e7299408b8a5c83af1c342c680a52742144411a81d7045219e40fb833d26b2124433082f307e618b2179c77b0fe643ac1a482f2892307dc54f8aa12aa6422c44441d7a48e14448d181d70922468c0ad93592742144454f8aa11536092428285db1fe2330c30741d7814a19848d18347046a4e840eb85d90b9e12ac0ad8ac48bb319dc3388aaf0a9a2b522e7c58d1189075e1f991a30b1a4e8428881d70dd22b34338920083af0fcc8d193a103ae2b2c33885db288e11bc44c41d7a74218442ec878b155d02969d092470a222a4412e8a8f14b2195454280a5180a25ac235878b15050296923825d0a222a4454286ef27422a3c0428a590caa176c33891bb150212a41f981d70452221c8d980a50921075e0fb81d68a9f2b9c08b8aba85c7162c2ef87e2845329fc0efc2e3045229ccacd8a712aa229b4387834903bd0b8e2a78a7a84530b8c1148a7085c713145358a7f0aa20d2493f8a55263e0b8c53d4229ab3629fa0efc3f514e24d6c8ad871114f2092423581df14fa1bdc879873b14ee175411441df8ca24e8a000c9432586064c0c4819512aa1a440ef836500024e842a08f951eb63b4470985cf07160b341088f188003250c0ef83652586064c0c48195129205d40be8ecb1db237c47218001059a3b024a4c1891b4e0d940c9819502e6363c6ea8dc31b3600041668db483bf250c96181950312063c9d081df1292371c0ba8ece929325544a48dd505d2367a4a4c1750a823b82493c9271291077e9d0895503bd275697588d89287250c4aac5510d764ea44b349438a16163c181819f12860dc22c7c58f0a1524b687981a524591df6339877c9223021438a830324d21cf428f897a91fb145c28d8a2691f315b401b48a78d6a50841b84805822a257a3a3ca7f067a2a52242c0370a4614842bc8a270d6e1ce41b78341006e15b42bc85190a42148c51386b70e720dc4193836f067652543a689210909174e0628159067606ba29cc5d3178501ae38a84b1130500de01b806b0aa2295429c866dab3615442c3815b0f16057c1a486d70d3e517465b8d50814b2a3c5428a9104ba3f5c5414081890e44a2035c8a700d620146d6406b806e14e43a3855d010a01ac2a88587245a51fc04082c72ca61c644c8919302be0b3c5158507032e2552040c337107d01ae01b93a1114e00dc29c86bb0aba01ac2c3947f0672020437192e903563144279408199860ce42ae806b252e1aec2c39327122219b41a294a30102029464b92e907ba418416e466d8cda54046fe92e4914f409c01b48058a2200da3b6d03b0ed919b60b5866d0b351db64b992bc8be320140b545d3972a045c5ba4037852615bc01b8a55052600dc2f8815b0ade48b42ae956d0692566c2a682c70eda0394a2e95a7003a174c097476d8aba0b1c2b786d70362174e03a80730292185c1b58491064e24b45488a7b067a174a34fc09128b917c62b7927a8ba72bcc5489563157d15ae2b58a828a9f29bc08b8a6885c729f453c8a7105c629da248cacd0be22ada245cad1156a23e4575448595a22b0cab18a94814b13cc3b681b081030d14242854f2ba604ac599405786b20d7c18e4037806e2bdc01b82930ade11842a1840308fe1244245848f084215742e98f0f1fde37840a080d3014a015c6bb865f0f7e23f488a88c1014242c404085348ba723fc3a185d515862ad457891570ce6194442d88a711160c9c9c2869e82cf0ccc1b64037806e059c2ae80bd251613420d0c1a10ba5104e0d08412917f068445f49cf83424f22162c1a10589022e0d0808a9397068460049bb834236224dcc1a126690af60d082bc914b06844524095834202524d8c1a1139d26b60d094f29233068448c47fb83421fea4d2c1a129c526760d090b684f7068413d40938342024a168c1a105a126660d0935c930706844c14271834209c2089c1a102250b3e0d082ce932b06849fa41078342041a4c7c1a126051b9e0d093388c97068497e43f98342192a130c1a10dcd059e1498543091e11fc2ae80bd2516059a01bc2930a8610642b7898f091e11fc230855d017a0214945823b188a19cc328803704c22324460888b216240a434d85d50bbe0fe4aa69561182500de65f8c25065a05741558036931f10844c741198e2a04624c7cf0f1bc205ec1998fac92ef208c1534955a63213ca3c3c2ff06022b1a2a7c2ff060227ca149c2930a9d17c608b8a868a9f25dc57b85f112ee2b0c2c38a950de6153c55a915710ba232c2c98a668be325dc57b858712ee150c56186f3095225544c7854b2c4e47d42a78ab522ae216441e885b21d22bd456888f913620214199838715d60e142f8878712e5263e578854f0ca24e5c55a4955868225524c5c9d1156911e62ea847892ef25dc149c5510b0d059e1a08387010a0ccc093906302ca17fc0b382929303))) (q (q (ReplayFast.packedGroup 6 0xfc77983c78b0e3a44174863d1ec900fe1c88f6f008200e4103813f08ee370c8b8802b01a600fc39b8f72807f01dc030806f00e6081c01c8f6f007e0e4476584771b8645c41e38e0b0916514c7bd43c781a600ac09f848b09023dcc24d83c7086a4c047be4481879222aa1e3c0410916126c251843512f64b4c3ca87830b320f1c7ba95a11ed911de01f806f015d0e461c88f7b033e276c01c43918b0e00e417b819721c23bca01fc03f1ef104a61ab8f60807f3dbc0208039040e00fc6e1802b07223bcc2c38e91026a04a47b98a0507921dcc23b87911d964fac70582e903223d92094c03907223bcc2c38e91026a00fc6e1802b1ede10647b684771d9603fc09480cb03aa382a094c3c70082081c24587850f564f840948f75098a25f223bc1891ef50e4601f8dc30056100c7b780410072081c039813f01a60e447b984191eda0f1c09d8ecb25ca39643668d3a87233dbc02083c9027616a476587910722503c216c6e71c150e463738620807f100c7b7803905ee10842128f731eda0e44779813f01b600fc3108f7b034e068c75a43919ede00e42c38e91026a08bc01f81d501b908be31081d583263dea01fc041079e00c41038773103225640398077091650e423b88bd18fd00e6039806f00ee3d640028227045e3cac78b8f7d03aa1a0c7798039085a12047b985231ede00fc2018f79084a3db46cb83750722205440687cf10324cac9f3825b086a38a4310403f9ee608bc21682271e2e01bc03b8073000a3cac103806f25c23b2c35b80db005e00fc3b9879127d61212291c03900de02bc7ac8227045e00e47bc8f7d0a46109489345239eb208bc01c842d044e3c5c017806f00ee01cc0028f2b007e1a0c77984811ee6036c10385230efe1f249ec45238266050409c8e911eea501c72c4481807201dc245848110e23de2240cf5900722eac03b848b0d063bcc24088af1ef1120621a8227045e365c7b6842d1e2e00bc037807700e60014795803f1efa081c2458691226a4b8429192bf1d96382c96987951016206c3c193e70bde04cc0a08f6f0e3e3a445a78f74885b3df424583d707a60f347b98f6d1ede2dfc4688379090100e67ac86831de6089c78b802f00de01dc03980051e5600fc1178f7d1b8600e43a28f7b034a067c0d38e911d96382c45383d707b20f4c1e68f731eea3db47b784d90859229e069820700de01dc2458773286204ec3c88f730806503c21a849a911f370c77986cd02f620061648f608e8b3bcc35bc13302721d1474840398d063bcc6e182271e2e00bc037807700e6001479581d5045e081c7b280391c161adc74887cd83463dea3a2d2e91cb11cbe76586e7833a3dea35bcf6500de01dc039800503f30bc4795403981a63cac01f8f7d00fa099c9f687950f9a07e417885b71bae3a4401c8f75028258da341c5871d2201bc03b8073000a3cac178888e8c7b06547bd46278b0e3a44039807701de182e51982eb1e55161e0c78f7a8adf0fac519448b89163de2291c0d3019a12146e1448b8916182a24bc2c72be602f2245c48b1d22011427e8497006d122e7bc848b1ee615bc7bd448b8b0e148c2458f790cde00da2c3c5871ef1148e2458ef301b604cc2ae8e590a461b34306c94f0375148e7bc85230c173dd42c3c56d1ef5148e72c848b1de6036c7bc84fd07aa4ccc01b8e0b00923dbc3108e4a8a43044ca9944978ae23dea245cf7b0ae23de2242d2bf1c150b3e04282ce885b111490b441187a63df21cfc3d507920f3c7ba8f6f1eda114c26c9216873b4ccc70542c1935a198c1ce429581ee4bec9464293924637b20e3c6750bb62e5caf740e98d0e428c1fc909f1c2d0206355858880d3146438a806922661b4c216874301021ad424a849711fd0206040851900d21d0c115871522661b4c2168307006e2b1c4b540818a3201a43a183650a3201a435a8577073d01a62a580690c1618342fb8519038e02042c38745158d01a628c854b0cc1006e24780e90c1a182c00d85191832152c33081c6803755c400d80e90c161834300848f1302512c6c389210526148c39787330e7210a448781c700d217a43418411045253ac14a86e70552229c8b3832706760b04b28880121d2122a149c48f121e071c14944298cce1a044d29134873f1984495401ba89610a4242892b01d21804313944b091e10a4ab884850ae2157400d88ad0cc2508c05e866f0092010c475839f11cd12162478292885303a4300862728961464397857b0ada430c4908411a8962bdc487848485270a4c2c4439f91da379425b8e2681d303a44959623091e18f435b841100be01840318c2a81d3588c247863d0d6e10442c485230a4203a40308c2a81d3588c24786b70b12148431e84110cce10a40748a35044a51d41cf802123051ade8f9848f2c46146429185210ada15ec35b8303008619bc65983550dad25ae3a183650b1125961508bea809f013c004494f8f7e1e744a74949a096076c838956692870c2c5c948ab80fa00ec069802b1156448a462c2630f5911d61f6847500f1226670182eb1bdd22262a08fe6910f4aa467947f38a320922316c6f30c591f8e01b85828def087c4ea41bf85f606fc2ff4661808a45d2316c3f512c9183e2ab81c08c07092493945ff994a1766acd81c080cf07b403345cf8a96155c2aa8c770b9e0bec2888cfb194a) (ReplayFast.packedGroup 6 0x13140058ecb1ef60664748819f00e63bcc7ba8141007203340dc87bd1d6a1e9416488a11cb1013e0058ecb00e63bcc7bc804f1ee651946e1807d1eea050401c8bd900163b2c7bd819f1eca00e40588009091610d42ad8d2303be43cc13382031e55013e0398ef31eea00e4066848b0abe0f5444884c5038100e60058ecb00723a440cc8f7a807301cc779800b1d96122c01c8f59009e3dd4a008e5902f23d847bd83030131013e0058ecb00e63bcc7bc80391eb2223ca328f7302660334245855f00770f5419f84c5009d00e60058ecb05ee049401c8eb4801702c40398ef30012122c0ac80dd04b6027c09a8e9103560214005816f03f23d847ac809905d63cac0fe820300461c4c9ed873e801704d474880731de604cc066800b0f665182005c073026a3a447798133019a06e406e81351d2203fc0418163046e01cc779813302060cec04f80cd00761ef43df87c10f861e443d287c90fea02d4304867b0e1e12ac155813b0e1e19ec7ac87f1059a002c0178f16827701cc779813304b600246a582eb1e56421c0fe92eb0fbe074c78b8401115207a437682fc826b04d4081c09f02b202c40398d4f035e06a409d88bb0206075209dc07306dd027e0ac80731de6033472c8d73013e04a63ce87bf1959027e72c80731de604e40ac8d731a5601cc7798e5902b235cc0668cad01ba19ec21a8e5900e63bcc99281591ae604a474880f9010602c46a587bd0f7e1ec488a8163095204ec19d81af03e618847b993ef268a2eac8428dc310b6218ca82809e83e7122c275855b242e24b41e09344827704a474881351ec904a672c807302b235cc4a78e5900e63bcc0ac8d73019a32b2005c4c5086a07cc0fa878500160f141d2837307763dba06ec15900e63bcc06689970f221ef406e80731de6265c3ca87a902763a4430484c501fe04cc0ac80b1035604a43c887bd019a00ec2458d4f045e3d647378f6105a63c5c200802f0f060f1415f833f013224640428200857f01cc77989970f221ef409d8e9102664cda117c0731de6265c09d8e9102661e443de80cd03f206e2100c0731de63dd49f08f6f0abe3dcc2e3947c83f301cc779816f100104ee974813a83ab0afcafc84e5010a098209dc0731de6265c3c887bd02b2033406e41298162518c0944135834a3dea094cf2b00e63bcc4cb80cd025208a40b78f6105923d6417592e91d2104a63c887bd02b201cc77980dd9cb235cc65640a182b201cc7798d6f02de0b4c7b040738b0e3a447bd81951eca07e405084c50b0e3a447bd81891d9603fc0ca81931c1600f4004804700e6037401381d303f6076c5108f17078600bc7b784cb1eea04a42d240dd808e00242d2807304b602842c38e911ef6062476581931c16065401e8009078a04d47ba84cb1ede0f741f083db1ee63df47b680dd006236443ca947128f23d6410a86431e2e346414141359ef6064c00481891d96382c1f483e507be3dcc7b68f6f06ea50ac1d5412981060fa41f28f731eda4fac1ba91be80e701cc7ba8155008e3dec0c98e0b03123b2c00482030b6e07242d287c507d20f947b78f731eda0dd41d540739ef6062476581931c16020c2c38e91032a3d9400481290f6a0ba47ac81fd003e07241b08f61015201cc4a14129814213142c38e9109963dbc0948f7d1ef6064c004813b07ba3dcc06e81348277011c2d2412987c21c842e283be81433dec0c48ecb0326382c04185871d2203fc0ca8f6502523dd423887ab0f2e02847b980dd27d64fb46c880b51ede3cac12d843515ba3dec0c48ecb0b0e3a4407f81291eea11c43d587970326382c0508f7301ba06547b2808327da3cac6c8825b1efa04d695d92eb1e2d02862c38e911ef6062476580ff02523dd423887ab103a064c7058083007a002405083c507d60f8c1ee8f6d1ede00c41ba83ad001616dc6eb81d3040102867bd80ef0b0e3a440ca8f650012071405041298b0e3a447bd8189032a3d940c9800902aa04a409a80ef014104d67bd8189032604a400481350092169209acf7b03263dcc06e85871d2206240ca8f651c16122c6a78f6f0e9608bc1e486931cb20ba44708f5882530fa41f283df0e95028668481f880e705d46e1400980120e44765403f82f231e201cc19f1ef5002623b8073078e00242108f78801304a4705804b007204fc03983c702b200fc103806f09163dcc09d81c1098a04d40548f791ade007421280a127b6002209dcf730916157c7bd8f7509b225f2004c8531eea3d9c0044135898a03346a2848482534ccc03940a1884210947b988251ed901ce1e3840302b200e46e180731de63a6c09f946710c501ce0ea8dc300fe00ac1e384030072081c0258e0b019604ec77985871d2204d403987830f1e0ba40508f6502ea04a2039c5871d2201cc037807705be3dcc1eb860b1ef90b7e16f8f6d08323de216fc627082104ee705804b1b860f1c201803f0072081c039806f091604fc4698d77027610d42338f730bc2199c48282df1eda0f4c1e88f7d1eea25747bd43c7807e00e403780770916120470583c7079e126c2228f7a879f3bcc09f8159040e01bc7b983cf015e3bcc6e18e9b1155121674884eb1ef50f3e1e7941d1ed9120601c82f709023bcc2c381911d69120601f848b0f763dcc95f8dc3040e3dec0d18e91073e50c223bcef3078f0f1c01c403f8072)) (q (ReplayFast.packedGroup 6 0x24170c07307260e6c52342478446017400a80a91456088c02e8015015239b417083550672005c9ed834100e6088c02e80150032010c0228063069206ac1a289670882091c25086a312a2112c20f83f885c3088c02e8015015208f2136c15d05c108be2ba857b1fe901ce03981cd078d01ce1178a11078e005c00a83cf00e60d5c19989a080e70f1c1178047008609b41b2835b04fa01cc191c9e112d109b6191826d079e088c1ff834108020cb41d54401894a2634330919112f10ffe191822307fa0cbc117894087fb0114023872284db0f3c11183c70646012442183fd030e09b41ff832f1f590ffe023892f0b6624521fec223045e0c8c1c383fd065a266a1fec3cf06060ff418183db045e0c8c3a68541115a16521fec047008a10fa1edc7150fda19bc37282d8879f0f1c0c483cf04460e1c117832313360cb450b43cf879e0c8c3a6853e879f0f1c1b08047008a3af21e3c3cf04460f1c02e805f00c2018c4c483330682163ca6943d38092010c50e43cf878e088c02f805d00c2018c4aa94d3068226221e3c22306461d3402280430356255400a805d078e02ac64243c7915a088c022804303562554285822f06461d342ad853f0e2a36ec1509268845f55c45d28a55112a0c8c111850b0132155c0c4822f0f160f1c1e7828704ba25e43ed8970879f088c0238045065a0aac0ae8e0f24990efe33f83f886474e8419183bf14ae0f1e9dc8223070e15440c4850a86470c8c28883bfaae2295a191c017002a05a49d083c7077e258c4c982230ffe4e4c0e68099000222b44e6833d0646295a1e3c34914ad0efe1a2826c875b01240238045073b3a3c7a484cb1e9d0d3602480451fde1f1c7ee42bf8b0601741ce82bf0eb627ac2184347869a0d1a1d5c047008a3a7c1d2cf3b073f0bac7c142bf80be018c2b982be873b01740318c6126e2512c4f5849c87370a344a04393868a25a21c8c0490086317ca39434798be08244ce432384da258c0248047112a513c5188a09074e103216fc043011201240228a8d1d510b4e7db84371f650afe4b6852a850f09740fb894684ff010c0448049008e3d2421b8f4a84f31bac9a488cb0ef209e44ff81e7137909e62828537118626fa136c04700865752128c9251f9d088e1118907014a243a111c90f0692225447b822311f608bc11481f70cfe456ca27900311de240402f804700c623c429685051e9d08be33f88950086018414f834723a9088e1118901112a23dc338874d008e010c11788df068e1a3413e828711b60a2411f8c55064508be1118901112a23dc2ed80610d22018c30b804703ee3d5a111c691112a23dc02e804700c608544789045045207dc11188e327821a2c47384a108d63d2a111c89511ee411411481f7008e0cf41a48f42842b1fcc93942018ce659220fcc7172b81077e3358c6a81d307e4074962b02964a7ca44871b0d0e556494f83ed2146088c074962b029601e42fb873303be52ec241800d20264cf426183fd07fe07a2074d29f214603a4a4481df0e720a84372905b05ad03a626b86d30d0e03a422a92870c6a0802074ce710da64a7c07493b10d4e08068d390a881d31b7c369929f21461a1ca9588f507ee19ac22f83f904f203a20fcd29f07da428c111871b0d0e556428d89f315fd07d61cd8ae683e70574aff41e9810a2a7413041df877248820eac32d299a4d2a0bcc2350656356c18841778cd64f0a0b1c2ab067a08dc33a96010bb657bc0fb815926822214092877b04da06ca09dd2331bd504d63cb8d90820719cc1f884650879037e2b888f881bb109425740b19db63e8c3f2816f25863c1a050c511037d027e1ef856d0ba1026e1c9811c811325146c7809f013637e40448e11008a37bc05082c91bce03dc0bb8c788143022470880451bde027c6fc8d8f008e380c70a817b05e238641ac8009049e236a04fcd8f01123844023809f1bce0b341648dfb1c2a09441b2835b001209f44f08914813f0224708804706c20d941ad8e15001209f40be89e111bd022602380451131016646886810b91013e9fd82a1205d00e62ae83750062010410a8059103e202482e846f08c6167ca08871f098a1492005c5c108a24c4a004c00b1c161cbc0058e0b01123dcc0398ef3013e370c069804f222a00247ba80391d2204cc24580ff02da218c20187bb1ede30349f04089813e013c88a80091eea00e4748800b1c1601cc779848b01123b2c4a58629098a132c7bd93d51edd0226005842c809f002c705804f01121efc0048f7500e63bcc01c8e9102663de47188f7301b650d2027c7bf00e63bcc0058e0b1b86034c02786e71d35013e0398ef300721914748400980e63bcc01c8e910266002c7058f7b033a02c43df80091b863a6c83240098016382c0398ef3009e3dcc7bd81a700723a440ce8ecb026602c475a81571eca0bc479587bf073e036c01e800901be33dc50683e51efa3db4018877f042a3c5c05081b88163002c70580731ef6069c2458d4f01621fec26d87310a4902c63ce800b1c1601cc7798f7b033a3b2c13f8e58813f002c1ce404f80723a440058e0b001200340ab8f59111a002c70581a71ef500e600587cd1c15002e0058ecb009e01cc77994011cb200e4066809f098a3dec0cc8e951d21027e0278f790916116203ecc0d1141013e0058ecb1ef6067c039836d009e) (q (ReplayFast.packedGroup 6 0x75e0eb8c39098a092434883fd18721e2c61483db03ae1a442ff849908d622221edc1d71872131412486910a221e2c61483db07fb073433643db8bfe126423585091fc5075e61993a1187230cc5d28c3303ae55c461c41d78bfe30cc61c83490a76513c29283da806700cc33e80bf00de075a019c67d092a00ca1edc5091fd90f4e0e6959b049200da074c72905c22d1200ac3d30a3213f400a83db07fa100457a8af115ee19444618aeb01d2262a200c54909f10ff628d8517008e00540e6834102cd0f6e8138015802a4dbc1ed40e98a8e03a21dcc51b0a2e011c2a38487226a0ee49d94015802a594c1edc5191b59005600a85192b362bd200ac3d3002a045c547401587a614641ed81170dde13f40428a9304ba1c142ed91bb14b22a043938655243222e454590e911161bf48fd9537097e357c2b68a8304521a3c00a43db89fa0f6c461825c87b71464498854e87a7146427e8abf15861524b298abd014a2b0491688c315750ee6023962c81d30ee407440d59a5a3bc406a8dae879f1bac26941e982824aaa008c01103d1037e00880de878f004423a43ad802223e21d5c0110fc50e4e00888d687230044488406b802201aa14dc01105350d3600887868697004447e41d78022075a01bc011006d00a60088028868f004436c41198022046219bc01111690c8e00887f685e3004442542e180221fe216fc0110c710b4e00885fc857f00442d240bf802202fa149c0110c09001e0088006850f00446df427f8022359213cc011125509460088938849b00441a54247802227a2061c011018508fe0088952824f0044093422380221e62104c0110b5d04b60088b0481570044563408980222932043c011148501e60088b2880e700442584063802228f2030c0111469017e0088a2e80bb004444b4049802228a2023c011144d01160088a1e8087004450d4019802201e200bc01111fd005633885db123e4e3434d401180860124123801108ae017c00a8a1d13790056008805f002a25d41a64015844600540218049048e004422b805f0032157404383370ed9005602f8223002a02f4111805f002a0cfc0218049048e004422b8045010e07346a14015802a010c02482470022115c02f80170492017450480471399017644a80430092091c008845700be09e402e956d140d01760218049048e004422b805f112a09e402f824900860124123801108ae011cab689c8808f004412380490086011423582510525005e0218049048e004422b89d30022091c1e9401580860124123801108ae01cc13f4011802e06240ca822300ba08fc02f833f048e01cc02480150032010c030801126b20ce46619297015602c40f7893f0412267c153824d1265004600b8195025a091c0398047008a018c14388950ab20afc1b0830306ca477c04480090d32117400842bf847e14fc169428780e6291c00b8195008e010c52b828706ca09f416f4287802e06d4111805f047e0cfc3288287057e0cb448e846b13a50afe00b8195025a088c02f823f067e091c0238045057e25c2143c2d3002e0654096823f00be091c02480430722150451b82e112f2129414383ac85c3005c0ca8223008e010c19683fd06c60b7e191800885a7005c0ca80451d15005e0968017033e103200bc045008606a4111805f047e0cfc1238047002e0b4c1aa835902d60eac6d493db02de1f82169c045008606a400482e1025a005c00a834912b504b6039805d00c204b415382df069e059c16f834f05a50b7e030807300ba04b4153823f00be156c1a08333079e0db2096c23f00be011c1a3812d0ab50b4e0c48700857f11ac699423f844608fc1ff86bb033e57ca11fc22307fe4af435d405f80be0734021805f0a9601140d5839329a5017e02f866f28860afc11f824700e6012400b80150086011475581690352274c523833b04460b4c0ae899a85a7266c5088017002a088c0b4866f048e11ac155861d09de27e215fc23f002e0054021804502d2155c0d5405f848e01cc1118049002e005400c804300be02643638661000609fe50e89c48113010c1118089048e01cc0248a3f130e27141968fa3086e3e7a02fc05f002e048c11f822300be01740308063183a166a11fc23f0aae0654123804300923aac0218089048e01244e9827f05be0bc4169423f80be0174123804300923aac039806100c60afc0c389890666418c11f82a7048e01240238043001228744f0894c857f198402f806327260d6c1ab83db0a5d091e039805f00ba0184031824708020afc25083c70aaa4e4c1e78988878f01cc15f840100ba018c2508555048e534a15fc401078e104420f82bf0af2198220fc401078e01cc02e8049008a018c2b98547127646ec24e4411880215dc2bf866088030f1c1238073044610049ac86a2881b017c02e8043008a01840318989035110062ae95f3058d0f1e1e3824704460ffc0e694d287ff15444b343c780e6017403184a10f16291c02e806300e612843c58a5704460f1c20083ff065e246a200c223065a0ffe1e38651002e00540b4805d00c601cc250824708c2088c9c987ff0aaa06d448e833e878f0ccc039805d00c60f1c25043cf8092010c9178ca10e010f1e123807300ba01240218061245e496c38082a728d206241b6439b8be234fa123c2470727005c00a834102d1091e123834906ba) (ReplayFast.packedGroup 6 0xe60a08ed5013e00e47d38fad1dfa010474f8d671f56058422180fb1ba2051426284cb02763e7ca3e871305a2021439f41458c121e9c88a8863080614f20a0cfad2a02278a04fc0391f4e3eb477e80411d3e00f404f95011f0604fc2ae83ad0b123904719841d1f3600c41e8946b0bd6002209fc085020f3eac30f853e813f00e476a823d1f5603ec77e8fab006e010474f8fa71f46110c12c862880733eb477e80411d3e00f46b381510072048ca0087fb1f56009400e823d09b63a4c2b6809f27ee38c42928faf1a0e3e6c38f810701a600c46ab8f8280733eb401c856d1f5500e60b08fab1dfa034c0a88fad00823a7c099803d013e3e7c09c852710f2071c1e283ed1f363e8c7d7803100723c7416695d11f0504e67d68d6709b61fea07cc30f0ff5036606d80d91f45034e069845d1ba1036606980cd01b2374470a847f257d03666b380d901a603347b08dd11c2a4afc7148415084609c2020c0411f59014e07d8df480a315ec7d54041831e3bf4232804100a203e47d38443027206640d28ed51f2e068c0a08e15010623147b0822b01e2014c3d6825b04ce51ec79d4139834a0daa07cc1a303323b5477e84651c2a020c0a28f9f027e399409c80f9034a3e5c4628f61068e3e8c21b8d2a81f305147cf81991daa38540a5846501f206947cb4145829601442ae804107be149a09fc0411c4903e60418efd1f0604fc69587ad118a10dc1338f611f46058c79d40518082389477e84751cca06640288ed481173e0c109845b1e39010602081451cca00b477e84750256119a020c04109ba3e9c2758f9f07963bf40a084c508ea11946b38199034a068c2aa854b1daa3e5c70a88911f56020c221842110f623140458f60808305240a28e6509ba3e9c2758f9f0796010477e8141098a11d42328199034a068c2a58ed51f2e3854426889101f223142218f61042a02247cd95a31f5e026c52785e30a25051627284ed1ace3bf423a82c5132a0512162cd67005e0b1478e4475819a068c70a4145828a119e7c184dd1f4e13ac7cf83cb00823bf40a084c508ca152c4488da508863d8404490d104363eba232d2e9033205aa231d03b0a89117606d80cd1f563e8c8d68e1488b73e0c106821b1e762db47d74447856a0b5a20dc5ab064910260b2819f00510fc617f8d6105ad0e860ab80170a590dfe348930885830fa42bf8b5680b310741f180eb00b20b044684379883a4b0a147d3e10f5e0a3a187c9fb0a4d0a3e265878c84b3131419f41e186f2111c20d94270b8a07841bf83f8842b08ac1f180f100a5071e1f492ec80bf087c02f4163843e091a0b0c1c115b6155c10a8229038e2a240b08ad52ada597c1a482fb02c62b4a10acadb208a06fa0e3cadb030230120b0c1610c1e2b6a0b0ca5515b5057e27e92688207566c12c40fd81fa2b0c0818af70de61174329919c81fb040c2018543042a100c348846701fa040c0b08af30e222b043a4845d042a1fcc339865308061a447f3815f131e56a41c283a1289a1be4413873b11464e0a0b0d23b08ca03f446e8abe81fb040c22e82150e3e03f40b0849f1809058610a845d020603f432981610a9209247f6850113a22b3a0b0c21508ba040c07e91b1245a08a4329923b038e2ba207ecac10dd603f48d28abb0a662322081c0a50a222bd410a84030d22040c69a846301be3fa2081c3390e9a11741f88673042a100c348849908b611d4204885b10d224244869027152a421429a85610ace1b140b0850f020608dc186830f04520d147c9410387e219cc329828f200e1eb408144758e9a116c57186c11585119e24c8fe6820720ac081446588061a4424c82151fcd118e24c8e4508a9117655a845d014a2aca22ed23b154d0856201875f08ca2ad42a88465156a46c4114922d155a1174201875f0b460854558445d88ca2acc23280a51569116e7038ad888970684225887a87a70f4c32f8a6687a72b0c25386eb0a0a1c1c3a788c7107a21cc25e872b022a0bdc4af8d46862306dc1e98a650cbe08d4155875511922304814831106761e2c8798ab12aee2b9a1e9c6eb0ea607044658779118240a446388730dd61c1c28285290e56175417b83d3228e08a21e9c29f0c4a15a435a41b7950e2b4422d8acf036e2b2c2318acd0dd60f4c52f865f046a4714464878b26be2aa438b845c88c72b440db957115950f4e22d8acf1b022a1a0dbc1b7158a2b4412cc24907a506de22d8acf08c62b34375865115a21e2c554825903ce4d241d18ac911921b2c44581b688c7180c568445daaee2b2222dc0a515a10f4e2a881cd07a6160a22bc2b9005111562be803688a3123c00d86150bd111061008ab4887f0fd43be44318a2236b2216c5552985107e17b8804882325cc1c3440d839a00da200c6fb1f51004e1148b75002610045b4840d16e64e845b7803516ce1414124935915f2116c5b0440d802600d45b386eb15f2197c5ba878b27462d8a200c55d006a0b1c1144035ab362dd2009cb7116ea004caa88b62802755c40098b69042a2dba009cb6522ae2174465801316de340c2888b7280272d941048b6b00262d84a4a915710b2211c2ab803516ce31cc12e43fd8a960eaa1edca8322ae2a12148d10b040104ee0df813b1b250a3e33a846f112615842b38291051e143c28690d0853311ac878963a83af30e40eb959b0531))))) (q (q (q (ReplayFast.packedGroup 6 0x5c164818b1d1500f638a82a10e7d00e61509274805b00b46ce403187da28ca016c1751d39002e005802b01a63bf2015c00b1ace027c70a80d10196033c7d18dd11ec23eb42bb8fab03421a94225400b805a3e0c02a80511f4e002c27f80311f5a110c02e8e1500823a7c0158e6501ee0d940048189032a11c476a8f970f56020c13195b2805b00ac028800b2b4601547d384ff00623e8c1ea80411d3e399407b8131005a00f417b808b00721dca005c0411d3e00ac73280f70262047c0288fa700823a7c02984cb1f3e13140188fa31f5a0f540158e65026200b401e8d670f421e1402f8f83052a083410b821b1e3a3cec7b08faf03b61714390800b08363fec13783f880bf010474f803d00563994016813100a23e9c0188fa307aa1e843c2805309963e7c262805508860d94004821904160372029c0511f4e010474f802b1cca03dc02980390f35014e0208e9f005610cc73240398f4a11c2018cfad00aa15740208e9f0056399407b8131011200e477e839b006100e602a855d00fe02240298f9f07ba01447d380411d3e00ac73280f7026203bc24d840300721314281921707763e6c1b9838f10121e8c08f403980aa157404480411d3e00ac7328c1b031200e2029c07f00aa15740288fa700823a7c0158e6501ee04c401e83cb09963eb40448053014603bc02f8f9b013602d420180b6816b000424c409b80a23e9c0208e9f09960f2c0158e6501ee04c4289932f0136100c2f195f71f5d028e0158e6500823a7c1cd8c1a811311840288fa700563994ad184b71f5610642318a1880ff017470a80511f4e010474f802b1cca10d4044807f1c963e7a044c0511f4e0f2c7cf807f888a3eb202ec05d1f59017e1f1808880bb0154028805d1f3e01fc02f4089840e022c0a9801880ff01447d380411d3e132c072844d03261574028802b1cca010474f839b1f56306cad184191105017602a855d00a200ac73280411d3e114c02e807f0326110c07283dd09363eac20c95a3183501fe02e84530aba01447d380411d3e00ac73280f70262131427f93d51f3604743d0881300be03941ee884f09360dcc20184ba80bb014402e805f8326110a02ec19d00710156015805500ba13147d6805f067e037c3b28fe10471017e0158d3f075a0cfa02ac05d00a23e9c0208e9f0056399407b805f1c46017402f80511f4e010474f802b1cca03dc7d5851500aa48ca02fc0511f4e00ac1ea83d107b20f2c7d18f9b1f5e3e7c1cd82e11f06010474f8d6705d6078479d405d80a23e9c0208e9f0056399407b805d0f3e046a02ec02b1cca010474f81310f8201740dd8efc80bb3eac4da816080a3010474f802b1cca04c409f855d00a23bf406c860d027e01440158d3f00ab037c7d6405180a204fa029c02d0f0a4a3201cced5005639940298764806304a408e402b8072050400bc0411d3e03fc01c802b1f4603bc083803100ba500c1f4801700aa0da40ca8fac80bb00e40158fa301de041c0a680411d3e3e9c9f08fad1f3e15dc1ee947d088a200c24d8667017d01560158fa30072010474f83e9068e017c1d24031806202d47d340318072058c0208e9f01fe00e40158fa3010600c402a80cb019e37447b0805d06f23e6a02ec02b1f4600e40a680891f5e1e9c0208e9f00fe3cec0518f9f07ba01741cf40a38b720a3a03fc03900563e8c077814d00823a7c01e8d671a36087c1ee8f9f06ea0a3c3b885b703a607fc13a826f0c9651fa018c08300823a7c09b87ab0f2e1e9c07f803900563e8c077814d007a364412d807f1ec202247d792bb1e3a089400c83e307ba3e6c7cf803106ea0a3c10787710b6e3cec0e981fe80ff010474f81370f2e00e40158fa301de053401e900d1e7615bc7d783d904324f4c61b8f9b17563742015c1070072010474f81391daa01fc06480ed01c2039c0048e151ba200ac06b8fa7026e0f540a28435086e3e7c90b8f9b02761e9c3d591150f2e30dc051828b1b2104ee08381391daa01fc064803901da00240708e1501ce374401580d71f4e0f540a2843500e210dc7cf83bb004e010474f806f01fe11c409d8d91201a096c0fe8f3a827700e403f80e71ba2041c09c8ed5019203b400480e11c2a00ac06b8fa707aa051421a84371f3e485c7cd840700e20eec1b98fad109a1e543c98811222a12ec09d941709fe0cfa0a2c0411d3e03fc96987950f5251e49f0821904163e7c06ecfaf20a23cea06bc03900fe01c46b3814480ff01fc05ac10700723eac2bd845880ff00e403f8162813f064c7d6407f9f4e0f540208e9f007a027c09b80dd1ba216a43d2879111d2218406b81391daa01fc7d580ff020e00e405a93eb08e210d47cf8fad0992485c0d18149038e3e6a06ec09f00723eac7d383d500823a7c09b81391daa03fc083803d01ba3e6c01893331c2a020c06886c9136e1dcc3c08f9f0f561e444308471016a3eb426481a30292071e7d7819508d614147cb85ef0bda0bbc2ce85be834700e40a680411d3e0f844378a330749058e7d681931c29027e01c80411d3e3eb40ca8f97013e0ba47c1409f80720d940048211013d052606f81c0827300e40c48fac820f3eb401c813b020e3e7c2748039029a359c1674107808204e41d1893b020d05167d580f9829a15ec07c4141a9363b5209dc5711f55027e1668f1c80733eb401c80df1f55) (ReplayFast.packedGroup 6 0x8c16d821d25d641bc82581ef00560afc0878331299e17d41cc901d0c92035c1f2846c800701040c1818f06c201e40c581cd005200e4004804b011638bc7718f911e46098c06780831b22085c0178d7d0f2a1a440018fef028616647fc85cb1fb9022e0c6818b031e00a410e92eb209601c415f40738c76584a020c18d031e0104039804100f206340c1818f0052072404581fd04420182045d2eb1ce60adc4d14073a63e492403040718662191c087868903f61c6c1d8809500e201cc2784041831a062c0c1818f005246c4a7d810f252e11f40204079831a022a02bc3290015014e029800d0e52027a029c1d900a6053c1ac92e524c1014e158808505b20b7402b8301066e0772006c0850eba02ac03c800d05620d04030882306020d34029802906b603a483140ef86020bfc00c40ab85620d0c9d582e500c2208c7ae86db0c920c0400c828108ad01e603c809f8682418a03cc341048a090c039864908ae0a041588079015603bc04f40ff99d6380412f8e0881570d04122824300e6192422b828100f2011c1b6407986820c04030400d8682115c0068151081500361a090630c7e4f1c1f482b1010a0b6416e8157068e089c00c80ab001a07bc077940d0a5a3a9c03c40f784562082076c3ab11aa0702075c27d0eae08a2072c4472659038632883f50ce6137c235820121aa10f421d85610ace086406783cd03d10256120809504f60a0a06ecdab1b6205f400540d986c2002a06bc5a108be126206ac66707ca0fb473d40d38e920efa068c04d005203444aa850a81a33fd406980d1005201340658a2281a700a402680cb28d628b4068c0d100520e1c327855d006e0d2c16340d18052500401b864e8197037c28540c9809a0dba034c0690aba248419a938e8037144400d8542818300dc2c440bf8666002a05cca9106562bca043cd870851019e55180fd15dd01760e781d100520a4c35a405980b20c0c030804d06e206340428d8704b609440ca87430e7a32cc653871301f20acc38e405986060134288871f007202fc35a80590aba09e4490801b010e0204a3f80d51e163fcc0e18f8c80b30c0c02680bf0e86329c6c38919009a0c0c033836f06760ccc05f86b50e8600e402a83272ae2144416d8059225e0174a3f80c10d021abc32680c9152a2bdc05c8ae281931504396897d0cb5030602c804d017e1ad4288830300721d0c02a82db10aa017635a8667018225f402e40c1ac5214fc9eb4059809a0c0c033836f06760ccc05f86b5010a1cf4389870300720c9c6c395710a220164060913509261064064872d033e298a064ca9515ee299c5758ab5046e451c32f84388183013435a83030e862154340940d2b09019e1818333009a02fc35a87430072329c27e8461064e55c428882bf00ce06d40e080c110ca158a05fc5f706660c9cab885110c021754060887d22c602fc67f86651a2d03068078775228e309c8ae8c12817f17542fb87e681730aac37895bc80ab1b54638404d80520a94151830300aa1904026409b869e026a05bc21d129102d606f853e8147037c2a040898dc222fa038c0710ec502062bc845480c30da4014836a80bb03ac6fb4051865a1642026c061054a0a8c02e802906060154026808102a221e4028408185460c0c03089350c0232ca030c05d0606013415180610102052c023812f07ca008c086912f03de0b6a040c35506061bfc03082a306060a7c26a406186aa017415282a30606013414f8e2502a21f1442190470dfd017601483030e861aac53a82a50546015402681c080ab018401b80810e85014e1438545000d01361528390806b00d41968bc48053013402a836306ca0d7401490f32c1a40fc71280a326a900ae6bd905a80530d8c015802901120174029405f9f220b9c7aa404d8052022402a808506c60d941ae86f7009a017c05b404d86c602240e6805506ca1bdc05a835d10460a8c05c83b7252e4d64271862f0c6a388403f87e506ce013205cc365011201541b1835d0dee00a405bc02b00fe3894acd8052805303b41b1835d2be6496c01482b112ed02d60c4818306ca0d7473e408980aa0534972805d06c600ac04483870a61028e825807e813f208c00c405d839a5762028d12f00a100a602a814d008e0a7c07681cd06c60d941ae8387278e0ae4014805d030620a49df85410dfd02261ae90f300aa0d8c1b2960d1c4a01fc6aa904b05ad01fe4208b2a80ab01fc1b1836506ba00ac02a80891082060c04f81731d920b9c767409f86ca01541b180c0813749e40c492b081130d941b1805500fe030407681c51a36087c1b1802b06ca05f437b82d905aa26140448b1704ea1b8436e905b0ec640ec2fa88a50752249a02ac35d00aa06247e04055813601fc1b1802b06ca0d747c381cd00aa3b64489879b0f22027c75186d1098a02d47e081931c32020c05140b5843e0d941ae90f3162d028e2ad84350172096c37b409f86ba022a04dc36506ba2cac045c18f1f8102261b18365196608fc6f9407f80fe02241b282e71cb901fe72a807f06c60d9407681471a36087c0c786f705b22c5c37086dd0dca22fc1d8876309e102261ae8e6a80ff0d747358e3906ca2e2202fc3630eba227202ecfe10641015676c81731cd5014e23d8b13065a2d7a028c9350246008ca4e8446802f4ccc7708e6d032238ec7368ddf02ea)) (q (ReplayFast.packedGroup 6 0x1c6456687170e322b24108925b0e3208a40808aca820f1c640838717027e1c440ce925b03860844080813684230d0c107d22f0666003439480b106ca01820c6c05919f9035e0a486f301ae03ae1558ac3094e052437980eb1d4a546c2c58aeb15c617cc64940eb82921c4c57582ab2a350396255908510b2211c1e792d7116e131a016c02d03a240ba016c1cd005a1492070c14907a62bd2016c02d01ca00ba016c0e5005a0d8410380410582064c0c4802901d603840048e2d1f7e3fdc7708f8f1b42086c1c540e5832a081a016c02d000601040c6835b068a03920c6c20f00c200b40bac3030a4900b60a6820f005a15ec0c6806102ea03ba0c6c14d041e0d6c016857b0afe05d400c932d0fae111a0bad429176100b6961802c81cb039475e402d841e084c1088187031a1574020835b068a1b3c07283b50d7e00b40ba82eb1b710396975820f01c9084e10782110aba00bc2924211867e02f41638575107d083e0e680410592000c20b420d81323fd2105c7b91ae102e609886f1140500d601a80b8840f00d417641ff806a11f20fec0350a6107ee01a855280cf00d403341f9806a221a0f4c035124d078e01a83fe817b00d405e41e1806a09a20eec0351775076e01a911e83af00d426841d3806a39e20e5c0351bfd028e01a80a2838f00d44fa41c5806a4bd20e1c035173d06f601a8be2837700d457941a3806a2d6a0d0c0351915067601a8cdc832300d4611418b806a2ff20bfc035152505f601a8ac082c700d4574415d806a2aca0a9c0351545053e01a8aee829300d457b4147806a344a0a2c0351781050e01a8d1e828300d45e2413f806a334a09dc035184d04e601a8d16826f00d466c4135806a321a098c035177904a601a8c8e823f00d462c411d806a347208dc03516bd043e01a8c1e821b00d46874107806a2cea07fc035197903f601a8540816b00d405a40f9806a150a074ce3702e639fa070c1550061037601a84c501ba03842ae80bd0451038638786f3037e340c5e188c7107a21cc8f6841f1205037608181bf0e1e13fc2538d03118e211c0de86f3107a552c4658779118242c443989c70f162e0c1e790e71d7258e42f385e52ab624a492940d7918e164a067c2cb0e5102c6199805281572a5c07e8aae814b1c1c27b924f210a2f3c55e885915ca1a140fc40a1852e0bf204fc14b137102760778060812b2af407e81d681171acc991845481071e240604079a2ae038203bd42f0ea101c60f782c31269017e1fa83a70b764eea02bc3ed1621012e2ae853f0aba5762020d5d90a7d00d601a8057204e10c201ac0570096100c81380350a22010402f807100f234d4040803700ee1a4419c8cc3252e18bc16390bf0a2e020ca76948500c6022468a863124ca177c65893d08113500409192e9056a06ac1f88a4a81071a441b892f90106072ca0089a68107242ca5f80dc80ef020c02b902700ed020e02f8079009634d401b84fd00ae100c9d0815d19860e0203cc041014101c60208511037e037c69a405f836a0734025804100ae100c8138c0908e62d246258235065205fc17a87b680834e8402b804116b2010402b804b006a0ce425686c1165d01060258d350aba015c2019027006a144404e80410672330c005805f065203ec60985df15be378a020d02700ae3084194804080bf100c23780b1297e376202bca252bb1012e813804b00be0ce46619359095a2f3402b80a480bf012c02f8cc3006a045c657405f8096409c18a404ba04e017c0388bd70ec2012c03bd3a11841012e813803518120ce45f9923309521c240254071a6b24e845e88035144a2c0c94b864d00e2464c8d18bc7062626a4009867304660b8a038d35927422f4401a8a2517960c5c3f7878b178d017e9ac8035022e075a025c5df0dda419c1a9826b11660aa40f2883b2a860b7201ad3590a2200d402590271521012e813804b006a14445f78bd31a6a12a41f981cd198600dc5878c0f09fa1bd41c68bdd1859012e29e8d34806b330c01a80418672002a01ac511008200d455f8329165901065708329122d00d628880350652029457a40358a22299458c86592a5d00ae4ef8160800b00ac001800500c20654855802b000a01841a292eb032a000c46c82d726aa0b5403b86e10dca13d407c8ff4800b00d41ad802b0016566c01481c50392001417f80ef00960104087929708f9010600580410eae07f4975802303c6048c16e404b8056000c1c3839308ae418c0c486db075e19248b684f28083566c00983291601001601a835b0056002c01480092b36131400181c5039203ac5338005049601040c4804b283e4b0c03d805f1e3e3a1c6fd8ec11286098c06781350f69017e82d82cd28da17d45d7404b849e45fc6cf82cd0da2366a020c009049e03ac34b8d8f22fe375413181db045201c4971403586b600ac00580290012566c00181c91416064c1c3869713ba299c1278dd51b4e0c2c54a402f86060182015c357039a0d84001833916f9000e015818b031a00a4001827d00f2060c0c781c901fe08a40428387002600bc030960d006a465449e80af065226ac16685dc806b00d4005402f8006063c03c836100bd00ae0c5818d0052000c13e80790306063c0e281c901fe08a4097801d1c4a02a46c54003831a062c0c781cd005207140208361010a000c712812f0112) (q (ReplayFast.packedGroup 6 0x41d48ad90f317662e0405c8bad186a09dc37c9224824b00e4017411f8502113a080cf951cce05cc76b40c3808238ea01ec6d506de239401e8030817f02fc14f804d01a2030c103811f0202299c11480e115a215541298ab4823f02fc06880c3029102fe0618207017e02640a480c3017e047c1038099024a04ec09c815f199a173c094415f864e1bac26788c91116030c0628289088104ee103809901862bd209cc4c50382030c05f820701320382092c2070aaa02fc04c80c3024a2b44070812986663022092c0bf040e155404c83090111047e103809901862bc2081c0410a3902fe0618207017e0ccc60485cf038102fe05f835f06aa00e493b871319260fb4042852722d2010474540bf818602fc08e833315e230841368b58817f030c05f80c58ca2195408d40bf8186081c14483270276080408f815f108a219406281390aaa02fc311867119fe3354094915c817f0a24061820102720d7c1aa83270d421a74b2384610baa1d0c27e80bf16aa33fc66a810322ba15943ec88c12162434c75c862b04ae05b4199805e817f17543a184fd0bae333c626870b095643341fb84cd024a0e8c59f80be827331ec5d390df190503161af86f9007a047c0618327018a188c3388b5519aa4b1c094d07321a503161af86f9007a047c0af884502760a24350869d2c8e11842ea87430e7a1c0c27e82070186156c1af835512fa40bc15380c502520c5c29e8b25219904a69658d2e823f0a2409d82010186081c1af8139025219c42aa86a10d3a591c23085d503ba047c3a181df07ee25f481788cf167e0a9a09dc0c31136057c193833302921af409d415f8eea19449a840c3ab36030c06882110111055635683e30b99030eacd835f018641144d78b5102aa08b41aa90f30c261be412a878b089e52b40e580fd0e2241143a4904713721bfa061c3332b36030c10341558a4e1d0a05bc005006308bc018852480ab062473e4031805a072402a80030062057c03f405582be05541ab83c7196500c60af81550062015405b821d0f89015602a82da82bf0734002817480bb02c4199800d00b90576181833300c1054e51d83188233152c0d6410390be233483e40eb90ae1dd4856908481af56a4561404b809629d2061c09901110296163808980be06da03cc02906aa02242cd8d0104a901c60a182ab00e21d1c03c814880e3050c155814900e22bac38681fd0fa62b0a038c14900e223240ff935280f305e4533407180be06dc6b18af5251605840a4888b105e2434484805f036e299c0fe92c71182232c06190b10ef201e455a405f814a017c0388a66814b017c6d6407180be050c06b8ac280bf1e2c038805f0e220d2487980a5155e2b940af8c34814b1314301405f869201c43c584c502b6058402f86e9155e1414052405f81d6056c0b090f30f16050c3288d0d02062ac4573846b0b1a017c4ec830d15ad040e075865102b60584879878b0dd61c1c28281030ea2231c43987270bb62ab44e38aba80e319fc03880eb098a050c801831106560bca075c78b02ba0d240ad816121e6058c075814f08d620b427f817c81d71e2c0ae834921e6058c1d3867702b6058403881bb0a0a12ac41686111092118423c815280eb01d4036851f023101c6388806f80de55c40a4406f80de0164114406f81d606dc6c38ea1060649a401c83910a3e01bc03889b081d755c40f28ae302861f74ab880eb118d07963008c9282ff1c4c169873c802b00541fe414382fe050c54a417f82fe1e2c54a417f952a079454881e702fe194432b8a8f04122a2a0f3ca8302fe274454241e595062a540bf80e5036e1c649af8a9502fe2a3cb2f81e183ce09720a1c161027f0d240ad41038dd619449a488c121620f6c2b590b107ea421429a86c5061a10fa02dc11702f900d60098b2d0026068c3289343118242c48ab8b230f162d72009c03500262bd201ac013006a0a345e1403580b6037400983330b2e00d47e040dd86aa002202dc01300160cbc0a14035806a002c19781e9028a0e1c1468189027e002201ac1e30131004e02d830900260a3432a869101ba1c5c01a832903aa078201ac309006a07d206ec05b0612004c119828d0692040c17d86550f16037401a8ab1067a0a4483d40dd80b6004c32a832903aa016c184801304660a3432a869103c20cf4224907a80b7004c1a481030f160becacd819d01ba08cc1468655156206845f0805b11921f5493581e504270ccc4b0870081bb0a3432a82011162226a009c213002605141a48215033a03745c8421581360e4a109c1450caa1e2c5c1822926961ac4460419d959a084c0ce82fb08d202f20cec2130aba0674a7280992196337a0cecb9d19be06743c58b3904a631b2109cbfb167209b40ce41f786820b1a0adc15b0205070e031836e820715744c885510ed2026c163886b21e6153408181cd0756070c2bc83c104522b940fb8aaf143a18647aa41c3875616140e18cf10dad070e34f945d035a0074a414185a9ba567204dc4690e22026c0df410786da06143ab409b840e0ccc04d40bfa08e01fa04dc6dd068602fc38b87110e321b6c18e831f03320184204809b0c92041c0208a7528fa2c7209fd46b016a3902083c28522da0e82080c099180902fe08387170e221c6410880bf16722cd459b85a324b62bea05fc10702020cbc05f41018e22) (ReplayFast.packedGroup 6 0x9a051c48d004d025e359802680d71ad40134045808a011c1a0922f001a1ca2022c34104520ac40428333245e1c049e38457057218dc31f8649012e0ddc05180f5000a01ac02181e30822011404dd37f01f253446a694012b49010e380922f012e0ccc0b380432306390404d80fc8147024c1a08229017a1574380922f012e0ccc0518189283e0104a4d84008147024c05e855d0e0248bc04b833302ce2d44021918301c61b5c04d80a31c81026e020876e812b03ac857409381360d0c957922e80fb0d6c018873e80cf011c4f24039807201f2021c333008501460f18490801b0ccc006404d808e2d12024c667137500fe3c58e62804f009c01f813f1975009e026959b004d001e00283410666001c0b34027809a070404980890f1601243748095004e1bac03387cb00a10256013809517f1019e02486e90f16009c1968067012b03945ef4093809a0d24024809b070e496c4038983042602d40b2852510da0664259904b07cd020e1a0815c80cf009c1978b36809b32ec01fc04d0aba019c1a481030dd248cc013878b0de6470c873923b10ca22cc2b080db0e12476c059892905f20f5c01f89c3138220ca01fd1c310ca158406d84a90de6455c316939710b2217430d88a911960abc01f8752808b04b41cb804480fb049401d8e4c80cf009c3798b5900ce308419582350b26230481490f72001019e5ac8027009a1574199804118762bc2030c06106e10136026806700f900560e68015011101f609f8af080cf0134013813f017a078c033833306820e1c15894e5063a115c0938159046218fc6888b59177e163433c865f19ca2bb46298c89076646e2033d28b027e3112026c5d919e901261a48102808b19ac0bb888107d60482013c14f008a04740139413026a1c648d183930262043c0e2823702a501161a4811c804f009c92d811d004e0d3c0ad878b026a026c09b83330302260c15c81f9096630d40864027823a04dc1a4802703f5010e023803b297a0ac407b82a6805700ec003815b008200ec02282b908ae4f1c02380070f16056c0158043009203c4984811f0dca1ae2024c03b008a00ac22b8021000e026c024837d13050126913943e80570114003878b29ca011c055803b02b612640158d751f6a019c32e82290cf602546548265226d0116003803b2c1a0222003c00729ca04ea003c029000e00540208229000e00ec7df874700763efc01493c708ae09cc0108f5304ce38b40718ee5018d001e0308089009200ec15c93c70456011c014804d05be001c7fa83071c5640bc12387c50ab626bc0228b3e809b0184181808900c2011c02694e50ed5013601480f1010501260148041006e50840ab83ad01f200ec15c93c7025e1b5c0d69361250a25ca023c129008e03f47fa804900760344076804d005204a405f804701fa0b7ca7681bf098a29d47f38f0d1b0a137426d85b51d661fec099807d1ced012601d80d101da01340148129017e011c07e82df0d561aa435280cd06d63fd42aa815501ae0b340af4047807604a405f8029008e0dac18082f0808f0344026803b01da04a405f815102c601240958047072a115c6d6404982a2058c2168667025202fc14f82a5007600a4ad38139085e4ca40498049102d024e0948151005200ec14f8163085a199c02681bf017e18cc9888427085e024c1fd837b035205a408280d482c704a40204151825202fc01d80d101da0134014804105bd04e601d80291a4d04a60688029002a02c404440ed8422513c04440d5854a00a413f80ef091a035453a406180760182066c03b00520d1c1b54079810a49dc0a8817e80bf146401b403b868200ec1aa800b069207f201dc355005200ec11e80d1068a04e41aa835905ae1b841a489b1025100ee0688349005200ec2ae8345033e02f41d5851b0a2e01e201dc35500521ff402f803b06aa002c1ac8345033e065c37b8ff50052500407694651bc205ec6d1405f81a20d54014940100be03c41a2819f032e4b341f882a680bf0d04a00800b033e23540e9403b86aa002c1ac80291dee017c3928f8f02de05ec7678dc70336065ca3294011bd229247c480c11a4200ec7c5405f86b2017c0cf8f9080bf0d6402f81631d31017e1ac8ecf068200a477b813302da069c70880cd03721ef43d2805f0c1105b61ac8f9082c706947c84139844a0952094c12902c60524014816d008204a40b18149005205cc09c803702ea12d4a99816a82eb00a42ae814925d250049ed844706b2046424b4173829205b669f8e411cae36ea0b1c12902c6002c19681fc82c704a40a183890015057e094813b83fa002a09cc59b047a002c9749501280202d443b82d7006e4b3415681be8253255c4b0844706b21c02081c15b053a49cc01883030171012e0208a74804f009c0ad829d006202e438890f320ea0c1410187390ece1a2c1e08103009502e603080bf06dd012e14e80270e221d9c34590f322b6092463e810d0172094c5a94027804e02e414e871120ea49fc87987490276012c00489f10eae064c1b787350272273c12f812882731cd44e789f10739012e38881390ece1a2c0ad84e70052012a09dc711010a1cea013c13901720a7438887670d1641d493f90f328fa4f741e19313004e1d0ca6f8757005202d453a413982b6176205cc29d0c0602e2094cfbd1f6502e638887670d16)))) (q (q (ReplayFast.packedGroup 6 0x17c28b813f0076004c00480351446387c017403586be04d42cd4009806a0022009c08500c6070c07780bb136606bc75380730a41003601e800b002600dc049855d001a02f419981d906820ac41f883010a2e0db46158776807b00540058585045e160200ec9cb0e590056005855d03c6004c1d58015049202f200ac00b03c6004c1d58081003a005427d8d70803b002c0f1801307560204270801d0016078c015c0170355007600581e300260eac0408015a8020612009c1cd0017007401e804b001602641b08357236248b4a02801306fe080c001807e802700740058099007a0d84025883706ae46c49168029000600acaf8807e8017002c1a4804a8017012c00e80130016012c049801d037e00f40da804f263e1e2c002801508d6015400e804b012606fc19681e0809f00740258093037e00f40da85570f160054235804f00ab0a642e1818a809f00740df846b007a06d43288094809700f400e8207013206240ca800b24c207fa022c0fd041500f60208ff5008a00f40278e530095013e01e801d0132500469f404b803a06fa022c01d041a390201ece6d1b76007404c802f8076543200ec01d0db60c0c02580b724d10076020803d010a007438a8d8504c10076017801d059238940228041082d011600e802f0592012a00ec01d008a0154515404b823602e2022c0b7060600ec01e874300060b6c042873f0b7a01fa00ec03d005e007405b80e706c20b6c054801f0e8623cc022401d809601540179333007606a40a5812f003a013c054404b809603ec02a8d708097012c0e0403d805e0aec05f803b0079015e36e86e10542027a02ac03b060600bc05f836f03060152021cead077a0f843a0402f805e0c0c030402f8606010c01792e9000a07240ca8345005a01e40a0404583de181c15f404386060184042800b008606240209443202a1b8436e85210df5010e042804100860d6c16c86dd000a01f2021c00b02020c0c00186c305d203a2015c17300d500860e48051032a028c04e401988c2011c6648cab000e02a403d80dd0d2a02846be87eb0792383200ac007038e0cbc19481bc801b001c00a800d0676010a00ac02924b60cec1588701245e0ccc1218377020e0112006c33b039a0ccc06281cd002a00342ae833b01264f1c22b82b90042001c05e80850e0248bc017863712e6258404d81ed00ae04b200ac55d0676024c1998007024e02f2006c1e3000f00340a480070126050a003c00d000e0c24037805b03750036003800d002a03c40444015812600360158015000e01745758af50dd6011c0828ae30cae1f746d688c910ea001c023810515c602d4533804106660034058813d027204749614015800e01745758015008e0034058806b039e074400c405d80562bd402e8ae300e205842078ac280e3299c02e8ae30056163457a800700e208a433c80ab156a05f455283f3010502ae33c8a6700ba2b8c015858d15ea0fd4041c83510fa52aa038d25b0029017600380ab14ce197c0158af50e0a1bac042807100ba05843a788c7107a21cc3348ac280e3299c32f802b15ea1bac0038143011207fc11a859311922304abb9029156a04ac020800502f61554552848920f640042e982288057001c0bb806e800f001c044809300560584568808301c100ae003808906820734199802b02cd001e0388093000d01c6acd807081af011c1b740a599da23cc035405780ae036a032c0d1024a11140354013ab3601943c580130ca2024c0ce80a5021e0fd433980d701d611ac415843b074e03fc12e410f97c202241368b2281ff0cb41958a6481af27640ce401381ae482400940d781ae19540d140d78f1606840a380930322035c0a2868d06a2468c0f8819c81af051c338858d046e32a407f40d582f2043c2ae815b03ee022200cc0d701aa0062050c2170141045e2ad81b2818b011c1b6406f81121c5403740138026068a01ac0350b4e045c260403b86820d1401d83490676002403881ff0189046e1818341068a00ec1a4833b001200e4044811b00c200c4001819524ee05064f890aa82370c9c062c5a7018a046c9a988c1205205040ea8b00828308d483d411b82360a340a04039800a00e20bec047019a047a013c20f004d026e348809a82f710b401341798422009a02ec05d004d0146028802682ef0634013406f80de009a058c0b1004d033e067802682eb219c013408b8116009a034c069004d0036006802681a7034c01341738d2211b2064c0c9004d014e02980268197032c0134087810e009a00dc01b004d05beab8802680b30164013416d8772009a0b2c451004d00ce019802682c70a6c01340018002009a023c047004d057e191802682bb104c01341598a16009a0abc831004d0556394802682a7081401341518972009a0a7ca55004d04ee435802681e703cc01341399b32009a09bcb79004d01260248026826b1a44608413384a2009a098cc0b004d04ae1268026809b01340134129ac36009a092c843004d04861118026823f17a4013411d92fe009a087d653004d019e0338026821b56dc0134105a99e009a081d511004d03de4cc802681eb456c01340f1913e009a076d145004d039689a802681c7361c01340db8d22185a06bc5fb004d03562fc802681a317dc01340cd8d02009a063c67f004d02d633e80268167199c01340ab8cc6) (ReplayFast.packedGroup 5 0x4c4c00f86dd0dca239402b8383002233e405380191af1007e004800300d200e402380fb00d604c40b783030026000400e933305b60c9400f8023015201b4097855b03550076004800586c202dc0054003800a0004009836106ae00742d8887f000605c200ec005000200840e68098800b0014012801d03c6161200ec005004a002406080d5003a4ccc00080cb02a206ac199880f0053287411d40258002004c04c8a2c800b007400987588003004c0168d8b004a00b401580090326011c0ca8001000a000c014802e805b009400280030012011c015801526664b0ca0f80b3011e034c0168195005f00240728116805b507c00f8009258602cc00181c90d2e0d6c1a28153215500ae009800900d2078c0068047000a36ec371806700c20eac07d80f92c2e0bfc28b80b3084a047c27084d7057a05d2014c009008e005400980d5008a057471d40158c7e191c00480151396033a00ac015003b004c5154015802a0024099804c802b004c00e80150186073400ec009008e18fc3238637002600a4045801d02a900a600480470c7e18dc009802906020bfc515815f021900a60048159002628ac1c39333011a06bc1a283ee804b004c0b5401581ce48d2009c013002a103400a801303c615ec9748d53002a004c0f1857b001a4ba408c833b001203e405984fd004a020485f806901aa0454023812102da00cc04585d52c2e10ac1c28029064e14e40eb896f00562fcc0f98cb4805707ac41c883d2aba231c20240298026005400481e30af60034974816d2c2e08f2012c013002a020400690bf0012009401b80f90a2e02cc0b14025839a0052010c1c900060d5c34b40158082004e0098021004a00a40028ff5005600542ad402b81ce00aa00ac02901ce00243a480c7002a02bc31b80488057002407280ae804b0734010c02103c64ba401540218026002401080251c4a00b401781ab0ab6021c0128021005e38940d58013005a156c0e094ed00120334032810d28fe02b449f8db714e900be9998012805b00240ac802a804b00240128159040d0096004871501c601d44c74021801203c47128009002600fc00bc16f02b1004e73681cd00263fd40048103002e00142ad4017801202cc00ac009032a03d404c80c70052008404b40139cda001400980171c4a06cc1ab8dc08027053400480510002048c164818f010a002401281090026155438a82a112ca24dc068804280270b24004802d001704cc3a140098016078c004400d8aba0032004c00b0aba0024006c0bd03ee056a004c00d0016005485f800925ca073401d81ac801b4ba4004c00b039a002c00680150aba0b1c85f803d006e)) (q (ReplayFast.packedGroup 3 0x3cc07740058006002400680f90166020485f80370a2e058c0428001280213f400d8091000a05a408880a519ee292c045806b02ca04dc31d85d50b5a044c25a82db0e060c9c17b800b127a165c0ed86eb0cbe01da005c001000600dca0080910012020400690bf0a2e066c00281690222029467b80df10a1001600480b08007078c001800128020eaa001c0010012078c2c281291c665672000c003001200e418180010062002a000c0131456000c0008009000a003c0098d70801f0024001806901fa00040018009008e03ec03580d1001e0c0c009801d01920d143f4803901c604e402c808526661c7c00a842501ee) (q (ReplayFast.packedGroup 2 0xc103400180060004004819f0009002e00080090312061c09d81ff000206240c380d90fa100160ac83030191000e00080090016000c18d80528007000400180f90012037c00280ed0166020400d8507008e055c014400b8006003407c800901be001401b851700023a9c0d8810b09ae260ca99804701ae) (ReplayFast.packedGroup 0 0x3800100120d0401340018012002c00080d5002e053a000c00b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32327 : (runProg 6 (evenMask 217) (s32327,get4 s32327 0) p32327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s32327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z4606,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1919 u109 109),Z5567,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2703,(R Z6968 u47 47),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z182 1),Z3789,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,(R Z4814 u78 78),Z1178,Z1178⟩,⟨Z2059,Z5745,Z2059,Z2059⟩,⟨(R u117 Z2835 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4040 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5072 u63 63) u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2245,Z5857,Z2245,Z2245⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7460 u64 64) u128 128),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4400,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1700 65),Z5264,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3352,(R Z7693 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4689 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R Z5583 u63 63),Z1965,Z1965⟩,⟨(R u53 Z2726 53),(R Z7018 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3830,Z250,Z250⟩,⟨Z1218,(R Z4846 u78 78),Z1218,Z1218⟩,⟨Z2081,(R Z5771 u106 106),Z2081,Z2081⟩,⟨(R Z2883 u64 64),Z7259,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4145 u86 86),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1497,(R Z5142 u86 86),Z1497,Z1497⟩,⟨Z2285,Z5990,Z2285,Z2285⟩,⟨Z3060,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z748 79),(R Z4473 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1764 u106 106),(R Z5284 u63 63),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z6764,Z2581,Z2581⟩,⟨Z3417,(R Z7755 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3713,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4717 u63 63),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z5678,Z2004,Z2004⟩,⟨(R u117 Z2747 117),(R Z7064 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3873,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u90 Z1319 90),(R (R Z4866 u78 78) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2161 u46 46),(R (R Z5788 u63 63) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4188 u63 63) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5173 u86 86),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6438 u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3102,(R Z7601 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4537,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1816,Z5310,Z1816,Z1816⟩,⟨Z2645,Z6827,Z2645,Z2645⟩,⟨Z3471,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3756,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z4761 u78 78) u86 86),Z1135,Z1135⟩,⟨Z2030,(R Z5713 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2763 53),(R Z7134 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3994 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1342 27),(R Z4891 u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2225,(R Z5816 u63 63),Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u45 Z619 45),Z4246,(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u96 Z1644 96),Z5223,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6553 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4567 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5539,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2680,Z2680⟩,⟨Z3540,(R Z7834 u47 47),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4616,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R Z5571 u63 63),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2707,(R Z6979 u47 47),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z202 65),Z3795,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R Z4819 u78 78),Z1182,Z1182⟩,⟨Z2065,(R Z5749 u63 63),Z2065,Z2065⟩,⟨(R u117 Z2845 117),Z7217,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4045 u63 63) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5108 u86 86),Z1447,Z1447⟩,⟨Z2254,(R Z5861 u63 63),Z2254,Z2254⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7482 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4409,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1724,(R Z5268 u106 106),Z1724,Z1724⟩,⟨(R Z2506 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3359,(R (R Z7722 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z5653 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3837,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1235,(R Z4850 u78 78),Z1235,Z1235⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z5775 u106 106),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2901,(R (R Z7277 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z515 u15 15),(R Z4166 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1508,(R (R Z5148 u86 86) u106 106),Z1508,Z1508⟩,⟨(R Z2291 u106 106),(R (R Z6100 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),Z7576,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),Z4494,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,Z5296,Z1787,Z1787⟩,⟨Z2598,Z6781,Z2598,Z2598⟩,⟨Z3425,(R (R Z7763 u46 46) u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3721,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,Z4721,Z1077,Z1077⟩,⟨Z2010,Z5691,Z2010,Z2010⟩,⟨(R u117 Z2751 117),Z7076,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R u90 Z1326 90),(R Z4871 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2193,Z5799,Z2193,Z2193⟩,⟨(R u57 Z2928 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4206,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5177 u63 63) u86 86),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2433,(R Z6480 u46 46),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7617 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4544,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1825 4),Z5523,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z6840,Z2659,Z2659⟩,⟨Z3489,Z7810,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3761,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R Z4770 u78 78),Z1151,Z1151⟩,⟨Z2036,Z5718,Z2036,Z2036⟩,⟨(R u117 Z2784 117),(R Z7142 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4010 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1347 27),(R Z4896 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2232,(R Z5842 u63 63),Z2232,Z2232⟩,⟨Z2946,(R Z7419 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4252 u63 63),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5228,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6588 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3260 u128 128),(R Z7663 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4574 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1862 68),(R Z5545 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2689,Z6907,Z2689,Z2689⟩,⟨Z3548,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4672 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),Z5575,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2714,(R (R Z6991 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R Z4823 u78 78),Z1192,Z1192⟩,⟨Z2071,(R Z5754 u106 106),Z2071,Z2071⟩,⟨Z2859,(R (R Z7237 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4121 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u61 61),(R Z5113 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2264,(R Z5865 u63 63),Z2264,Z2264⟩,⟨(R u121 Z3026 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4414,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1735,(R Z5274 u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6732,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨Z1975,(R Z5663 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4856 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2125 121),(R Z5780 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R (R Z7287 u46 46) u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z548 4),(R Z4173 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5158 u86 86),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6254,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3088,(R Z7584 u46 46),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z756 79),Z4502,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1799,(R Z5302 u63 63),Z1799,Z1799⟩,⟨Z2608,Z6791,Z2608,Z2608⟩,⟨Z3441,Z7777,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R Z4729 u63 63),Z1093,Z1093⟩,⟨Z2020,Z5702,Z2020,Z2020⟩,⟨(R u53 Z2755 53),Z7096,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3895 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1330 90),(R (R Z4875 u63 63) u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2213,Z5808,Z2213,Z2213⟩,⟨(R u121 Z2932 121),(R Z7358 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1599 79),(R (R Z5182 u63 63) u86 86),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2437 79),Z6494,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7627 u46 46) u47 47),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4550 u63 63),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),Z5528,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,(R (R Z6847 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3527,Z7821,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z4775 u78 78),Z1158,Z1158⟩,⟨Z2045,Z5734,Z2045,Z2045⟩,⟨(R u53 Z2807 53),(R Z7160 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4024 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1358 27),(R (R Z4900 u63 63) u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2236,Z5847,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z7431 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,Z4380,Z657,Z657⟩,⟨(R (R u96 Z1658 96) u128 128),Z5232,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2484,(R (R Z6626 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3319,(R Z7674 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z917,(R Z4582 u106 106),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z5549 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,(R (R Z6931 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3577,(R (R Z7848 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z4681,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5579,Z1961,Z1961⟩,⟨Z2718,(R (R Z7008 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z219 65),Z3826,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R Z4840 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2077,(R Z5759 u106 106),Z2077,Z2077⟩,⟨Z2878,(R (R Z7247 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z453,(R Z4134 u86 86),Z453,Z453⟩,⟨(R Z1473 u61 61),(R Z5135 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R Z7527 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4419 u63 63),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1750,Z5280,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,Z7746,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4708 u63 63),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1990,(R (R Z5671 u63 63) u106 106),Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3862,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z4861 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R Z5784 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),Z7297,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4181 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5162 u86 86),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2388,Z6362,Z2388,Z2388⟩,⟨Z3098,(R Z7594 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4512 u63 63),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1808,(R Z5306 u63 63),Z1808,Z1808⟩,⟨Z2623,(R Z6814 u46 46),Z2623,Z2623⟩,⟨Z3454,(R Z7787 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4754 u78 78) u86 86),Z1101,Z1101⟩,⟨Z2026,(R Z5707 u63 63),Z2026,Z2026⟩,⟨(R u53 Z2759 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3978 u78 78) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1337 90),(R Z4887 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2220,Z5812,Z2220,Z2220⟩,⟨(R u121 Z2936 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4238,Z599,Z599⟩,⟨(R u96 Z1637 96),(R (R Z5189 u63 63) u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2447 79),Z6538,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7642 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4562 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),Z5533,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,(R (R Z6873 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3534,(R (R Z7826 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3783,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z4780 u78 78),Z1167,Z1167⟩,⟨Z2053,Z5740,Z2053,Z2053⟩,⟨(R u53 Z2819 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4034 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1403 27),(R Z5059 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2240,(R Z5851 u63 63),Z2240,Z2240⟩,⟨(R u121 Z2974 121),(R Z7449 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z664,Z4388,Z664,Z664⟩,⟨(R u65 Z1689 65),(R Z5257 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,(R Z6673 u46 46),Z2491,Z2491⟩,⟨Z3337,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z940,(R (R Z4588 u63 63) u106 106),Z940,Z940⟩,⟨(R u117 Z1903 117),Z5555,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,(R (R Z6945 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3586,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),Z4610,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨Z2704,(R (R Z6970 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z186 1),Z3791,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R Z4815 u78 78),Z1179,Z1179⟩,⟨Z2060,(R Z5746 u63 63),Z2060,Z2060⟩,⟨(R u117 Z2836 117),Z7191,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4041 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5103 u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2247,Z5858,Z2247,Z2247⟩,⟨Z2999,(R Z7464 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z732 79),Z4402,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,Z5265,Z1706,Z1706⟩,⟨(R Z2503 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3353,(R (R Z7696 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4690 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z5584,Z1966,Z1966⟩,⟨(R u53 Z2728 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3831,Z251,Z251⟩,⟨(R u96 Z1226 96),(R Z4847 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2082,(R Z5772 u106 106),Z2082,Z2082⟩,⟨(R Z2885 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4150 u86 86) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1498,(R Z5145 u86 86),Z1498,Z1498⟩,⟨Z2287,(R (R Z6026 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3066,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u79 Z749 79),(R Z4474 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,⟨Z3420,(R (R Z7758 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3716,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4718 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,(R Z5679 u63 63),Z2005,Z2005⟩,⟨(R u117 Z2748 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3874,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u90 Z1320 90),(R (R (R Z4867 u63 63) u78 78) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2162 u46 46),Z5796,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),Z7321,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4197,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1583 96),(R Z5174 u86 86),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6446 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4539,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1817,(R Z5311 u63 63),Z1817,Z1817⟩,⟨Z2648,(R (R Z6828 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3472,(R (R Z7796 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3758,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R (R Z4762 u78 78) u86 86),Z1137,Z1137⟩,⟨Z2032,(R Z5714 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2780 117),Z7135,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3996 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1343 27),(R (R Z4893 u63 63) u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2226,Z5838,Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4248,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1646 96),Z5224,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z6565 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3254,(R Z7656 u46 46),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z851 65),(R Z4569 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z5540,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,(R (R Z6883 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3543,(R (R Z7836 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4617 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,Z5572,Z1947,Z1947⟩,⟨Z2709,(R (R Z6981 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z206 65),Z3799,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1183,(R Z4820 u78 78),Z1183,Z1183⟩,⟨Z2067,Z5750,Z2067,Z2067⟩,⟨(R u117 Z2846 117),Z7221,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4046 u63 63) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,(R Z5109 u86 86),Z1450,Z1450⟩,⟨Z2258,(R Z5862 u63 63),Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R (R Z7483 u46 46) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4410,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1726,(R Z5270 u106 106),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6716,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3372,(R (R Z7726 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4698,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3839,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4852 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5776 u106 106),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2904,(R Z7280 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z526 79),(R Z4169 u86 86),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1509,(R (R Z5150 u86 86) u106 106),Z1509,Z1509⟩,⟨(R Z2292 u106 106),Z6194,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4497,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,(R Z5297 u63 63),Z1788,Z1788⟩,⟨Z2599,Z6783,Z2599,Z2599⟩,⟨Z3427,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3722,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1087,Z4722,Z1087,Z1087⟩,⟨Z2011,(R Z5692 u63 63),Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R Z7078 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1327 90),(R Z4872 u78 78),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7342 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z581 68),Z4210,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u79 Z1593 79),(R Z5178 u86 86),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u79 Z2434 79),(R (R Z6489 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7622 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4545,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1827 4),Z5525,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z6844 u46 46),Z2660,Z2660⟩,⟨Z3495,(R (R Z7811 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,(R Z4772 u78 78),Z1153,Z1153⟩,⟨Z2038,Z5719,Z2038,Z2038⟩,⟨(R u117 Z2785 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4012 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1349 27),(R (R Z4897 u63 63) u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2233,Z5843,Z2233,Z2233⟩,⟨(R u57 Z2947 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4374,Z653,Z653⟩,⟨(R (R u96 Z1655 96) u128 128),Z5229,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6594,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3261 u128 128),Z7665,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u90 Z899 90),(R Z4577 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1863 68),(R Z5546 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z6910,Z2690,Z2690⟩,⟨Z3550,(R (R Z7842 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4673,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,(R Z5576 u63 63),Z1952,Z1952⟩,⟨Z2715,(R Z6997 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R Z4824 u78 78),Z1195,Z1195⟩,⟨Z2072,(R Z5755 u106 106),Z2072,Z2072⟩,⟨Z2869,Z7238,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R Z4122 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),(R (R Z5114 u63 63) u86 86),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2266,Z5866,Z2266,Z2266⟩,⟨(R u121 Z3027 121),Z7499,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4416,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1736,(R Z5275 u106 106),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7735,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4705 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R Z5668 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z7038,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3859,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4857 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5781 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2909 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4176 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5159 u86 86),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6310,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3092,(R (R Z7587 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z757 79),Z4506,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1802,Z5303,Z1802,Z1802⟩,⟨Z2610,(R (R Z6792 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3443,(R (R Z7781 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R Z4730 u63 63),Z1098,Z1098⟩,⟨Z2021,(R Z5704 u63 63),Z2021,Z2021⟩,⟨(R u53 Z2756 53),(R Z7103 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3902 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1331 90),(R Z4884 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2215 u47 47),Z5809,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2933 121),(R Z7359 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4226,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1633 96),(R Z5183 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2444,(R Z6520 u46 46),Z2444,Z2444⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z811,(R Z4552 u63 63),Z811,Z811⟩,⟨(R u4 Z1834 4),Z5529,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,(R Z6853 u47 47),Z2665,Z2665⟩,⟨Z3530,(R (R Z7822 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z4777 u78 78),Z1160,Z1160⟩,⟨Z2047,Z5735,Z2047,Z2047⟩,⟨(R u53 Z2809 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,(R Z4025 u78 78),Z384,Z384⟩,⟨(R u27 Z1363 27),(R Z4901 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2237,Z5848,Z2237,Z2237⟩,⟨(R u57 Z2952 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z658,(R Z4382 u106 106),Z658,Z658⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨Z2485,(R (R Z6652 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3323,(R (R Z7677 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z4585 u63 63) u106 106),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5550 u63 63) u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2694,Z6934,Z2694,Z2694⟩,⟨Z3579,(R (R Z7849 u46 46) u47 47),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z4682,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,(R Z5580 u63 63),Z1962,Z1962⟩,⟨(R u53 Z2722 53),(R Z7013 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3827,Z228,Z228⟩,⟨Z1215,(R Z4842 u78 78),Z1215,Z1215⟩,⟨Z2078,(R (R Z5760 u63 63) u106 106),Z2078,Z2078⟩,⟨(R Z2880 u64 64),Z7248,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4136 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1476,(R (R Z5137 u63 63) u86 86),Z1476,Z1476⟩,⟨Z2275,(R Z5870 u63 63),Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z7528 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4420 u63 63),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1760 u106 106),Z5281,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,(R (R Z6747 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3412,(R (R Z7747 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3708,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4713,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1998 u47 47),Z5673,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2743 117),Z7053,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3863,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u90 Z1315 90),(R (R Z4863 u78 78) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2158 u46 46),(R (R Z5785 u63 63) u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),Z7301,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4182 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5163 u86 86),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u109 109),Z6370,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3099 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4514 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1813,Z5307,Z1813,Z1813⟩,⟨Z2634,Z6816,Z2634,Z2634⟩,⟨Z3456,Z7789,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3738,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1129,(R (R Z4757 u78 78) u86 86),Z1129,Z1129⟩,⟨Z2027,(R Z5708 u106 106),Z2027,Z2027⟩,⟨(R u53 Z2760 53),(R Z7124 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3980 u78 78) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1338 90),(R (R Z4888 u63 63) u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2221,(R Z5813 u63 63),Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z607,Z4241,Z607,Z607⟩,⟨(R u96 Z1638 96),(R Z5190 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2448 u109 109),Z6542,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3205 u128 128),(R Z7648 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4563 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5535,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R (R Z6877 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3536,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨Z1174,(R Z4781 u78 78),Z1174,Z1174⟩,⟨Z2055,(R Z5742 u63 63),Z2055,Z2055⟩,⟨(R u53 Z2822 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4036 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u27 Z1404 27),(R Z5064 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2241,(R Z5852 u63 63),Z2241,Z2241⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7451,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z666,Z4396,Z666,Z666⟩,⟨(R u65 Z1692 65),(R Z5258 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,(R (R Z6685 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3339,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z956,Z4595,Z956,Z956⟩,⟨(R u117 Z1907 117),Z5556,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,(R (R Z6958 u64 64) u128 128),Z2699,Z2699⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z4611,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,Z5569,Z1925,Z1925⟩,⟨Z2705,Z6976,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z192 1),Z3792,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1180,(R (R Z4816 u78 78) u106 106),Z1180,Z1180⟩,⟨Z2061,Z5747,Z2061,Z2061⟩,⟨(R u117 Z2843 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4042 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),(R Z5104 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,(R Z5859 u63 63),Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z7470 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4406,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R Z2504 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3355,Z7699,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4691 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z5585 u63 63),Z1968,Z1968⟩,⟨(R u53 Z2729 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3833,Z254,Z254⟩,⟨(R u96 Z1228 96),(R (R Z4848 u63 63) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,(R (R Z5773 u63 63) u106 106),Z2083,Z2083⟩,⟨Z2895,Z7273,Z2895,Z2895⟩⟩,⟨⟨Z493,(R Z4154 u86 86),Z493,Z493⟩,⟨Z1499,(R Z5146 u86 86),Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z6062,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R Z7574 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z750 79),Z4478,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5294,Z1770,Z1770⟩,⟨Z2583,(R Z6775 u46 46),Z2583,Z2583⟩,⟨Z3422,(R Z7759 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3718,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4719 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,Z5688,Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z7071,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3875,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u90 Z1322 90),(R Z4869 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z7322,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5175 u86 86),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6448 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),Z7610,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4540,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1818,(R Z5312 u63 63),Z1818,Z1818⟩,⟨Z2649,(R Z6835 u46 46),Z2649,Z2649⟩,⟨Z3473,(R Z7800 u47 47),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3759,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1143,(R (R Z4765 u78 78) u86 86),Z1143,Z1143⟩,⟨Z2033,(R Z5715 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2781 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4002 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1344 27),(R Z4894 u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2228,Z5839,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4249 u63 63),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1649 96),(R Z5225 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z864,(R Z4570 u106 106),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z5541 u63 63),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R Z6898 u47 47),Z2683,Z2683⟩,⟨Z3545,(R (R Z7837 u46 46) u47 47),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4618 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),Z5573,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2710,Z6985,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R Z4821 u78 78),Z1186,Z1186⟩,⟨Z2068,(R Z5751 u63 63),Z2068,Z2068⟩,⟨(R u117 Z2847 117),(R Z7223 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4047 u63 63) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,(R Z5110 u86 86),Z1455,Z1455⟩,⟨Z2259,Z5863,Z2259,Z2259⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4412,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1729,(R Z5271 u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,(R (R Z7727 u46 46) u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4701,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z5660,Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3840,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4854 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5777 u106 106),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R Z2906 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4170 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1510,(R (R Z5154 u86 86) u106 106),Z1510,Z1510⟩,⟨Z2293,(R Z6220 u46 46),Z2293,Z2293⟩,⟨Z3076,Z7578,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z754 79),Z4498,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z5299,Z1789,Z1789⟩,⟨Z2602,(R Z6789 u46 46),Z2602,Z2602⟩,⟨Z3428,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1088,(R Z4726 u63 63),Z1088,Z1088⟩,⟨Z2012,(R Z5697 u63 63),Z2012,Z2012⟩,⟨Z2753,Z7080,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1328 90),(R Z4873 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2210 u47 47),(R Z5801 u63 63),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7349 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4212,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1594,(R Z5179 u86 86),Z1594,Z1594⟩,⟨Z2435,(R (R Z6490 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3158,(R Z7623 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4548,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1828 4),Z5526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R Z6845 u47 47),Z2661,Z2661⟩,⟨Z3501,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z4773 u78 78),Z1155,Z1155⟩,⟨Z2040,Z5722,Z2040,Z2040⟩,⟨(R u117 Z2787 117),Z7150,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4014 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1352 27),(R Z4898 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2234,Z5844,Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z7428,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,Z4376,Z654,Z654⟩,⟨(R (R u96 Z1656 96) u128 128),Z5230,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2481,(R (R Z6597 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3263,(R (R Z7666 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u90 Z905 90),(R Z4578 u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1864 68),(R Z5547 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,(R Z6914 u47 47),Z2691,Z2691⟩,⟨Z3574,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨Z2716,(R (R Z7000 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z214 65),Z3809,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R (R Z4825 u63 63) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,(R Z5757 u106 106),Z2073,Z2073⟩,⟨Z2871,Z7242,Z2871,Z2871⟩⟩,⟨⟨Z440,(R Z4124 u86 86),Z440,Z440⟩,⟨(R Z1471 u61 61),(R Z5129 u86 86),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2267,(R Z5867 u63 63),Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R Z7508 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4417 u63 63),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1739,(R (R Z5276 u63 63) u106 106),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6738,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7737 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4706 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z5669 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z7042,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3860,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4858 u63 63) u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2138,(R (R Z5782 u63 63) u106 106),Z2138,Z2138⟩,⟨(R Z2910 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4177 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R Z5160 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6345 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3093,Z7588,Z3093,Z3093⟩⟩,⟨⟨Z758,(R Z4509 u63 63),Z758,Z758⟩,⟨Z1803,Z5304,Z1803,Z1803⟩,⟨Z2611,(R (R Z6805 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3446,(R Z7783 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3733,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1099,(R Z4731 u63 63),Z1099,Z1099⟩,⟨Z2024,Z5705,Z2024,Z2024⟩,⟨(R u53 Z2757 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3963,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1335 90),(R Z4885 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2216,(R Z5810 u63 63),Z2216,Z2216⟩,⟨(R u121 Z2934 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1634 96),(R (R Z5186 u63 63) u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u79 Z2445 79),(R (R Z6530 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4554 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z5530,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R (R Z6855 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3531,(R Z7823 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,(R Z4778 u78 78),Z1162,Z1162⟩,⟨Z2050,Z5736,Z2050,Z2050⟩,⟨(R u53 Z2810 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R Z4029 u78 78),Z387,Z387⟩,⟨(R u27 Z1367 27),(R (R Z4902 u63 63) u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2238,(R Z5849 u63 63),Z2238,Z2238⟩,⟨(R u57 Z2954 57),(R Z7440 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,(R Z4384 u106 106),Z660,Z660⟩,⟨(R u1 Z1663 1),(R Z5234 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z6657 u46 46),Z2487,Z2487⟩,⟨Z3331,(R (R Z7681 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u27 Z928 27),(R (R Z4586 u63 63) u106 106),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5552,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2695,Z6940,Z2695,Z2695⟩,⟨Z3583,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4683,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5581,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z7014,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,Z3828,Z248,Z248⟩,⟨(R u96 Z1216 96),(R Z4843 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2079,(R Z5769 u106 106),Z2079,Z2079⟩,⟨(R Z2881 u64 64),(R Z7253 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z462,(R Z4141 u86 86),Z462,Z462⟩,⟨Z1495,(R (R Z5138 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2276,(R Z5871 u63 63),Z2276,Z2276⟩,⟨(R Z3050 u91 91),(R (R Z7530 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z746 79),Z4470,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1761,Z5282,Z1761,Z1761⟩,⟨Z2574,(R Z6760 u46 46),Z2574,Z2574⟩,⟨Z3413,(R Z7750 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z4714,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),Z5676,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2744 117),Z7058,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3866,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u90 Z1316 90),(R (R Z4864 u78 78) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2159 u46 46),(R Z5786 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),(R Z7303 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4185 u63 63) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1564 27),(R (R Z5164 u63 63) u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6398 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3100 u128 128),Z7598,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4520,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1814,Z5308,Z1814,Z1814⟩,⟨Z2635,Z6821,Z2635,Z2635⟩,⟨Z3469,(R (R Z7790 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1132,Z1132⟩,⟨Z2028,(R Z5710 u106 106),Z2028,Z2028⟩,⟨(R u53 Z2761 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3982 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1339 90),(R Z4889 u78 78),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2222,Z5814,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4242,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u96 Z1640 96),(R (R Z5191 u63 63) u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z6546,Z2454,Z2454⟩,⟨(R Z3206 u128 128),(R Z7649 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4565 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5537,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2673,(R (R Z6878 u46 46) u47 47),Z2673,Z2673⟩,⟨Z3538,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,(R Z4782 u78 78),Z1176,Z1176⟩,⟨Z2056,Z5743,Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z7178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4037 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5066 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,Z4397,Z669,Z669⟩,⟨(R u65 Z1694 65),Z5259,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R (R Z6686 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3341,(R (R Z7687 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z964 u91 91),Z4599,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z5557,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,Z6964,Z2700,Z2700⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3603,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,Z4612,Z970,Z970⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨Z2706,(R Z6978 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z193 1),Z3793,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1181,(R Z4817 u78 78),Z1181,Z1181⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨(R u117 Z2844 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4044 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),(R Z5106 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2252,Z5860,Z2252,Z2252⟩,⟨(R u57 Z3002 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4408,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1720,(R Z5267 u63 63),Z1720,Z1720⟩,⟨(R Z2505 u128 128),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3357,(R (R Z7704 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4692 u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R Z5586 u63 63),Z1970,Z1970⟩,⟨(R u53 Z2731 53),(R Z7028 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z258,Z3835,Z258,Z258⟩,⟨(R Z1231 u86 86),(R (R Z4849 u78 78) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2086 57),(R Z5774 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,(R Z7275 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u27 Z509 27),(R Z4165 u86 86),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1500,(R (R Z5147 u63 63) u86 86),Z1500,Z1500⟩,⟨(R Z2290 u106 106),(R (R Z6098 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),(R Z7575 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z4489,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5295,Z1782,Z1782⟩,⟨Z2585,(R (R Z6778 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3424,(R (R Z7762 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4720 u63 63),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2009,Z5689,Z2009,Z2009⟩,⟨(R u117 Z2750 117),Z7072,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨(R u90 Z1325 90),(R Z4870 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2191,Z5798,Z2191,Z2191⟩,⟨(R u57 Z2927 57),(R Z7328 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4200,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),(R Z5176 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2432,(R Z6478 u46 46),Z2432,Z2432⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7613,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4542,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1822 4),Z5521,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,(R (R Z6838 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3488,(R Z7805 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3760,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R (R (R Z4767 u63 63) u78 78) u86 86),Z1146,Z1146⟩,⟨Z2035,(R (R Z5716 u63 63) u106 106),Z2035,Z2035⟩,⟨(R u117 Z2782 117),(R Z7141 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1346 27),(R Z4895 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7412,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4250 u63 63),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1653 96),Z5226,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3259 u128 128),Z7662,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4573 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1860 68),(R Z5544 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,(R (R Z6900 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3546,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4663,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),Z5574,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2713,Z6986,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,(R Z4822 u78 78),Z1189,Z1189⟩,⟨Z2070,(R Z5752 u63 63),Z2070,Z2070⟩,⟨(R u117 Z2848 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4048 u63 63) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5112 u86 86),Z1461,Z1461⟩,⟨Z2261,Z5864,Z2261,Z2261⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4413,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1734,(R Z5273 u106 106),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3375,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4702,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z5662 u63 63),Z1974,Z1974⟩,⟨(R u117 Z2737 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3854,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4855 u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u121 Z2123 121),(R (R Z5778 u63 63) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R Z7283 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4172 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1520,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1520,Z1520⟩,⟨(R Z2294 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3086,Z7582,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z755 79),Z4501,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1793,Z5301,Z1793,Z1793⟩,⟨Z2607,(R Z6790 u47 47),Z2607,Z2607⟩,⟨Z3430,(R (R Z7768 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1090,(R Z4728 u63 63),Z1090,Z1090⟩,⟨Z2014,(R Z5701 u63 63),Z2014,Z2014⟩,⟨(R u53 Z2754 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1329 90),(R Z4874 u78 78),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2212 u47 47),(R Z5806 u63 63),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2931 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4214 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u79 Z1595 79),(R Z5180 u86 86),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2436 79),(R (R Z6492 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7626 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4549 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),Z5527,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6846,Z2662,Z2662⟩,⟨Z3505,(R Z7820 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R (R Z4774 u78 78) u106 106),Z1156,Z1156⟩,⟨Z2044,(R Z5724 u63 63),Z2044,Z2044⟩,⟨Z2806,(R Z7155 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4016 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1353 27),(R Z4899 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨(R u57 Z2949 57),(R Z7430 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z655,Z4378,Z655,Z655⟩,⟨(R (R u96 Z1657 96) u128 128),Z5231,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2482,(R (R Z6598 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3317,(R (R Z7672 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z913 u86 86),(R Z4579 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1871,(R Z5548 u106 106),Z1871,Z1871⟩,⟨Z2692,(R (R Z6916 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3575,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4677,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z5578,Z1959,Z1959⟩,⟨Z2717,(R Z7005 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R Z4838 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R Z5758 u106 106),Z2076,Z2076⟩,⟨Z2875,(R Z7244 u46 46),Z2875,Z2875⟩⟩,⟨⟨Z447,(R Z4133 u86 86),Z447,Z447⟩,⟨(R Z1472 u61 61),(R Z5132 u86 86),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2273,(R Z5868 u63 63),Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R Z7511 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4418 u63 63),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1744,Z5278,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R (R Z7740 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4707 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z5670 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R Z7049 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3861,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z4859 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5783 u106 106),Z2151,Z2151⟩,⟨(R Z2911 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4178 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 Z1533 90),(R Z5161 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6346 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3094,(R Z7593 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z773,(R Z4510 u63 63),Z773,Z773⟩,⟨Z1805,Z5305,Z1805,Z1805⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,⟨Z3451,(R (R Z7786 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R Z4732 u63 63),Z1100,Z1100⟩,⟨Z2025,(R Z5706 u63 63),Z2025,Z2025⟩,⟨(R u53 Z2758 53),Z7116,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3970 u63 63),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1336 90),(R Z4886 u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2219,Z5811,Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R Z7366 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4234,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1635 96),(R Z5187 u86 86),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u79 Z2446 79),Z6534,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7632 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4555 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R Z5531 u63 63),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6861,Z2667,Z2667⟩,⟨Z3533,(R Z7824 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3782,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z4779 u78 78),Z1165,Z1165⟩,⟨Z2052,(R Z5737 u63 63),Z2052,Z2052⟩,⟨(R u53 Z2818 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R Z4903 u63 63) u78 78),Z1394,Z1394⟩,⟨Z2239,Z5850,Z2239,Z2239⟩,⟨(R u121 Z2973 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z663,Z4386,Z663,Z663⟩,⟨(R u1 Z1668 1),Z5249,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,(R (R Z6670 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3335,(R Z7683 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4587 u63 63) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1900 117),Z5554,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,(R Z6942 u46 46),Z2697,Z2697⟩,⟨Z3585,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,Z5582,Z1964,Z1964⟩,⟨(R u53 Z2725 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨(R u96 Z1217 96),(R Z4845 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2080,(R Z5770 u106 106),Z2080,Z2080⟩,⟨Z2882,(R (R Z7256 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z464 u26 26),(R Z4142 u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1496,(R Z5141 u86 86),Z1496,Z1496⟩,⟨Z2278,(R Z5872 u63 63),Z2278,Z2278⟩,⟨Z3052,(R (R Z7538 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z747 79),Z4472,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u106 106),Z5283,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,(R (R Z6763 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3415,(R (R Z7753 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3712,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z4716,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),Z5677,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2745 117),Z7062,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,Z3868,Z317,Z317⟩,⟨(R u90 Z1317 90),(R (R Z4865 u78 78) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2160,(R (R Z5787 u63 63) u106 106),Z2160,Z2160⟩,⟨(R u57 Z2920 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4186 u63 63) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1581 96),(R Z5172 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6410,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),Z7599,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4536,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1815,(R Z5309 u63 63),Z1815,Z1815⟩,⟨Z2639,(R Z6826 u47 47),Z2639,Z2639⟩,⟨Z3470,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z4759 u78 78) u86 86),Z1134,Z1134⟩,⟨Z2029,(R Z5711 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2762 53),(R Z7133 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3984 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1340 90),(R Z4890 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2224,(R Z5815 u63 63),Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u45 Z618 45),Z4245,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u96 Z1643 96),(R (R Z5192 u63 63) u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,Z6550,Z2472,Z2472⟩,⟨(R Z3207 u128 128),Z7650,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4566 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5538,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3539,(R (R Z7832 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z4783 u63 63) u78 78),Z1177,Z1177⟩,⟨Z2058,Z5744,Z2058,Z2058⟩,⟨(R u117 Z2834 117),(R Z7184 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5067 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2243,(R Z5856 u63 63),Z2243,Z2243⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7458 u47 47),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4398,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),Z5263,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R (R Z6688 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨Z966,Z4604,Z966,Z966⟩,⟨(R u117 Z1913 117),(R Z5558 u63 63),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2701,(R Z6967 u46 46),Z2701,Z2701⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32327 ok32327)
