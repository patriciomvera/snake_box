import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23111 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135024762163740679) (lf 90117) (lf 90117)) (node (lf 15906250893) (lf 1080983764853358682) (lf 15906250893) (lf 15906250893)) (node (lf 119311374549144) (lf 1153006176531857422) (lf 119311374549144) (lf 119311374549144)) (lf 17249050865)) (node (node (lf 1646745) (lf 963865983540903982) (lf 1646745) (lf 1646745)) (node (lf 34638307581975) (lf 1022425976594284558) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563847118798918) (lf 972859988789952534) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 14429659287) (lf 9371981917422762115126) (lf 14429659287) (lf 14429659287)) (node (lf 98531217785703672605851654) (lf 127558583386144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974509) (lf 990906278237405220) (lf 1974509) (lf 1974509)) (lf 3457393)) (node (node (lf 12013854883) (lf 9298122895628379537484) (lf 12013854883) (lf 12013854883)) (node (lf 131955422757064) (lf 124807723647038) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 936857587298123844) (lf 2007157) (lf 2007157)) (lf 102263641718842))) (node (node (node (lf 1204359) (lf 8926462052) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 131949449314404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8389369947) (lf 78069486813198) (lf 8389369947) (lf 8389369947)) (lf 3178765)) (node (node (lf 1207006482449645572) (lf 981880384332185646) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1515577) (lf 1022424877485293588) (lf 1515577) (lf 1515577)) (node (lf 66528037642341) (lf 140747555192854) (lf 66528037642341) (lf 66528037642341)) (lf 3342663)) (node (node (lf 12416393367) (lf 981886979388588090) (lf 12416393367) (lf 12416393367)) (node (lf 7047028805) (lf 1022413883576811558) (lf 7047028805) (lf 7047028805)) (node (lf 17114734831) (lf 1044949473900167206) (lf 17114734831) (lf 17114734831)) (lf 3219847)) (node (node (lf 127005875314855) (lf 9371981929517390020684) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698569875) (lf 1022438074980466758) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 140752254009436) (lf 7986798647) (lf 7986798647)) (lf 1144016568994218042))) (node (node (node (lf 1351813) (lf 139646433427461) (lf 1351813) (lf 1351813)) (node (lf 1450159) (lf 16845135932) (lf 1450159) (lf 1450159)) (node (lf 6376054863) (lf 6789077440436839301140) (lf 6376054863) (lf 6376054863)) (lf 3277079)) (node (node (lf 3288473615) (lf 1144009971320422446) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 1022425977131155478) (lf 8389107771) (lf 8389107771)) (node (lf 909421) (lf 828759092217905184) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 12550627475) (lf 8855419042361449857082) (lf 12550627475) (lf 12550627475)) (node (lf 13758980291) (lf 124808529838128) (lf 13758980291) (lf 13758980291)) (node (lf 141303419117745) (lf 990906279579582520) (lf 141303419117745) (lf 141303419117745)) (lf 819750798753185838)) (node (node (lf 7046766629) (lf 1144034160575987790) (lf 7046766629) (lf 7046766629)) (node (lf 990910679371776148) (lf 17181925584) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072827) (lf 1135019265344110668))) (node (node (node (lf 335897) (lf 7896044228741662457902) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 138002669076492) (lf 12550824099) (lf 12550824099)) (node (lf 193520355475544) (lf 8560117993903508357140) (lf 193520355475544) (lf 193520355475544)) (lf 3227943)) (node (node (lf 5570224147) (lf 1135007169977630774) (lf 5570224147) (lf 5570224147)) (node (lf 13356277955) (lf 124805575901216) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 122059750096928) (lf 1958115) (lf 1958115)) (lf 3457381)) (node (node (lf 10403111055) (lf 1135009369001230394) (lf 10403111055) (lf 10403111055)) (node (lf 130306155323533) (lf 107758783856700) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 122059750096956) (lf 679987) (lf 679987)) (lf 1144009971790233646)) (node (node (lf 3959808043) (lf 981902374564741206) (lf 3959808043) (lf 3959808043)) (node (lf 122610110881991) (lf 936838891842076684) (lf 122610110881991) (lf 122610110881991)) (lf 2089087) (lf 139646903238734)))) (node (node (node (node (lf 548871) (lf 1035947770123173978) (lf 548871) (lf 548871)) (node (lf 129754184630412) (lf 1035947769116541018) (lf 129754184630412) (lf 129754184630412)) (node (lf 50033349713947) (lf 1153011674090078222) (lf 50033349713947) (lf 50033349713947)) (lf 3260675)) (node (node (lf 1006739467) (lf 95665565319214) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 1022438071222370318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 128108608413863) (lf 936838892513165334) (lf 128108608413863) (lf 128108608413863)) (lf 3309887)) (node (node (lf 1253401) (lf 1144014369366933558) (lf 1253401) (lf 1253401)) (node (lf 127008023060679) (lf 1022418281489170468) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1153049058962374692) (lf 1957999) (lf 1957999)) (lf 3391859)) (node (node (lf 6778298403) (lf 8855419052257054507084) (lf 6778298403) (lf 6778298403)) (node (lf 131955422724240) (lf 124809334456382) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566565) (lf 999913479773864006) (lf 8389566565) (lf 8389566565)) (lf 102263507681338))) (node (node (node (lf 1335435) (lf 1080990363332509798) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 139646433427556) (lf 131403519221903) (lf 131403519221903)) (node (lf 16980353243) (lf 140747018305550) (lf 16980353243) (lf 16980353243)) (lf 3162383)) (node (node (lf 1187981) (lf 1080959575597547566) (lf 1187981) (lf 1187981)) (node (lf 12416639129) (lf 138002669142036) (lf 12416639129) (lf 12416639129)) (node (lf 66527500738601) (lf 140751448227862) (lf 66527500738601) (lf 66527500738601)) (lf 3359055)) (node (node (lf 14564139161) (lf 102262635085882) (lf 14564139161) (lf 14564139161)) (node (lf 14564270279) (lf 124805710331942) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 96761184485424) (lf 17114718383) (lf 17114718383)) (lf 3441021)) (node (node (lf 6715398561535624495238) (lf 1135019264605880396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832787605) (lf 118761215254616) (lf 14832787605) (lf 14832787605)) (node (lf 17114783927) (lf 1153042465382170712) (lf 17114783927) (lf 17114783927)) (lf 981896877879017548))) (node (node (node (lf 188423) (lf 1144052852273938437) (lf 188423) (lf 188423)) (node (lf 1450153) (lf 1022401787203895308) (lf 1450153) (lf 1450153)) (node (lf 69825364451415) (lf 114359141662740) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 9731956877) (lf 8486340043499488362550) (lf 9731956877) (lf 9731956877)) (node (lf 69823216672815) (lf 1022439171270885398) (lf 69823216672815) (lf 69823216672815)) (node (lf 909411) (lf 1044936275599491104) (lf 909411) (lf 909411)) (lf 3473755)) (node (node (lf 12550627475) (lf 1035930175722520634) (lf 12550627475) (lf 12550627475)) (node (lf 14698504331) (lf 1022439173015715888) (lf 14698504331) (lf 14698504331)) (node (lf 9445818464107209818288) (lf 118753161887804) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 95666571952174)) (node (node (lf 11342766245) (lf 1080990361923141710) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269854576788) (lf 1044959922884509788) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2072701) (lf 117656804573262))) (node (node (node (lf 1187975) (lf 8855274920576303972398) (lf 1187975) (lf 1187975)) (node (lf 4094107685) (lf 1044959917515800588) (lf 4094107685) (lf 4094107685)) (node (lf 827491) (lf 114359141908500) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 9371909859828724056118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8338874188302428700867) (lf 124806918242336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 140752253059104) (lf 1859755) (lf 1859755)) (lf 3539303)) (node (node (lf 10335993998) (lf 981896874993238092) (lf 10335993998) (lf 10335993998)) (node (lf 8707800064226900869260) (lf 13959454780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 999917870841004092) (lf 2007251) (lf 2007251)) (lf 100064484245558)) (node (node (lf 1400995) (lf 1080981565830103126) (lf 1400995) (lf 1400995)) (node (lf 122609976533143) (lf 990868890009960460) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544365527102) (lf 117656804687958)))) (node (node (node (node (lf 286739) (lf 119855828107354) (lf 286739) (lf 286739)) (node (lf 34637904994347) (lf 9372026973210245202010) (lf 34637904994347) (lf 34637904994347)) (node (lf 104576584825607806998102042) (lf 8117315068041846112270) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3547567)) (node (node (lf 9597722763) (lf 963865984480493614) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 1022401787740766228) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076843046387410583718) (lf 936845489583030294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205)) (node (node (lf 5972893719) (lf 8043699252721969889338) (lf 5972893719) (lf 5972893719)) (node (lf 8486466154191170060422) (lf 1022424878559035428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 91263626346534) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 1368103) (lf 1035940071327170636) (lf 1368103) (lf 1368103)) (node (lf 6107586627) (lf 124808530001988) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 1153042464174211142) (lf 8523817079) (lf 8523817079)) (lf 1035930177937129530))) (node (node (node (lf 1597603) (lf 1144040758250029158) (lf 1597603) (lf 1597603)) (node (lf 1071953480082866318) (lf 9372026979807314968678) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16980353229) (lf 1153029266276384782) (lf 16980353229) (lf 16980353229)) (lf 3178773)) (node (node (lf 9961448974183116652550) (lf 8855473078959908634670) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124558541550665770) (lf 140752723279892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 132506789404873) (lf 140747823611930) (lf 132506789404873) (lf 132506789404873)) (lf 3490127)) (node (node (lf 1270046982567772170) (lf 963872581550260282) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15638012101) (lf 138002669289510) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171696) (lf 990906279042711600) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 117654455763022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832836757) (lf 138003474939996) (lf 14832836757) (lf 14832836757)) (lf 66527500640313) (lf 1035940073407561804))) (node (node (node (lf 1237127) (lf 819750794927980590) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1022413881831981068) (lf 1466419) (lf 1466419)) (node (lf 14967070935) (lf 7231862348601457147924) (lf 14967070935) (lf 14967070935)) (lf 3211553)) (node (node (lf 14026940557) (lf 918834384776822838) (lf 14026940557) (lf 14026940557)) (node (lf 17248493745) (lf 1022407285701640218) (lf 17248493745) (lf 17248493745)) (node (lf 811083) (lf 120952453562400) (lf 811083) (lf 811083)) (lf 3408225)) (node (node (lf 14832328853) (lf 1144016568390025274) (lf 14832328853) (lf 14832328853)) (node (lf 12249124504285601153092) (lf 124806918291512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958563) (lf 972885277557686332) (lf 958563) (lf 958563)) (lf 981880385338818606)) (node (node (lf 11879653541) (lf 131949449314382) (lf 11879653541) (lf 11879653541)) (node (lf 52232775721031) (lf 140753059471464) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675216444) (lf 9060515918))) (node (node (node (lf 1187973) (lf 918829986730311726) (lf 1187973) (lf 1187973)) (node (lf 11363716799950966112292) (lf 124804099473422) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1892579) (lf 936857584076898324) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 1220755) (lf 9371927874227233570870) (lf 1220755) (lf 1220755)) (node (lf 11953940561512800755716) (lf 124807857881120) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584194661) (lf 936849888569131044) (lf 7584194661) (lf 7584194661)) (lf 3359083)) (node (node (lf 122056126677134) (lf 112158239735884) (lf 122056126677134) (lf 122056126677134)) (node (lf 43435743043599) (lf 120952923586620) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023635) (lf 140752387293244) (lf 2023635) (lf 2023635)) (lf 1135007170716205110)) (node (node (lf 12550791339) (lf 9298194958719975735382) (lf 12550791339) (lf 12550791339)) (node (lf 9076798001593970114710) (lf 1044949472155336716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106334) (lf 1080981565829988359)))) (node (node (node (node (lf 1204357) (lf 1144034161180262490) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 1080990361923141732) (lf 34637904994319) (lf 34637904994319)) (node (lf 9224362949183415074970) (lf 8117360104038119899150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 7453250302387237781643) (lf 9298122879135705120814) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986675685277862) (lf 1022413882368851988) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66527500755045) (lf 972859988790181910) (lf 66527500755045) (lf 66527500755045)) (lf 3342661)) (node (node (lf 3825475609) (lf 918836586618650682) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 114360216150052) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 990883183661137958) (lf 8523735119) (lf 8523735119)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 1144026463994675276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 1022439174357893188) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1044953874765250648) (lf 8523800679) (lf 8523800679)) (lf 1135009369000722437))) (node (node (node (lf 303109) (lf 1135039056553410672) (lf 303109) (lf 303109)) (node (lf 62125695688745) (lf 1135039055815180400) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 140751448162318) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 783705509597364358) (lf 1080959576134516782) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 137451504287898) (lf 1022408384944848918) (lf 137451504287898) (lf 137451504287898)) (node (lf 1080992019110232232) (lf 114360215437344) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473751)) (node (node (lf 1269907) (lf 9298122885732774887482) (lf 1269907) (lf 1269907)) (node (lf 1663051) (lf 1022418282294476848) (lf 1663051) (lf 1663051)) (node (lf 141303419363537) (lf 972878680487854136) (lf 141303419363537) (lf 141303419363537)) (lf 3473791)) (node (node (lf 3825541159) (lf 1144031961552699470) (lf 3825541159) (lf 3825541159)) (node (lf 14832672917) (lf 127558584238184) (lf 14832672917) (lf 14832672917)) (lf 1024123) (lf 112159246712908))) (node (node (node (lf 335879) (lf 9297978763947629002798) (lf 335879) (lf 335879)) (node (lf 3691405347) (lf 124803965501452) (lf 3691405347) (lf 3691405347)) (node (lf 6376104025) (lf 8117315071340380995604) (lf 6376104025) (lf 6376104025)) (lf 3195173)) (node (node (lf 1812111379) (lf 9298077847537477845046) (lf 1812111379) (lf 1812111379)) (node (lf 17181376688) (lf 124808529657882) (lf 17181376688) (lf 17181376688)) (node (lf 1941731) (lf 114362363183136) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 120956615032972) (lf 9371981919621785370682) (lf 120956615032972) (lf 120956615032972)) (node (lf 121510062301381) (lf 1022438074040942648) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 990900775847247932) (lf 974931) (lf 974931)) (lf 1080959577006932014)) (node (node (lf 15637815465) (lf 139646433427534) (lf 15637815465) (lf 15637815465)) (node (lf 65426780905495) (lf 936830095748923404) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606975724) (lf 8926462030))) (node (node (node (lf 1253521) (lf 8855355985369596788782) (lf 1253521) (lf 1253521)) (node (lf 31339772796951) (lf 1022418280012775438) (lf 31339772796951) (lf 31339772796951)) (node (lf 107598678076773038304280644) (lf 140751448211476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522871)) (node (node (lf 10256777027746147745798) (lf 1135007169977810998) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630279) (lf 118753900298272) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 114360215650340) (lf 7315693645) (lf 7315693645)) (lf 3285391)) (node (node (lf 11208532131) (lf 963882477154910284) (lf 11208532131) (lf 11208532131)) (node (lf 12322848423038629232654) (lf 127558583386172) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1859795) (lf 122059750096958) (lf 1859795) (lf 1859795)) (lf 918836587491065914)) (node (node (lf 11879669925) (lf 1135024762164019286) (lf 11879669925) (lf 11879669925)) (node (lf 8120901657) (lf 1153002877996924942) (lf 8120901657) (lf 8120901657)) (lf 1148555360443678942) (lf 117655797940231))))) (node (node (node (node (node (lf 155653) (lf 1135024762902249558) (lf 155653) (lf 155653)) (node (lf 96768433094796) (lf 119854821310554) (lf 96768433094796) (lf 96768433094796)) (node (lf 1794139) (lf 114358739009550) (lf 1794139) (lf 1794139)) (lf 141304291885296)) (node (node (lf 1646761) (lf 981880382318821422) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407855654) (lf 124808529559566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563847118798886) (lf 140747554947094) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 14429642899) (lf 1080963974181027894) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 17181728800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 999913477492162596) (lf 16980484301) (lf 16980484301)) (lf 3482023)) (node (node (lf 12013887651) (lf 9371909871923351961676) (lf 12013887651) (lf 12013887651)) (node (lf 114912656949392) (lf 124807857881150) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 999913479639646276) (lf 8389599349) (lf 8389599349)) (lf 963872583899070522))) (node (node (node (lf 1335431) (lf 138547391594596) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 1135039055815114852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718605901) (lf 114358739238926) (lf 68725718605901) (lf 68725718605901)) (lf 3195149)) (node (node (lf 1207006482650996740) (lf 9298140893534214635566) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 8120639543) (lf 1022425976996937748) (lf 8120639543) (lf 8120639543)) (node (lf 62129454227529) (lf 936857584211116054) (lf 62129454227529) (lf 62129454227529)) (lf 3375437)) (node (node (lf 14563877015) (lf 102261292908602) (lf 14563877015) (lf 14563877015)) (node (lf 7047159881) (lf 1022418281623388198) (lf 7047159881) (lf 7047159881)) (node (lf 16175194287) (lf 140751448358950) (lf 16175194287) (lf 16175194287)) (lf 3375485)) (node (node (lf 100617059360931) (lf 1080976068808933452) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832836819) (lf 1022439174492110918) (lf 14832836819) (lf 14832836819)) (node (lf 7986667575) (lf 1044957173300133982) (lf 7986667575) (lf 7986667575)) (lf 112159112151116))) (node (node (node (lf 1613957) (lf 139646903238776) (lf 1613957) (lf 1613957)) (node (lf 16174686383) (lf 1022395190134030348) (lf 16174686383) (lf 16174686383)) (node (lf 8523604055) (lf 936831195797438484) (lf 8523604055) (lf 8523604055)) (lf 3293463)) (node (node (lf 2214731789) (lf 9372080992216517935150) (lf 2214731789) (lf 2214731789)) (node (lf 34638576148527) (lf 124808529625110) (lf 34638576148527) (lf 34638576148527)) (node (lf 893027) (lf 114361020842016) (lf 893027) (lf 893027)) (lf 3359067)) (node (node (lf 14698111123) (lf 981886981401952314) (lf 14698111123) (lf 14698111123)) (node (lf 14698520779) (lf 138002669371440) (lf 14698520779) (lf 14698520779)) (node (lf 9445818464107210014928) (lf 999913478834339896) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 837765197262700590)) (node (node (lf 3825606697) (lf 126450683117646) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269854691476) (lf 1022438076188426328) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2089211) (lf 1144026464464650316))) (node (node (node (lf 598041) (lf 8043618181331607306286) (lf 598041) (lf 598041)) (node (lf 12550824083) (lf 1022435872064864268) (lf 12550824083) (lf 12550824083)) (node (lf 1585318752055656480) (lf 81368021696532) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3260711)) (node (node (lf 10134659219) (lf 1144014369366589494) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 124805710135328) (lf 13624713411) (lf 13624713411)) (node (lf 1958091) (lf 127557308317728) (lf 1958091) (lf 1958091)) (lf 3359079)) (node (node (lf 14966546583) (lf 1144016568390189114) (lf 14966546583) (lf 14966546583)) (node (lf 130306960629901) (lf 124807723647036) (lf 130306960629901) (lf 130306960629901)) (node (lf 111830139851395718072385586) (lf 127557308317756) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144009971924451374)) (node (node (lf 3959775267) (lf 9298140915524447191126) (lf 3959775267) (lf 3959775267)) (node (lf 122610110881943) (lf 936845488911941644) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902529118) (lf 139647037456462)))) (node (node (node (node (lf 155659) (lf 1080983766262743130) (lf 155659) (lf 155659)) (node (lf 129753781928076) (lf 9298194960918998990938) (lf 129753781928076) (lf 129753781928076)) (node (lf 104576584825608357357961290) (lf 747675607495917582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326211)) (node (node (lf 1812045835) (lf 1135002771931119662) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957927) (lf 1044959917650018318) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076870068535266394310) (lf 8560027923010472411158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3350935)) (node (node (lf 1677910037) (lf 9372080996614564446262) (lf 1677910037) (lf 1677910037)) (node (lf 127008023044291) (lf 90166597746724) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211047) (lf 792724797909237798) (lf 7584211047) (lf 7584211047)) (lf 3424627)) (node (node (lf 6778331173) (lf 981896877006602316) (lf 6778331173) (lf 6778331173)) (node (lf 1080978823225868432) (lf 127558583386174) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024117) (lf 1044949476047650886) (lf 1024117) (lf 1024117)) (lf 102263641899066))) (node (node (node (lf 1597579) (lf 1135033558861054054) (lf 1597579) (lf 1597579)) (node (lf 792729753094504590) (lf 1144052852273938532) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1810651) (lf 114358739255310) (lf 1810651) (lf 1810651)) (lf 3211535)) (node (node (lf 13758505101) (lf 95665565499438) (lf 13758505101) (lf 13758505101)) (node (lf 101717040758936) (lf 1022438071625023508) (lf 101717040758936) (lf 101717040758936)) (node (lf 66528037642313) (lf 1153040261929697302) (lf 66528037642313) (lf 66528037642313)) (lf 3408207)) (node (node (lf 1269787) (lf 1135009369000886330) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 1022424878693253158) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 990888681219260464) (lf 1974385) (lf 1974385)) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 1144026463994839116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584277) (lf 124809066971224) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 1153043564893814872) (lf 16577781975) (lf 16577781975)) (lf 981896878013235276))) (node (node (node (lf 319495) (lf 1144052852743716988) (lf 319495) (lf 319495)) (node (lf 1450129) (lf 124803965255692) (lf 1450129) (lf 1450129)) (node (lf 69825364451407) (lf 972858889278324756) (lf 69825364451407) (lf 69825364451407)) (lf 3244315)) (node (node (lf 11879456911) (lf 837769594302578742) (lf 11879456911) (lf 11879456911)) (node (lf 1432179320012849198) (lf 1044959918186889238) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1007727) (lf 4161241120) (lf 1007727) (lf 1007727)) (lf 3490139)) (node (node (lf 12550627467) (lf 1080966172667314234) (lf 12550627467) (lf 12550627467)) (node (lf 1679437) (lf 1044959919931719728) (lf 1679437) (lf 1679437)) (node (lf 9445818464106941382832) (lf 120952453578812) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 963865983540641799)) (node (node (lf 11879653543) (lf 126451891093582) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 140752723869788) (lf 1761367) (lf 1761367)) (lf 68727329366109) (lf 119855693643854))) (node (node (node (lf 1253511) (lf 837765196256067630) (lf 1253511) (lf 1253511)) (node (lf 4094107669) (lf 140752723214348) (lf 4094107669) (lf 4094107669)) (node (lf 843875) (lf 140747420975124) (lf 843875) (lf 843875)) (lf 3522863)) (node (node (lf 1220629) (lf 981884781036519478) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 6644269088) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 140752387293216) (lf 1663147) (lf 1663147)) (lf 3228009)) (node (node (lf 14899429526) (lf 112156897558604) (lf 14899429526) (lf 14899429526)) (node (lf 8707854109071898132620) (lf 15235416124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 140751984590908) (lf 2007219) (lf 2007219)) (lf 981884783385329718)) (node (node (lf 1532075) (lf 117655798054998) (lf 1532075) (lf 1532075)) (node (lf 9076798002144061571270) (lf 140746884087820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457101795695841518534718) (lf 1035945571099918422)))) (node (node (node (node (lf 548883) (lf 1135026961791287386) (lf 548883) (lf 548883)) (node (lf 26941189349391) (lf 1135026961187274842) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956933029675210) (lf 1153012773601722382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 10403029131) (lf 8486466139891008454702) (lf 10403029131) (lf 10403029131)) (node (lf 100617327796375) (lf 124804502126612) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076870067985174806694) (lf 828744798835245078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973)) (node (node (lf 2214797333) (lf 918836585276473402) (lf 2214797333) (lf 2214797333)) (node (lf 1035945575462789254) (lf 1022425978070679588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523735143) (lf 990883183661121574) (lf 8523735143) (lf 8523735143)) (lf 3375481)) (node (node (lf 30239724216359) (lf 1080976068271964236) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107586579) (lf 138002669535300) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 1153043563685855302) (lf 8121147495) (lf 8121147495)) (lf 1080966174076698682))) (node (node (node (lf 7158066364012550996100) (lf 1135039055815114757) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071953480082833550) (lf 1135033558257041510) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1810637) (lf 1153030365788028942) (lf 1810637) (lf 1810637)) (lf 3195157)) (node (node (lf 9961593089371192508422) (lf 1035923579860729902) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178115550791936065562) (lf 1022401787874983958) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 132506789404841) (lf 999913476821073946) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)) (node (node (lf 1270064574753816586) (lf 8486466146488078221370) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14564335817) (lf 1022435873809694758) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792662138928) (lf 1044949474571255856) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3383707)) (node (node (lf 1384489) (lf 1080981565829988430) (lf 1384489) (lf 1384489)) (node (lf 16443449541) (lf 122059750137950) (lf 16443449541) (lf 16443449541)) (lf 13872496543863466164312) (lf 1035940073541779532))) (node (node (node (lf 1368199) (lf 7896026214343152943150) (lf 1368199) (lf 1368199)) (node (lf 450611) (lf 1022418279878557708) (lf 450611) (lf 450611)) (node (lf 17114587355) (lf 936838892378947604) (lf 17114587355) (lf 17114587355)) (lf 3244321)) (node (node (lf 14027202705) (lf 7896125297933001785398) (lf 14027202705) (lf 14027202705)) (node (lf 1507504) (lf 1022408385213284378) (lf 1507504) (lf 1507504)) (node (lf 614443) (lf 122052099407904) (lf 614443) (lf 614443)) (lf 3440993)) (node (node (lf 14832328845) (lf 8855473085556978401338) (lf 14832328845) (lf 14832328845)) (node (lf 12249124504285601153036) (lf 1022424879901212728) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958547) (lf 990899676335603772) (lf 958547) (lf 958547)) (lf 95666437914670)) (node (node (lf 12416524453) (lf 1135039055815114830) (lf 12416524453) (lf 12416524453)) (node (lf 48934106488855) (lf 936826797213990924) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050138345532) (lf 126452897726542))) (node (node (node (lf 1253509) (lf 7896125293534955274286) (lf 1253509) (lf 1253509)) (node (lf 11363716799950966112276) (lf 1022407284896333838) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1859779) (lf 990906277163663380) (lf 1859779) (lf 1859779)) (lf 3424565)) (node (node (lf 1253525) (lf 1035927976699265078) (lf 1253525) (lf 1253525)) (node (lf 13758931139) (lf 13959454752) (lf 13758931139) (lf 13758931139)) (node (lf 8389533805) (lf 90164114718756) (lf 8389533805) (lf 8389533805)) (lf 3391851)) (node (node (lf 158331889188880) (lf 1135019264605536332) (lf 158331889188880) (lf 158331889188880)) (node (lf 52232104501263) (lf 122052435230780) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023603) (lf 140753058463804) (lf 2023603) (lf 2023603)) (lf 1144014369836744758)) (node (node (lf 11745452171) (lf 1080981566367072342) (lf 11745452171) (lf 11745452171)) (node (lf 1777753) (lf 140751448145932) (lf 1777753) (lf 1777753)) (lf 1153061709118619886) (lf 1080981567373705302)))) (node (node (node (node (lf 1335429) (lf 126452763508836) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 126451891093604) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 936849887092736014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 1155085) (lf 9371909855430677545006) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 1022418280415428628) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66528037642343) (lf 1044917583901851670) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 5972959257) (lf 9298077849736501100602) (lf 5972959257) (lf 5972959257)) (node (lf 5973286983) (lf 1022438072698765348) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 1153030367398641702) (lf 8523735087) (lf 8523735087)) (lf 3473785)) (node (node (lf 88859811084653856798556166) (lf 8855473095452583051340) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728659) (lf 1044959921273897028) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 140751985573976) (lf 8523800663) (lf 8523800663)) (lf 1135009369605242938))) (node (node (node (lf 565253) (lf 1144046255673950320) (lf 565253) (lf 565253)) (node (lf 62125695688721) (lf 1144046255204139120) (lf 62125695688721) (lf 62125695688721)) (node (lf 6376087639) (lf 1153040261392826382) (lf 6376087639) (lf 6376087639)) (lf 3162391)) (node (node (lf 1187857) (lf 9298239972726016966702) (lf 1187857) (lf 1187857)) (node (lf 137451504222362) (lf 1022413882503069718) (lf 137451504222362) (lf 137451504222362)) (node (lf 128108541313192) (lf 1044925280483049504) (lf 128108541313192) (lf 128108541313192)) (lf 3490135)) (node (node (lf 1269899) (lf 9371909862027747311674) (lf 1269899) (lf 1269899)) (node (lf 5302231115) (lf 96763667513392) (lf 5302231115) (lf 5302231115)) (node (lf 141303419314385) (lf 140749836877880) (lf 141303419314385) (lf 141303419314385)) (lf 3506559)) (node (node (lf 7046766631) (lf 1080983764853276750) (lf 7046766631) (lf 7046766631)) (node (lf 16443482261) (lf 138004280246376) (lf 16443482261) (lf 16443482261)) (lf 1040507) (lf 1135019264605519877))) (node (node (node (lf 204817) (lf 9371765740242601426990) (lf 204817) (lf 204817)) (node (lf 12550856883) (lf 1022424876948422668) (lf 12550856883) (lf 12550856883)) (node (lf 6376103969) (lf 8117360107336654782484) (lf 6376103969) (lf 6376103969)) (lf 3309861)) (node (node (lf 5570207763) (lf 9371864823832450269238) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 1022438072027676698) (lf 1597507) (lf 1597507)) (node (lf 2056429) (lf 114362497417248) (lf 2056429) (lf 2056429)) (lf 3375461)) (node (node (lf 14765211796) (lf 1080966173204283450) (lf 14765211796) (lf 14765211796)) (node (lf 130306155323589) (lf 1044959920468590648) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 140750776483900) (lf 974899) (lf 974899)) (lf 95666572296238)) (node (node (lf 15637881001) (lf 1144052852273938510) (lf 15637881001) (lf 15637881001)) (node (lf 103367511432038939215151174) (lf 936831195260567564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975708) (lf 9060679758))) (node (node (node (lf 1384593) (lf 918829989548884014) (lf 1384593) (lf 1384593)) (node (lf 34638441930791) (lf 78071969841166) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280612) (lf 1153049057888632852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 1144014369366769718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 47834058006599) (lf 124809065988128) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501005) (lf 936856485638996004) (lf 8389501005) (lf 8389501005)) (lf 3375473)) (node (node (lf 11476967587) (lf 8486466156383682871372) (lf 11476967587) (lf 11476967587)) (node (lf 12322920488879339945998) (lf 17180680252) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1859763) (lf 127557308317758) (lf 1859763) (lf 1859763)) (lf 918836583665713159)) (node (node (lf 11879669901) (lf 1144031961552978006) (lf 11879669901) (lf 11879669901)) (node (lf 12691900403601495359512) (lf 6124994650483552600078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304359002353) (lf 117656804851798))))) (node (node (node (node (node (lf 90119) (lf 1144031962022789206) (lf 90119) (lf 90119)) (node (lf 129754184630436) (lf 1135026961187111002) (lf 129754184630436) (lf 129754184630436)) (node (lf 51133398278171) (lf 140747018076174) (lf 51133398278171) (lf 51133398278171)) (lf 3162371)) (node (node (lf 7379454317793767374980) (lf 1035923578652573742) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730989123407855638) (lf 138002669092878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563297027211302) (lf 6789140491931134230550) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875)) (node (node (lf 14429905047) (lf 9298239977124063477814) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848774) (lf 1022408385884373028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2072813) (lf 1044949473765949476) (lf 2072813) (lf 2072813)) (lf 3506545)) (node (node (lf 8338730055520019054755) (lf 981896875664425036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080978823225868432) (lf 15235416126) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131109) (lf 1044949475913433156) (lf 8121131109) (lf 8121131109)) (lf 981886982274367546))) (node (node (node (lf 1597575) (lf 139646903238756) (lf 1597575) (lf 1597575)) (node (lf 97318524510351) (lf 1144046255204073572) (lf 97318524510351) (lf 97318524510351)) (node (lf 8389369933) (lf 972855590743670798) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 1155211) (lf 9371927869829187059758) (lf 1155211) (lf 1155211)) (node (lf 8120639529) (lf 114359142211604) (lf 8120639529) (lf 8120639529)) (node (lf 62129454227497) (lf 1153030366324899862) (lf 62129454227497) (lf 62129454227497)) (lf 3391821)) (node (node (lf 12416393365) (lf 1035930175722340410) (lf 12416393365) (lf 12416393365)) (node (lf 13490512069) (lf 91266109374502) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 1153042462026727462) (lf 17114718439) (lf 17114718439)) (lf 3391869)) (node (node (lf 127005338427555) (lf 9298239989218691383372) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564352197) (lf 1044959921408114758) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 140752388227166) (lf 17114783975) (lf 17114783975)) (lf 963882479369502796))) (node (node (node (lf 1105927) (lf 139646433427463) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 1022398488668962828) (lf 11879702697) (lf 11879702697)) (node (lf 8523604047) (lf 7969669061156398088212) (lf 8523604047) (lf 8523604047)) (lf 3326231)) (node (node (lf 3288473613) (lf 7527109351664846848054) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 138002669158422) (lf 69823216705591) (lf 69823216705591)) (node (lf 893003) (lf 1044931877552914464) (lf 893003) (lf 893003)) (lf 3391835)) (node (node (lf 12550627467) (lf 9298140900131284402234) (lf 12550627467) (lf 12550627467)) (node (lf 13758980235) (lf 1022435874480783408) (lf 13758980235) (lf 13758980235)) (node (lf 9445818464107210014896) (lf 1044949475108126776) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 918829990421299246)) (node (node (lf 7046832169) (lf 8053882958) (lf 7046832169) (lf 7046832169)) (node (lf 1098997070428668052) (lf 140751984681048) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2056411) (lf 1144026464598868044))) (node (node (node (lf 598057) (lf 837765194913890350) (lf 598057) (lf 598057)) (node (lf 837769598262853778) (lf 1022438071088152588) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 193520355475488) (lf 114359141892116) (lf 193520355475488) (lf 193520355475488)) (lf 3309863)) (node (node (lf 10403094675) (lf 963870382527004726) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 124806381305888) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 17181573152) (lf 1958059) (lf 1958059)) (lf 3424615)) (node (node (lf 14966546575) (lf 9372080998813587701818) (lf 14966546575) (lf 14966546575)) (node (lf 8707854109071898132676) (lf 108858295500860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 17181573180) (lf 2023669) (lf 2023669)) (lf 837769595309211702)) (node (node (lf 3959775243) (lf 9371927891819419615318) (lf 3959775243) (lf 3959775243)) (node (lf 119311441649815) (lf 936849886958518284) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086) (lf 981902375571374166)))) (node (node (node (node (lf 286731) (lf 1080983766396960858) (lf 286731) (lf 286731)) (node (lf 129754184581260) (lf 1080983765390327898) (lf 129754184581260) (lf 129754184581260)) (node (lf 104576584825608357357961242) (lf 7305658328797149446158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3416479)) (node (node (lf 1812062219) (lf 1144009971320078382) (lf 1812062219) (lf 1812062219)) (node (lf 101717107957911) (lf 140752723230734) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076870068535266394278) (lf 7305658333195195957270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 2214797335) (lf 918836583800078394) (lf 2214797335) (lf 2214797335)) (node (lf 963880284776317062) (lf 124805576097828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523751535) (lf 8117360117232259432486) (lf 8523751535) (lf 8523751535)) (lf 3473779)) (node (node (lf 10773348921001831055364) (lf 9298140910026889052236) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 17181728830) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 8191327255104513048646) (lf 958565) (lf 958565)) (lf 1035930175722176517))) (node (node (node (lf 1335443) (lf 1135033558995271782) (lf 1335443) (lf 1335443)) (node (lf 1071953480082866342) (lf 1080990362460094566) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832853197) (lf 990869989521604622) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 1679501) (lf 1135002771931299886) (lf 1679501) (lf 1679501)) (node (lf 34638710399003) (lf 1022439171136667668) (lf 34638710399003) (lf 34638710399003)) (node (lf 66528037642281) (lf 1153042460952985622) (lf 66528037642281) (lf 66528037642281)) (lf 3440975)) (node (node (lf 50031738707987) (lf 1144016568389845050) (lf 50031738707987) (lf 50031738707987)) (node (lf 14027399365) (lf 1022425978204897318) (lf 14027399365) (lf 14027399365)) (node (lf 1657386792662171752) (lf 140749300006960) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506557)) (node (node (lf 8486322021408760414342) (lf 9372081008709192351820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832836805) (lf 138003206504536) (lf 14832836805) (lf 14832836805)) (node (lf 16577781943) (lf 1153043565162250332) (lf 16577781943) (lf 16577781943)) (lf 112159112331340))) (node (node (node (lf 581639) (lf 1144052852273938439) (lf 581639) (lf 581639)) (node (lf 1974449) (lf 1022407284762116108) (lf 1974449) (lf 1974449)) (node (lf 69825364418639) (lf 6789140490831622602772) (lf 69825364418639) (lf 69825364418639)) (lf 3277083)) (node (node (lf 14026940559) (lf 9297996782744185028662) (lf 14026940559) (lf 14026940559)) (node (lf 1432213954964701238) (lf 140752723296278) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 909387) (lf 13959135264) (lf 909387) (lf 909387)) (lf 3318163)) (node (node (lf 14698373275) (lf 102262635266106) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 101161714024504) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818463007429755056) (lf 17180377148) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 963865986829303854)) (node (node (lf 12416524455) (lf 1135033558256894030) (lf 12416524455) (lf 12416524455)) (node (lf 48934106587207) (lf 1044959923018727518) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050675347548) (lf 119855827861582))) (node (node (node (lf 1384583) (lf 9297996778346138517550) (lf 1384583) (lf 1384583)) (node (lf 3825508373) (lf 1022398488803180558) (lf 3825508373) (lf 3825508373)) (node (lf 811075) (lf 936856484565254164) (lf 811075) (lf 811075)) (lf 3211569)) (node (node (lf 1243006692703223812) (lf 8855419040162426601526) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11953832472922519257092) (lf 15234203680) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9224444023323630321834) (lf 936839992964333604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3309929)) (node (node (lf 14899429518) (lf 1035940071326990412) (lf 14899429518) (lf 14899429518)) (node (lf 8707854107422429315212) (lf 16846028860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 999920069864292412) (lf 2056439) (lf 2056439)) (lf 1080963975053443126)) (node (node (lf 1400971) (lf 1135024762163855446) (lf 1400971) (lf 1400971)) (node (lf 9076798002144061571222) (lf 936857583540027404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358953183) (lf 1080981565829988357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135026961925505114) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 1144034160576233562) (lf 34637904994343) (lf 34637904994343)) (node (lf 9224371956933029675162) (lf 792711603769704462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 10403045515) (lf 8855401021365870575662) (lf 10403045515) (lf 10403045515)) (node (lf 135801968320663) (lf 1022407285298987028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1908841) (lf 936849887629606934) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 3825410069) (lf 8486421110491804434490) (lf 3825410069) (lf 3825410069)) (node (lf 1035945575395639430) (lf 114360215953444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927759) (lf 140748628918310) (lf 7449927759) (lf 7449927759)) (lf 3408249)) (node (node (lf 30239724199971) (lf 112158239916108) (lf 30239724199971) (lf 30239724199971)) (node (lf 1761491) (lf 1022435875822960708) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 990910679236706392) (lf 8121147479) (lf 8121147479)) (lf 1080966174210916410))) (node (node (node (lf 106501) (lf 1135039056419192944) (lf 106501) (lf 106501)) (node (lf 1071952929991475342) (lf 1144040757646000230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2072797) (lf 990906276761010190) (lf 2072797) (lf 2072797)) (lf 3227925)) (node (node (lf 11745239183) (lf 9298194936729743179822) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 124804636344342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131957033582792) (lf 1044949473094860826) (lf 131957033582792) (lf 131957033582792)) (lf 3408215)) (node (node (lf 1270064576834265106) (lf 8855401027962940342330) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15638077641) (lf 1022438072832983078) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792527921200) (lf 101159230996536) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3408255)) (node (node (lf 2751782949) (lf 117655797940302) (lf 2751782949) (lf 2751782949)) (node (lf 14564237461) (lf 124809469624414) (lf 14564237461) (lf 14564237461)) (lf 13872496543863466164280) (lf 1080976069681348684))) (node (node (node (lf 1630343) (lf 8043600166933097791534) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 76972458213388) (lf 483379) (lf 483379)) (node (lf 17114587351) (lf 8560027921910960783380) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 1204243) (lf 918834386253217846) (lf 1204243) (lf 1204243)) (node (lf 2097336) (lf 84669039607834) (lf 2097336) (lf 2097336)) (node (lf 109412288176133264657432618) (lf 17180360736) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473761)) (node (node (lf 14832279693) (lf 1035930176930496570) (lf 14832279693) (lf 14832279693)) (node (lf 114912724082829) (lf 124808529903672) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 140750642249788) (lf 958515) (lf 958515)) (lf 1035923580733145134)) (node (node (lf 15637749925) (lf 1144046255204073550) (lf 15637749925) (lf 15637749925)) (node (lf 47834326425623) (lf 1152999579327774732) (lf 47834326425623) (lf 47834326425623)) (lf 114852565098911132447113276) (lf 131950321729614))) (node (node (node (lf 1384581) (lf 8043699246124900122670) (lf 1384581) (lf 1384581)) (node (lf 11363716797751540088852) (lf 1022408384407977998) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1859747) (lf 999913476418420756) (lf 1859747) (lf 1859747)) (lf 3424567)) (node (node (lf 1237015) (lf 1080963973644058678) (lf 1237015) (lf 1237015)) (node (lf 13758963909) (lf 15235416096) (lf 13758963909) (lf 13758963909)) (node (lf 7584194637) (lf 114360215633956) (lf 7584194637) (lf 7584194637)) (lf 3457387)) (node (node (lf 1335331) (lf 1144026463994495052) (lf 1335331) (lf 1335331)) (node (lf 61028197523471) (lf 124809468690492) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056419) (lf 140750776483902) (lf 2056419) (lf 2056419)) (lf 1144014369970962486)) (node (node (lf 12550758563) (lf 9298239994716249522262) (lf 12550758563) (lf 12550758563)) (node (lf 8120901719) (lf 936830095883141134) (lf 8120901719) (lf 8120901719)) (lf 1153061709118619870) (lf 117655797940229)))) (node (node (node (node (lf 1597573) (lf 126452897726564) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 1135033558256894052) (lf 34637770743823) (lf 34637770743823)) (node (lf 1810525) (lf 8117396132835138928654) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 1206973497100812292) (lf 8486484154289517969454) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1107986675685179542) (lf 81370504724500) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 62129454243913) (lf 140747555176470) (lf 62129454243913) (lf 62129454243913)) (lf 3211591)) (node (node (lf 5973155865) (lf 9371864826031473524794) (lf 5973155865) (lf 5973155865)) (node (lf 7047028807) (lf 1044959919126413348) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 990906278371622950) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 88859811120682653817520134) (lf 1035940072535146572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698602707) (lf 124808530018374) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 999920077514719324) (lf 8523800631) (lf 8523800631)) (lf 1135009369000722439))) (node (node (node (lf 1155205) (lf 138547391594616) (lf 1155205) (lf 1155205)) (node (lf 1369121227842846736) (lf 9372081028500401651824) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6376087631) (lf 1153042460416114702) (lf 6376087631) (lf 6376087631)) (lf 3211543)) (node (node (lf 1140973581) (lf 9372026949020989390894) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 82470016352278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1080992019110232232) (lf 114360349671456) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211609)) (node (node (lf 1532059) (lf 981886980059775034) (lf 1532059) (lf 1532059)) (node (lf 6107537483) (lf 124806381420592) (lf 6107537483) (lf 6107537483)) (node (lf 141303419314353) (lf 936856486981173304) (lf 141303419314353) (lf 141303419314353)) (lf 3539327)) (node (node (lf 3288670245) (lf 119854821228622) (lf 3288670245) (lf 3288670245)) (node (lf 16443285653) (lf 17181573219) (lf 16443285653) (lf 16443285653)) (lf 1007707) (lf 1135019265209892940))) (node (node (node (lf 335889) (lf 7527109347266800336942) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 1022425976460066828) (lf 12282388643) (lf 12282388643)) (node (lf 6376071201) (lf 828743699457835028) (lf 6376071201) (lf 6376071201)) (lf 3162407)) (node (node (lf 1812127763) (lf 100062269653046) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 1044959918455324698) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 118761215164448) (lf 1941707) (lf 1941707)) (lf 3391845)) (node (node (lf 14765211788) (lf 9298239979323086733370) (lf 14765211788) (lf 14765211788)) (node (lf 114912724033677) (lf 6644285500) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 118761215164476) (lf 811091) (lf 811091)) (lf 1135002772535476270)) (node (node (lf 1400875) (lf 981902373222563926) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 114358604791820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606910172) (lf 138547391594574))) (node (node (node (lf 1646737) (lf 9298077843139431333934) (lf 1646737) (lf 1646737)) (node (lf 34638441930775) (lf 124804099719182) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076771388835266596) (lf 82467398877206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803)) (node (node (lf 10256777044238889312262) (lf 8855473083357955145782) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 56630687948871) (lf 124809334456352) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517101) (lf 936857585150640164) (lf 16980517101) (lf 16980517101)) (lf 3408241)) (node (node (lf 12013838499) (lf 8855401037858544992332) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579145) (lf 17181728828) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 17181573182) (lf 1728691) (lf 1728691)) (lf 918836587625283642)) (node (node (lf 11879620749) (lf 9372081014206750490710) (lf 11879620749) (lf 11879620749)) (node (lf 14564384969) (lf 936831195394785294) (lf 14564384969) (lf 14564384969)) (lf 17249067261) (lf 1135024762163740677))))) (node (node (node (node (node (lf 155655) (lf 1144031962157006934) (lf 155655) (lf 155655)) (node (lf 1062946280492531852) (lf 8855473103149164445786) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 51133398212635) (lf 936838891976294414) (lf 51133398212635) (lf 51133398212635)) (lf 3195139)) (node (node (lf 1138699) (lf 1080959575597367342) (lf 1138699) (lf 1138699)) (node (lf 93696104703966975552176150) (lf 1022435872199081998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131407277777095) (lf 738672806287671318) (lf 131407277777095) (lf 131407277777095)) (lf 3162431)) (node (node (lf 7896026202252887867526) (lf 9372026953419035902006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118210990497987) (lf 1022413883442593828) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941709) (lf 140751448342564) (lf 1941709) (lf 1941709)) (lf 3359091)) (node (node (lf 1351717) (lf 8486484170782192386124) (lf 1351717) (lf 1351717)) (node (lf 131955422757008) (lf 124809065988158) (lf 131955422757008) (lf 131955422757008)) (node (lf 991349) (lf 140751448604740) (lf 991349) (lf 991349)) (lf 981886982408585274))) (node (node (node (lf 1204363) (lf 139647037456484) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 138546787582052) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832853197) (lf 990869989521588238) (lf 14832853197) (lf 14832853197)) (lf 3260685)) (node (node (lf 13758472331) (lf 1035923578652753966) (lf 13758472331) (lf 13758472331)) (node (lf 12416639145) (lf 124808529608724) (lf 12416639145) (lf 12416639145)) (node (lf 66527500738633) (lf 1044949472826425366) (lf 66527500738633) (lf 66527500738633)) (lf 3457357)) (node (node (lf 14563877013) (lf 1080966172667134010) (lf 14563877013) (lf 14563877013)) (node (lf 14027399367) (lf 124805710315558) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 8117396151526836600880) (lf 16040911023) (lf 16040911023)) (lf 3416479)) (node (node (lf 127005875364007) (lf 9372026965513663807564) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564352149) (lf 140752723689542) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 140753059315816) (lf 17114783959) (lf 17114783959)) (lf 963882479503720524))) (node (node (node (lf 122887) (lf 139647037456504) (lf 122887) (lf 122887)) (node (lf 16174686383) (lf 1022399588180606988) (lf 16174686383) (lf 16174686383)) (node (lf 52232909938767) (lf 81367887249428) (lf 52232909938767) (lf 52232909938767)) (lf 3162395)) (node (node (lf 3288604689) (lf 837769592960401462) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705583) (lf 1022438071759241238) (lf 69823216705583) (lf 69823216705583)) (node (lf 892971) (lf 114361557778464) (lf 892971) (lf 892971)) (lf 3440987)) (node (node (lf 14698373275) (lf 9371927876426256826426) (lf 14698373275) (lf 14698373275)) (node (lf 14698504387) (lf 1022438073504071728) (lf 14698504387) (lf 14698504387)) (node (lf 8892402629997261095088) (lf 13959151676) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 95666437734446)) (node (node (lf 7046897705) (lf 138546787418190) (lf 7046897705) (lf 7046897705)) (node (lf 1098999269451923604) (lf 1022439175968505948) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2056379) (lf 117656670355534))) (node (node (node (lf 79791760605869320014184452) (lf 8486340039101441851438) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4094058533) (lf 1022439170599796748) (lf 4094058533) (lf 4094058533)) (node (lf 193520355442720) (lf 140747420958740) (lf 193520355442720) (lf 193520355442720)) (lf 3326247)) (node (node (lf 10403111059) (lf 9298122883533751631926) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 101161713991712) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 140751984590880) (lf 1859787) (lf 1859787)) (lf 3457383)) (node (node (lf 14966513807) (lf 963882476215320652) (lf 14966513807) (lf 14966513807)) (node (lf 8117504253868195217548) (lf 124807857881148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 990910671452045372) (lf 2007267) (lf 2007267)) (lf 918834388467810358)) (node (node (lf 1433771) (lf 1035945568885309526) (lf 1433771) (lf 1433771)) (node (lf 135804250415255) (lf 972854491232043020) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902398014) (lf 117656670470230)))) (node (node (node (node (lf 548875) (lf 119855693889626) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 9298239996915272777818) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 936839991487938574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 2885902347) (lf 8043744282121173909550) (lf 2885902347) (lf 2885902347)) (node (lf 101717107859607) (lf 1022399588717477908) (lf 101717107859607) (lf 101717107859607)) (node (lf 8781695141208057757862) (lf 936839992024809494) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821)) (node (node (lf 3825410071) (lf 7896125300132025040954) (lf 3825410071) (lf 3825410071)) (node (lf 1035937878814244998) (lf 124805576114212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211023) (lf 8117396146029278461990) (lf 7584211023) (lf 7584211023)) (lf 3506547)) (node (node (lf 92370051022980) (lf 9371927886321861476428) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 1022425980218163268) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 1153040265150922822) (lf 2072821) (lf 2072821)) (lf 1035930175722176519))) (node (node (node (lf 1597587) (lf 1144040758115811430) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 9298240003512342544486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16980353243) (lf 936856484162600974) (lf 16980353243) (lf 16980353243)) (lf 3293455)) (node (node (lf 1171471) (lf 1144009971320258606) (lf 1171471) (lf 1171471)) (node (lf 34638576050203) (lf 1044959918052671508) (lf 34638576050203) (lf 34638576050203)) (node (lf 108807751456828358694338600) (lf 990876586591354906) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457359)) (node (node (lf 50031738707979) (lf 8043744288718243676218) (lf 50031738707979) (lf 50031738707979)) (node (lf 14564270277) (lf 124808529756198) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992432) (lf 990888681219276848) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325)) (node (node (lf 8486322024707362447494) (lf 981902372551442510) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16443482329) (lf 124809335406684) (lf 16443482329) (lf 16443482329)) (node (lf 16577650871) (lf 1153049062720471132) (lf 16577650871) (lf 16577650871)) (lf 112159246549068))) (node (node (node (lf 1171591) (lf 1144052852877934716) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 1022408384273760268) (lf 16174686377) (lf 16174686377)) (node (lf 140202699612375) (lf 738671706910261268) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 11879456909) (lf 9371783759039157452854) (lf 11879456909) (lf 11879456909)) (node (lf 1432213954964668462) (lf 124804904779802) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 909355) (lf 118753161871392) (lf 909355) (lf 909355)) (lf 3375457)) (node (node (lf 10403094669) (lf 1135009369001066554) (lf 10403094669) (lf 10403094669)) (node (lf 51132458639373) (lf 124806918275128) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 114362363183164) (lf 974965) (lf 974965)) (lf 981880385204600878)) (node (node (lf 15637749927) (lf 1144040757645852750) (lf 15637749927) (lf 15637749927)) (node (lf 48934106587159) (lf 140752723886174) (lf 48934106587159) (lf 48934106587159)) (lf 14020088513050675347516) (lf 8926298190))) (node (node (node (lf 1646727) (lf 9371783754641110941742) (lf 1646727) (lf 1646727)) (node (lf 4093943829) (lf 1022399588314824718) (lf 4093943829) (lf 4093943829)) (node (lf 811043) (lf 1153029266679037972) (lf 811043) (lf 811043)) (lf 3244337)) (node (node (lf 10268876947) (lf 9298140897932261146678) (lf 10268876947) (lf 10268876947)) (node (lf 11953940559313576148996) (lf 124807723647008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 828752495550857252) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 14899396750) (lf 1080976068271784012) (lf 14899396750) (lf 14899396750)) (node (lf 8707854109071898083468) (lf 118753900298300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 140752253059132) (lf 2023651) (lf 2023651)) (lf 1135007170581987382)) (node (node (lf 11745452195) (lf 8855473100950141190230) (lf 11745452195) (lf 11745452195)) (node (lf 9076770979996205891734) (lf 999913475881549836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358887647) (lf 1080981567239487574)))) (node (node (node (node (lf 1138821) (lf 1144034161046044762) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 9372081016405773746266) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029609626) (lf 936845489046159374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 11476787339) (lf 963865985822670894) (lf 11476787339) (lf 11476787339)) (node (lf 828762948696850582) (lf 1022408384810631188) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 62129454243941) (lf 114359276109846) (lf 62129454243941) (lf 62129454243941)) (lf 3293509)) (node (node (lf 5972893717) (lf 8855355991966666555450) (lf 5972893717) (lf 5972893717)) (node (lf 1646665) (lf 124808529739812) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 114360349868070) (lf 7449927727) (lf 7449927727)) (lf 3424633)) (node (node (lf 56628540203047) (lf 1135019264605716556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794259) (lf 1022438074846249028) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 999917878491463768) (lf 8121147447) (lf 8121147447)) (lf 102263642062906))) (node (node (node (lf 172037) (lf 1135039055815114759) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 9372081023002843512934) (lf 1450033) (lf 1450033)) (node (lf 16980353229) (lf 1044949472289554446) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 11745222795) (lf 9371981913024715604014) (lf 11745222795) (lf 11745222795)) (node (lf 137451504287914) (lf 1022407285433204758) (lf 137451504287914) (lf 137451504287914)) (node (lf 131957033582760) (lf 747687700647411744) (lf 131957033582760) (lf 131957033582760)) (lf 3424599)) (node (node (lf 1270064576834265098) (lf 963872582892437562) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 15638143177) (lf 1044959919260631078) (lf 15638143177) (lf 15638143177)) (node (lf 132507192074449) (lf 114361557811256) (lf 132507192074449) (lf 132507192074449)) (lf 3441023)) (node (node (lf 3288670247) (lf 1135024762163740750) (lf 3288670247) (lf 3288670247)) (node (lf 16443449493) (lf 138003609157726) (lf 16443449493) (lf 16443449493)) (lf 13872496543863466033208) (lf 112159112495180))) (node (node (node (lf 139271) (lf 819750797746552878) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 124803965485068) (lf 3959873587) (lf 3959873587)) (node (lf 139652943790294) (lf 936839991890591764) (lf 139652943790294) (lf 139652943790294)) (lf 3178789)) (node (node (lf 1543675923) (lf 918834387595395126) (lf 1543675923) (lf 1543675923)) (node (lf 2097328) (lf 1022424877887946778) (lf 2097328) (lf 2097328)) (node (lf 1958125) (lf 13959151648) (lf 1958125) (lf 1958125)) (lf 3490145)) (node (node (lf 10335977612) (lf 9298194943326812946490) (lf 10335977612) (lf 10335977612)) (node (lf 121509793849485) (lf 138002669436984) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 972886377069330492) (lf 974947) (lf 974947)) (lf 1035923580867362862)) (node (node (lf 12416589993) (lf 138546787582030) (lf 12416589993) (lf 12416589993)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (lf 9445872513900345131228) (lf 131950455947342))) (node (node (node (lf 1646725) (lf 8486421103894734667822) (lf 1646725) (lf 1646725)) (node (lf 1499191) (lf 1022413881966198798) (lf 1499191) (lf 1499191)) (node (lf 57731139018789) (lf 1044949472692207636) (lf 57731139018789) (lf 57731139018789)) (lf 3473719)) (node (node (lf 10256632912558071889926) (lf 100063612010550) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 918844288368394372) (lf 16846028832) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501029) (lf 140748494700580) (lf 8389501029) (lf 8389501029)) (lf 3506539)) (node (node (lf 2617548835) (lf 8043744298613848326220) (lf 2617548835) (lf 2617548835)) (node (lf 12322920488879339946054) (lf 127550328954940) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056403) (lf 118761215164478) (lf 2056403) (lf 2056403)) (lf 918836583665713157)) (node (node (lf 12550758539) (lf 9372026971011221946454) (lf 12550758539) (lf 12550758539)) (node (lf 8120901705) (lf 8117234003248553295886) (lf 8120901705) (lf 8120901705)) (lf 1153061709118554334) (lf 117656670634070)))) (node (node (node (node (lf 1138823) (lf 131950321729636) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 1144040757645852772) (lf 34637770711055) (lf 34637770711055)) (node (lf 6241869901) (lf 1153022669206519822) (lf 6241869901) (lf 6241869901)) (lf 3326217)) (node (node (lf 9887797105876965343236) (lf 8855419035764380090414) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107986125593821334) (lf 124804502355988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 62129454243881) (lf 114359276126230) (lf 62129454243881) (lf 62129454243881)) (lf 3293511)) (node (node (lf 10268893333) (lf 963872580610670650) (lf 10268893333) (lf 10268893333)) (node (lf 5973286981) (lf 140752723410980) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 999913477626380326) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 9298194953222417596492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 138002669551686) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1044956073788506204) (lf 7986798679) (lf 7986798679)) (lf 1135009369739460666))) (node (node (node (lf 1220741) (lf 138547525812344) (lf 1220741) (lf 1220741)) (node (lf 1369155862660448272) (lf 1144052852273938552) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8523604059) (lf 675621310113693716) (lf 8523604059) (lf 8523604059)) (lf 3227927)) (node (node (lf 2214731791) (lf 1135002771931463726) (lf 2214731791) (lf 2214731791)) (node (lf 1126002723126591642) (lf 1022424877619511318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131957033337000) (lf 1044926379994693664) (lf 131957033337000) (lf 131957033337000)) (lf 3227993)) (node (node (lf 1794203) (lf 8486484160886587736122) (lf 1794203) (lf 1794203)) (node (lf 6107553867) (lf 1022424879364341808) (lf 6107553867) (lf 6107553867)) (node (lf 132506789224625) (lf 972891881070067768) (lf 132506789224625) (lf 132506789224625)) (lf 126452897726469)) (node (node (lf 3825541157) (lf 1135026961187029070) (lf 3825541157) (lf 3825541157)) (node (lf 1098999269854691524) (lf 17181728976) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1007675) (lf 1135019264605519879))) (node (node (node (lf 598033) (lf 837765193437495342) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 124808529543180) (lf 12282388627) (lf 12282388627)) (node (lf 6241853473) (lf 936849887495389204) (lf 6241853473) (lf 6241853473)) (lf 3211559)) (node (node (lf 3422740499) (lf 1080963973643878454) (lf 3422740499) (lf 3422740499)) (node (lf 5033746499) (lf 140752723329050) (lf 5033746499) (lf 5033746499)) (node (lf 1941675) (lf 120960238452768) (lf 1941675) (lf 1941675)) (lf 3424613)) (node (node (lf 14765162636) (lf 9372026955618059157562) (lf 14765162636) (lf 14765162636)) (node (lf 121510062301325) (lf 15234220092) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 120960238452796) (lf 811059) (lf 811059)) (lf 1135002772669693998)) (node (node (lf 3154468899) (lf 8855419057754612645974) (lf 3154468899) (lf 3154468899)) (node (lf 119311441748119) (lf 7231862344203410636812) (lf 119311441748119) (lf 119311441748119)) (lf 1139548161054703836) (lf 138547525812302))) (node (node (node (lf 1384601) (lf 9371864819434403758126) (lf 1384601) (lf 1384601)) (node (lf 31339772698647) (lf 1022424877082640398) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731273252903) (lf 114359275880470) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 12282175639) (lf 1035927977907241014) (lf 12282175639) (lf 12282175639)) (node (lf 98530627489893313900199942) (lf 124809468690464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 972891879727890468) (lf 16175177933) (lf 16175177933)) (lf 3441009)) (node (node (lf 11476983971) (lf 963882478497087564) (lf 11476983971) (lf 11476983971)) (node (lf 132505178579089) (lf 17181925436) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 140752387293246) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263507501114)) (node (node (lf 15906250917) (lf 1035947767908565082) (lf 15906250917) (lf 15906250917)) (node (lf 14564384921) (lf 1153003977508569102) (lf 14564384921) (lf 14564384921)) (lf 17249067249) (lf 1135024762768031830))))))
set_option maxRecDepth 524288 in
private def p23111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63a75bc05100a60a7a309c5b90c2539d623585170b423ada392ce750e493ade0cb84829d6b093410647318b721cc2759c58909ee173e2dc85ce9c0709340f582068ba316e42e84dc583c23712398c5cf1c061cc2357c7030d5d19ee22485e28c27184c33d4eb18b7e078416182b09d5700f40208eaa9d5f00f4020824303ce081a756c1b5166d0afe11282be9d3f019c74f80a29d5707ac1054ea98a3e1232753c5210be51b0e36187330d9e1182752c523048e1512372c6e50e321ab2370c7030dc11866388861900cd3a8e36f87190e513a8609080848c771c7c31d47098e4e1c242b1479185821e4230dc61b00cd18ce39086329d3f3a4430b4e9d81ae03e274cc5c31d323a6e21d843d087e26e274cc5c50b8636d66da89e5088227026dac443088a26ba311c1731b6a188a746c2c910d923364668e8d121519d638c86749d2f1634385c7190e16158a35fc7110d7d18a638f86289d2b1b9c3404e938586242a334c59f07b619a42404e918e42188a747c2c51d1b0b1c42c4e8b85fa1f424d8c449089626c230dc61b01da1be431b4e89904a209c0424e87819a0212742c129010939e612382d88793170421a8db685cf0e74173830c87830f042b483c8882f171420b841509c639e2741c5c30b4a14942f946d78b7e0b1436b4e078b8a10a470346b78e321ada6d8c3971b611ac636c86b09d03034c0424e7f8d1a1a1273ec241045919de33b86e78e061b9a707c5bf058a383a398c7310cf617962dd85e50ab60ac273dcdd90e4539e62b885f889b7136c26b8db29cef0e3c21d840a9ceb1c9c3684e73828e3982738c147143139be39186a98e661aa2242c46b090939b62cc85130bc539ae2738579083138be17e84809c4f1b1471343a189fa18042ec439f86860e5c2138418857b171c1cf82bd074209841318e2e8c8f1c7c3234e698caa38067008066873f171c27581f503ee0e7a379c6f30e4e1aaa733c38f07b903fe07f80849ccb14342f145498a46152237ac6f509a917c629085f09cc7169c2f84e2d8b8e15f413082631c5a106a306c60d0e49385e2de833d09f6385a309c6130e46173a730c5c703e20aea72fc13d1c9d396e2838e5a9cbb07ac72dc0ad0411396639986c29c4f16f4207840d099a389a2f4c5bb0bd1395e36884648bb7163c21a85da9cab14642f44e538a4217da36bc59d0bcd1b162dc87310e6a184c30687230d8a394a307c60f0dad394e207840d098a154c2e64e518a1a16742f14e1b8b8e386a727c5c704b60ae21cdc399073600ca726c5c70bf1392e2e382be9c93171c0a68e229c8f16bc082829e9c8b146c2dd859d05921792721c5bb0b9a384c720c5bb0b32144c2f24e3f88e211d40d546f18c261bc426a4e3d89aa1c8c39986f09c77091c16b46cb8c1e1b2a71cc4211c690ade2e382b69c6f13ec2118e35889616ec71985cd0e46184c36187311ba138ce225833f0a3216ec2a785530bc60e1c2054e318e4e1b12717c3491c5b0d1c0194345868a0d040194387870e1b12715c6fb0a6138a6392860d0dfa14c2713c5590bc5389623984750065388e1ce8451083538862cd844d0bc51a9e38186a69c3f14bc70ec7250e4e1bf270dc25b056d38666dc86fa9c2f1cd430686c50e62184c39184230b9a154c2054e158b761792709ce030e6119ae2be83f08c2318443354e118e321b926decdbd09a9121617e84848cd31b9c38186b8844317ac33482209c1f095c1584e0d898e134c298821306f5382e0f08257056938261ce85af08a204141f845e38b76178a703c58f0bad38163618e038e661c8a334c6690e061ce2700c6f90c3537fe170830e9bfb01040e48179031d36d63908650826f0e7420a4135826e002c09a4cc9818605ca662c5ad1b6933066648cc1038e3312664c1c3038a33226fdc03f024a02126f5c489065637aa6fac0551be937e602981e703d206aa6f9cdf319c537de66d831919b137d6172830c9be70c8466c4cbf82520cdc6f7400f801e00041764cb7996e32fc0da8cba996f06ec0e08cb69be306dc0e28cbe9bd7014c6f54def80a607340424ded868613b26f5c1ad00620c426f4c3270711379e02a832b0109379619a853b0979196639086589bc7072402981790359378602981cb035d1a6e38f869a9bbf14a42f94ddd866a02126edc39d0b8a106c1a3830e9bb31ccc33d4dcf8b76095c2ce82b51b8e17926e5cdcb08c10e1e306873487030e0403e83869b7f0cec1a94a198b8e36fa47eca311b9e374c5178a190e46184c361873111f928666e98a2f146216ec2c58a190582254c6ebc5c7027a36fa6e9c58f0a0a370e2e08dc29b9b18fc388862c93df170426e8db691fb37342dd89c90a32178c2ac859b0b3a374c4f788fd1bab04140b54dd3825604fc50384210819373621c8dcd140e10844e48dd18b76146419f85e30ab2102a6e6c4390b7611444f789c90b3637326e7c4451391373628c85e29b9736e43674a198b9e13dc50c4dc98b76179c2f4854f0982173a6e3c7350cfb1c9c33e4dc584aa0ac26e1c4350bbd37062dd86c30d8a184c30687230e6a173426085e29b7f07ac15d4dbd8e4e1bca6ddc58309f6173a6dcc7330e6136de2c785de874310642be82bc873f10641cf83a1006536d62388527034e124a6d9c5a90bf136c62148412896f110419d82fd06ed12d625a8083096d) (q (ReplayFast.packedGroup 6 0x13b214bc29d0ae60a5a7a6c1db1e993e2e08b80d707a603ea7c4c0d701d93e1e0be818e9f0b0a44146857e9f0703640764f8187d20c327bfc63d1efb18cc0764f7b81ae03b4318863b0e05192e044864a9ef33a44315464b81663de4315413381ba04cc07c863f0c953de6748809e8bcb36e46ec85e49eef38547bacdc705613dce0e8818e9c3f387c2e646c5884210fc3624f718dbe16d238ec6bb0e393dbe2ca83f508760f6a7b6c5970b2a239a7b5c61d0e253da62ad82b09ecf037407b4f65818202fc6614c51806e00ec01c8c508e430c943904f638dbe1cda7b0caaf04de2c727afc043007a0da27aec51b0bd53d6e33982729eb31aa43514f578b061742313c6270c6d07c60f88e4a8d8338043604f558b22179a360c6c107f53d4e0d3829e9ea31564266840a9e9f16a42f942218a3608827a6c337097d3d2e16087069e93146c2f44f478b52377a7a2c5930e153d0e12e81aa9e83079c1044f3f83ce08c279ec387081d3cee268840a9e7302440194f378a5217e279ac24105ad3cce2ce859714753cc62c58f2f9b82389a796c5ab091919de33b82828d8b1b142f34f2b83ee0aea794c58b0ba13c9e056850703ce090410444c389861732792c61d0e4539a673481729e47160c7674f2189d608226d8c33f13a127be6d8842913dd3c7e26485e29e3b0c9417b4f1b9c0a103a78cc07907153b7e76f85f89e2f07ac15b4f158b22160c7864f1389ee16242e64f11886e177a787c507015a0daa786cdc10816131426685cd1c26178a785c5cd1e1313042f14f078dc211e2782c4951e070be42454f01872e0efa77fce130b9d0af60a382bc9dfb03341184efb85c20c3277cc4691b793bde2128ecf1deb39dc3964ef38d76158a778c5250b4a0ca419b848a9ddf14942d284930916073c25f4eed839e06a2775c2ed0d16019a36cc6d90e253ba638487349dcf1b2c2b14ee58c1a1c52771c585093216d2770c1db09793b7e27282ba9dbb10cc0ae4671846208cc0f781ac8c2f19c430b4edb8c0e18aa76cc63b0c153b5e20f833d0ded3b562138397082538be20f8e2e9da714a42fb4ed184aa0ad2767c4251d9b13ec2e64ecb8b4e377a764c5831c8713ec2118e431d6b38142e64e9f8d5e1b2274ec3e1080139de30784608baf140c21b85d69c870e3c2118e2f867a102a706c33f0815382e1258249010908fe30b8671047d380e27d84251c85376e27b85d49ba30fd42d94dcf83c20ad26e2c1d909791cce35687278d6e0f6a390c2e106211c7e24c85b28e3300d474f47178a3a3832110c5bb044119a623586688e23167c717470f80aa376a386c44b1ba1171e1628dce896f145425b42bf8b8e0afa383c5bf1b891c0e0248e9c8e03140475a46f98a02380a37bc5bd1ced1bae1618e0a8dc70ccc1c1447988d211e2240c46b0901063601c818c85db00ec17642ef80760bba050c0350141027601a809c813f00d404f40a3806a028a07dc04901f503e602480f881fb012407e40f7809203da058c047016102ce02380b28337012c0cd419d809606720ccc04b0331067e025819e85e300ec17840ed806e03b2180c04d06010c0e026830285ff013417f4305809a0c122f3c5bb0bcd120e23584828d4b1c9c35246dd8e4e1b7230ec7330c391b6639986e28d671ccc35946098df2182234ac6f90d29198e37c86628c4f1be431346938e221baa346c7110d25198638886608c7f1c4431f46358e2218d233cc68d0cf11aee36c86ba8deb1c0c37a46ef8e061c0236fc7190e2d19ce38c86728d331c6436f468b8d161a62376c68b0ddd1a8634586a08d9b1b3437646898d9a1a22338c6cd0ce1199636686648cb71b3432d46078e42181a348c7210d21192639086488c0b1c7c30246878e3e1a1a32ec71f0cb9158e38785628c3f1c342b1461d8e0e158a26ac6f709a9019e30f80668c2f187403346158c2e019a305c61500cd005630580148c13182400a46078c0e0052763c18708f91a16342868d0e7a17aa72ac5bb1ca90ac62df82b0856b16fc15a42b38b7e0aca2e6c5b90b9917562dc85d48ba716e42e94dbb8b7236ea2f5c5bb0bd5103e2de840e882316f4208440b8b7a102a206c5bd081911ee234847a88fb11a423e4ec380aa3b0a753c5c31d4d3aa62388ea89cbb141c72e42e780aa0b9a729c5c31ca50e862e083a08be3170c2f84e638b86398a6dbc5c11b6d176e2e085da9bff01546ff4e218a323882711c5c51c4504de2e281369bd7073c6f54de583b637926efc5c31bbd06a602981a88357014c0d541ad80a606b20d8c05303610c4602a8310862b015418a430f80aa0c3a186c05506190c4e02a83128beb170c2fa45f38b8617ca2fbc5c30bed17e62e185f89b67170c6d941af80a606ba20ac5c50829106e2e2841a8827171420944198b8a10626d8c5c51b61061623a818485d311cc17440b9809e02e2249c4710925041e0288106892311c4248448f88e2123a246c4710919122e238848a831f01040c742f780860bda15cc5c705710aee2e382ba8bbf17042ef45dd8b8217722ecc5c10bb1175e2e085d69d8316e4760439f8b8a0e7a75cc0411d713abe2808eae9cd717147354e3f80a638fa379c6f309a9181630280149d8b13a427380991c493b0e172830e9d8316f42df89449d7f0cec1bd4ebd8b32166c4f84ebb872a0f1275cc06d0046) (ReplayFast.packedGroup 6 0x3f1e21e8fc6860b0c74182469586361a527d4c10d1f513ece08c8fb29f9314647e446798b4219e21dec121077941660889058a1af044c076464b817a192a7d8c1bb1f613b8e2c98ee2a193169486450c38246430a1adc33506b543560ed908ea11b073c84644878656121a388c5150e213e061938f808e07042c38146eb8b7e1baa7e2c1c91f89307e0238c1ea07b032481e4fa78b4a3e9a7ebc5031fad3b0e1938ec29bff0c946ff4f4184863d02397ce7f0e5e1742869c44b081d434620783870bd5433e26084c71eed433609e8e60a19716b424950c988aa3e9a863c90512ba0b0c45d4e8583ae3a12862c1d9097d430e1f38106877b0a4415543ab87560ef42bf50c18b5612420d4c083010206a401681068c3301240888618a17f05dc0c650bd8a02151a004c03b0d1a186400482eca1770d7c1c150b986960e0a85bceef096942d626b84e5040942ce06680b89bbb07646ee50b186ba0bda857c17b031d42b617082f6a15703341c14f1d9f360f0478e83ee86a313ec19e842306a142a62d38ea6828b05140a08e24a14f0c9c1874fa3801603da119c07d1f4508ae11984e5045542961ce844f0825428e2798fb8a14307842e3509f8a3e122a84ec6cf1b7238827bfc0d71efd426e0858f88a13317fc7535097811202f404f509582ee066200cc0210032049c1998084a1270ca404250918d42019a7c5c3211cd108362958380805f00bc7c542038406137c1064f8b87ca0c3207dc0fb1efb1914181469585ba3e2c34a82ee8d7b0fec7be86bca11f04a41554229860608a4177508d891206b2845c48906560c3a844c3270619421e195830ca06f40dc0b9508586ba0e0a841c08b013d42060ed8084a0ff10ac821c39708313dfe0858f7f208541f604480bd016541ee07690798c6619440b950778666404a83ac1291bdd41ce2d485f4a0e30e5c20a506f86661002836cf85020d3e4e0268f9285c70b8c17b506b86660f841865069809a0b74775506783b612ea7c1c1131f05419610f80b0a0c7194c0b9506180fe020c200461b806e186a82fc39507e14176199838aa0b70c6416e82ff05da08a6348869c844b089411484ec85970ab4165505987a603e218ac665033900ae189831500fa00ac05c4f7b82163dea82bc3890706415627f836c9df70c9477d4ddd81a63772829c08d0161414604a8e24969f01440738b098276389254fca9f16122d3c1378a9aa09f02fc5414dc38a0a159c6e1504d8216410e06b80f6933b125c4ce4eada0863ab458e46378c6e03b2825c041007a082a824c0c301160272823c4751ee541160608a82953f411454f826915294116135826d1619410e0e081bb160941060618a5ea07f00dc01d8aa0a07b024405c4b2196422d2c0db8b36964307140dd8b20a0430ca4810503b8a7e3b8281cc6a706a53ed62788fb4a06f3eac327503588ea4042819c47715dd40c608680f88d2b1a54320502f809a0124560502d8ade15e42388473061e0fba815cbaf08be2eaa814c475204f07540c750258876408e1c7840ca04311c423983e10621407e1ac901d865a0bda80dc27f1569402e01f900aa03315bc2bd829aa02f11541998fa30711405619680d106ba0e2a809c0d1070540460e9818ea01f044c0dd8fa8a01b2ba4570826d1525402e07280931c4940262fd85f0a00f0cd429f900581a60e22801c50d0b22385260fc049183e2ffa800c4d709be08c260fc04b18263eb460f8dfd181209a46144fff82460f940834ffd839a06b22ebc58f0bad342e10f8d0a9edf0e3c7b74ffb84c207d415b4eed89263bb42454ff98a0e082a7fbc051009e05c27fac5ff1ca538b62be8e2c9fe70e3c2084ff1849a15127ddcfbb0e253fbe1a184129fdb166c1c7854c9fd73bfc2f14fe9871e3fa22a6c4211e19152e2a684d70a951c4623587109fd310847f3c5cd1c0a38327f2c59508420fd47f1c5cd1dca16ca7f0c2530b4618727efc44f0bf13f7639586ef0a5938b620d83491c5919ee2cd867a9fb70cec1bb4e499c9205342758e4a9fb312842d94fd7886236da7eac33f06ed3f4e7df847a8cdb031411e809d1d2219b27e8c5b30db212027e7c5b51f9b1b7c37f4fcb86620bda7e4c2fd1c42113439c86af06ed3f1e2108e0d0d961cb42e9466985fa19a27e2c17903513ed6286859109423ed470a4fbd9f7a1ce236ec6dd0df93f0e23d8fbf0b693f061ca84009f7f1b7438a4f079e0e1c6a7dec6ef0a5d3eee6dc85e29f73162c16085ce9c3338642f14ec785d63b1a7dbc147073d36be23f8dae9f6b386429646799cea065c374867905113ece05f8172834b07bc0d2836f8a4e08b21b3c4d709c60da21b1c36f09ba0d9a1abc36306ae13b27d8c47f03353ebe01882f6800b001404f4fad8242073414782aa860b11fc0cd83050d42199a7d5c63b01ed0d6e1ad82f6890f121c1874fa9818600d402480d70c35062e26f84eb06d50186348863300ca0184076801303160bba322c6a10c893e9e29285f89f4b034c1c54fa380f210027d0c0d107113e7e07b801103313e761cb842b027e105276ac3431da93e6e2b2857107853e6626b84e306d53e5e34586389103220421d844111052206447843d11013e56041807b0711387e2798e1e9f270c7430c4f918b5e0414335c66b1c8d3e3e2d68527034e12327c6c4dd09d6081214ec35506c2))) (q (ReplayFast.packedGroup 6 0xa166e982c50bc2095c39b867508090656162859704ae16fc21f86d71c921cdc39a839107260e3c33986750dbe19f4269812f032909d645d90f5116906562cb82890546436414282830b6e044407c81bb0c8618f431980ed04ea00e40ca865a880b09042cb918503cb180c16b40159ba6101c8ca8597002a078e502898d03c6171c4518739236a0cec4df41e3a32a374c1628a051f6a437c50740159ba6101c8ca82c50b2e095c2df843f083e1b5c4cb87bf0f761ce439b873508d23ed437086df0cfa1c2c4d2840507220e4c1268501056a077426381e503c6081400a81870d1643648d2847c880f10cc20385971ba6465479385c70e6a19f40568ec7237e228a763c2570b2e0b1421f916509a5101e20e85971ba6465479385c70e6a19f405682c504ae101c26391650569101e20e85971ba6465479385c70e721b8439a8507015a0b142038a05114611a47da91af141e0ce476345c78dae45ec21f88a2880f10740568f27232a374c2df91b1049a396c77f81dd0b8e101c77c91c0a36310748ca8dd3058a165c8e084691f6a46c445d51c1915a46fe8b290a0a37b165c2d985b70b6211828ddc44512d146161269199230a0b4a838c42b20e1465616091948513012c0248288a363095c2df917b21421ce48d88736a37304fc0ad51b782f2409a88fc4fb223d46d623484f9235d46ce1628eff1c2946c63858409235f16fc28d81e10de944362c390d8832b165c14182850b6e0654088910ca35b10bc8d5c3c9072e13748d4c13f08313f662c28fd8a34f111472a50d181e60aaa269c2b5099e134c86851a5894e0bb28d1c58509f211ea8d0c58f0741467e0f382048cb705dc32d519d87ea11828cdc42b229146660f38523048608b28cbc4cd082146562cb85831c1d464e21f8e2ea323126c388465b8cca196c0cd8ee30319463e307918d888a1182867c4fd0c023a9277fc51b2319383e12b82c5219e173c7078efe83ff01ec03c82aa83f307e40ff84eca31b1464445518b8a3e123a245c4b10b56147c184848aa30b0a848c250a18a36428212cc46f04b218728bbc07922ed462608f81069dff433c77f4e0f8e46133c6ec8e0ea30713fc12691830a89461e1588e7b0ba946160c88282a1f314942d290f8a30709340568e5b0e0246060f490269ebf13fc7af50eba1d6124a726c2bb09ca39327ccc4d71f3145fe27985cc9f333e641b6832d07113c460eb8dfa8a07140c7884e5d849a39728bec051009e05a27adcf5b0e5145ee164913e9c5b0b1412b8413083210e40958e2d0bcd45e62179160a2ef04043974f0586763a562968f0506ed39d67668e131c411bae24d86eb1d2a39d28bac5231d4a08ac0e78670a2e70cd41c1517183c24572724c6d71e761cdc264870a9c5b371c15a4483832e120a0a6c14d08a238b4724516f893612028b6c5190bc545ae2c88e649e7716f42f187371e761cd28b4c471096a2f422a4c2470a91459e12a85911eef0b1c28d81e11eed0e1e1c3840ca2cb04ac0ae51638e161b1c205516189fa18042ee511b88a6446a8afc1f30469457628e833b0de1447619f911ca2b7093416b5159848e08aa393c7270e6d455e3048654a2ab13941044fef885a3fba6eac13f1ba9442623591089d8f0db47638700a2a70b1c89f4147828e393a8a8c255229f078415950a586864292870c42d21c11c1e16087069e4b09547928fb8816b02d4115514d8b5242628a5c5af073a041422883eca20f05f42bf425d84ba441a8a2d1451fbd452609f8136a28b04fc8a2514789d60d1c1a4904b00654516271844ea287169c2bf413788a204da227c39d089e106a8a0c5291fbf169c7ef4f3b8e1638c479d513f8a36385289ec5ad1d51088e05782228e5f05bc0b5809501711c1e3978706a27711ac19f9108a27311542fa4ea78b523a9a726c5a708aa393289bc4531da93d7e03b8043007a01c482b8f5ea26b079c72d513388aa36ca898d0eb1dd944be87f836ca25b1494245510da21a03e2895c5a70a52449a894c4391f4d449e22a85f8a24b169c1f551239dc626827a2c46b1e894486273857ea23f0cec37a511d8a3a1bd288dc13f082d446602980550925198e27582068c8306643318640a22f1924098511582f206aa241c50b0936164c2415113818614c42668352a223126c2c985b4834709740d1510f8dce1c420c5c0ad0316396a886c6090c8103fe0b6816b016a03fa885c46b0a2a1bd2884c5150de1441e12f8032892316b4248510589e2128429646dd8dba14b2881c5250b4a1232880c0a502b943fe26e84eb041543f6020803d040543ee2948db2a1f3064424650f789ea13c44cb4ded89fe37b287ac5ab1d5143ce28785308db3065c36c50f19472288c24c8a2ea1df128451950ed8dde14c2875c055061600ca1b7c1a706dd3d4e2d68f52a1d3126c50f50e780a2013c0b746d98b26142c24d84830db216d2872c1a70b5a3e3c14c8495054216d20d1c1ef03460612173cf8f198a0cac1738df50831438e27b858908f543861a180ad0a0e0db278dc33d08463c6c7894fbd8a1a13c480184a11f7919de0cb8677093239d286fc52303ce090c280822d1bfa08122c6c58d094243627b9c5071ff23dcc10450dd89420b2486c8f6320053bfe77f8e14a1b73ee473d8f4aa1b30a8c2cb85b49e3b0e5478e46bd822e1af2834c31920d1) (q (ReplayFast.packedGroup 6 0x105c51c88b9235a283220bc4170e6a18341608eb31441105e20b8a3b13e638844e84417883604ac45c8a0d08a622e4506842b082d106e45c8a0d027e268c22788b9141a106c1c0444f9172283465989d1088227cc22784e31fbd106e1a188b9141a0e5c20d49a39172114c5064903884a368245ccdd3117210f44e848b99472108445c8a3b0c06240c4ad82c123920b1c8e249038842240c8e187350c1a268a45cc42111720b044ad81eb057604ac6d8840f0d961cb421089a39e26288245cc4211172256c0f582bb025636c4702840e9173162c2108f290e4639648e38d6d239622e40f08a2d09f610cc4d151cb9e4e44ac4d18e4313e53f1e2de8fc70aba4472516ce59238e3e9c516913b13a1472651d91c31c263ca28e3c45513e646544e851c59e6a22e2866c43302bd155628d85549c0b3814794442388463b32481d0cd11720b2472f8902a38739544e85187864e0c42890c2550b16461a242c59f09093dd62e29121083538f619d91b50e71029e053836c8c2711a427b8e3d1d650ace30982b28e6311c425d45558e62470c2aa8f74a38738542a787308bb717f42ed519789e6173a869c46909f20cec26a42e58926123417290868ac3079c2b045eb83b60aaa130c26103ea392a206c40f081a13342ac85ea9e1b36e472c838f0892465c33d44858a2a121273ec38f0892166c7864685867e434a2b0c5291cf9024e0498032860315842ac82c70d0a373a0eac49303aa123213cc3db1cce0c0413c864501ed470621d8441137d46fe2c98e48a37b12646e851b39c3a1efa897c507225d46c673d8eb28de711a427c86f31d7d46be2ca82fd0a2a3f428d5c0d11bd137462ca8dd09ddb147c7764f418a023d028b8c5bf22e13fc62808ff0a34b150c2a280d30705452e24a82f91f7d1c3e8a58e0906521c3a8d1c945002a23ba7e8c4991fa1445e495801511c1443e482801512b908861638220a1030ce48da422183c208827b1c59122d63d8c7ec50098a36178a7f7c2c70bd1344e6958c27042e344a42bc857058a21aa7b4c5e90bce133c7b44eb588a63cda731c1e12239383e28685e892b3443c36449578b3a383a0eac32b03aa12fa4aac523048e151a4a9c59309e6126c7f1494986664012225c5190896178a49fc49b092e289a1e4c4dd079124ce17990e0924b0bac1df4915849a396a464c4fb083e15642a78eb51c5d17c61fa8da8880f0cd48404137924a17c409b89330882101c49f8ed7083e3964367846107ea2552203c407235610a4203478f8886166c73245f18be2101a351c5fd0bad101e4ab8407084a108448a893f0bef04fc1cf440792ae101c391878e880f17dc20389588bef255c09b89330d4625541fa88c9098a13cc4a985210bfe394c2fb893f08721b0c37b48c992aa160c09b89330d4617344648441124923264aa81371266160c1fa87290dbe1cb4307894911921a8c8de494992aa160c09b893307ea1a8c8a6892512a61104433c4f308c21c942e646a3884a108448a9137127d101e6dc81371266388449243518b22178a09bc13712ae101c1a88958880f1154351435192aa04dc4ab89251cc60f2c1a8893f080e17c67eb8914880f11142c885e30e6a38c419f873b0c1e1ce4357841f1d7e464c8c6840f06ee0e441c983f7011a0c0c88b869c86a304dc2038956826f24942f8891506a2256409b878f0e4639646dc870d127e0e742288fee826f04dc21091a28f1f3c4c4a445f18f1e25641a8c4550b4e0d442ff85f08f1f249471b919b127d1e362108f128d47169c80483508307060c132435188aa2494895886712a6398c3c7878d234a24541c084f5067646c44ab8425228a24fc21e91af0d461b3c37d83511b7e1194230847d0a5a0c84062811b038a39a28d8c4550b4e17f42fa51af8d5216f421e8d7917660dec10e86f0a34b46942788948a34b11542d385f50bfa255c22a89551cc6160c8d2872b0dde14b42508948a34b17342108ed5127d3e7e2a985cc826f10742108137127d398e73189530a1a14444ac912b10cd398e2848f9f10ce146c4ac84550bfe398a8d1c13f127d3e7e89589590a32249231fc63f0cc23e7a8cfc08901613c1e77184991e0d1936304864d026146561c784471c193a8e8718ea31e25461618f8350a307035c30d517b867a1bd289dc5bd227537b62e28dec9fdb10fc7f64e538bfe394a87bc4f321ed3b8619b8ee0a2cb05f480851498482467a89cc33d083e0d4a202c499080a3b8a27fc4ff0a8944b624c8a24a227226445a82fd1115441639780cb02dd436619a90aa9ca7114c7294fcd8a0a17727dfc5a522593ac61268eb09f6b031c8894f6b9c621bda77cc50f13b53b1e25087be9d63396c27291829c9313c4716c4a11fb23f343df48ad8da2118232dce7b0cb51efe287852c8f77142c29646f386761bca36bc5a72271196e12b8eb08b8f11a47b58fd889a70784158447d89ea43ca217c50f2209101e2179148880b3efc8d142898a023a92142c55d1c5d09d62a98e2e83c713d42984195818639a200ac587002a06546e991950b2e46cc39b86df21b2125433a82c504ae0a8c14181910b6e0fd40f181e10e7210ac1cb8e2d06720d0c8cd89ed236a26020f1c2a3115a22642c68ee304e906568ca8dd3058a165c14290031c2a146486f89d2802b161c00a8407232a374c2cb819503c5) (ReplayFast.packedGroup 6 0x125c20b4145856e093c492857b08e211d478b885b0362051451a8b230546258a0a2c145056e15ec78b885b115e11c423a89250362370c12782c3118622dc29788cf046e093445e8dc51db60cdc34c48cf828a0adc42d8925049e0b0c45b847108ea06c459e852e916f216c45b48af92a20b0c457485b924a216c27484d90482081211ac4e109d2013c029823490b7138427484711bc6411c116452f96b609ec59b42b79b8624945a782b7049a241a15bcb4f056e2494238890116be216c28b88fb121613dc11b84970a5e1bf430688cf1d652d7e1208b4f924a11c448088fb121212645a78b3d1696051449284e109d208b459b821510b52d3e6f18f60967b40a47b04145924a05145c6847112122cf425a853b17092cf64928471028a240447d849917152b762388475039606b22a1c54315d129f601f847508e602540728032828b05145af4a1f817e151405845d9a0a6151631484d38c9e05ca0a2c4d3124a13a426c84710a8a051412082051bc6287a0a2c4e90af6230c160886f028a392a2a2c4d908e2159c2a285d894532ae4565847f1581287e27084e90459150e80d8ae289a711c423a8925041e06c42a184d308e204dc15bc4e90af60ada2a2c601145212d45c544d38a8a370c269454588e211d4492820f0362150e0cb8b2889a7095c2388a1f146e0b048d884d2849f24947fe8b4f14fa093c16185431651093e2a284e1049e0b4427489251ffa08b445bc471116e22bc24c88c094fb15142bd84e9056e11c44a881370932258a2a1c24f08e2138416884e9124a3ff4116857b056e150c5a78add167a085c53e84d9207a08225a7c545124a11c447d89010932242256ec2c31469150e2a284e1049e0b4427489251ffa08b423888b7115e12642a14a35826e065c43745458af6093c27482b709c20b444928ffd045a414459b8b7916962e2c10a886f10b61d84156828115ba2d3c565424fa0a22f442a281d7049e04a449282aa8a8b136482884e10a8a28a2127d051049e45a22a1ca351212065c460424fa0a213642708545049e159c49285790a8643441e24543a0a2136427085430a8a034c1278ea5124a3ff42bc847108e6159c196901f078637ec187906ca2d328a45e84ac995fe2ab45338fa9159144b68c68b9c946345a45784a29945211c420b912d1461463e5dc83231755407e239901ea31b2ee423f8b2ea2d32b8c23f8b009ffb11c423a8ffca1d30d3c38c509d8eea20c40cb8762a12736c458048cf92160b04467506d924a11c4028877510621d8c8168197100e2ccc55c83d316591a6627886990a5d40ee238833520754146238892503b612ec04082aaa0670cdc81949ef83b627ba819c1d90e613f7e27484d9041505163b0876302893dc60e781aa9c070cdc398407d80fa01ec398431188e211cc1f28310924b380c7b889250ade15ec12782471c7e0a627b8ce031ec215bc2bd8f709ec3136427482049c073d8426c84e908ea380a7b0c24d124936c68198ae0945b107c50b49259b6228a44928a2d16b615bc2bd82991bfa2c741348b78924b11c425a8db1145240d449284e91c362de47b08b7909d213646e1820b109e25948058b8b055a2b727b8cdfd053124962e48f711249263e2108425131d029e27384d9014d3dc65148db09db7144428588b6924b180c8b446998dfa183437f86990af2159c2c48f1308f210744924e8784aa0b041384e2388e201f403d84b8945311c451484a1092e28d2514c47121d228a2703c32f0785381600590d69c070a9c0c782049b6328b42748e1b12be28942388a311b8628f420b82c109322de251cc0e720a128b623884b493df0cd43984953818622b608981728f2b0ccc743478b9ee21ca23c1c4f31c691df62228e6c83e304f40f845fb88be366a0f8c25b020a07c40388017017205a22ebcf5b0ba910a627d858309363f74766439d8b06254a1c6c38d0bf61e821c6c39d0f3e3f5c1ce879f0bae1df41c6841f13de1e1a1c6c39d0f3e175c1f984290f0e10fc3c1838d0f011e0e8c687808853175c034806f08521e041c184451b390e762eb805500a6013c02883f30f161e1c2fd87a10f060e741f885ab0b5e04dc3cb87650b063b543be84251c06254c164879522b21d0a3c1c78b0f0e17ec3d085d707e61e0c76a877d084a1e0484e918c8bf7175c2fd478b8f0210842eb85fb0f4238d427b878a8bf701ac03784010b4e0e54506438d867e015402886d10d9e38c46dc8e0d0dee1c341c687830f42169c1f84423887a108421188ac8baf175c3c044239c62183471785530845175e3c5843900d601bc1f985d70f3e16243cb84010bf61ca439186df1b720d443d08a21026e1c7e2c9871e86a314641a845fb8f163c4c21084510f0d175e51687a107e61e2c2fd8a21026e01b403787970976164c2eb8e490f2a13f429091a48bf7288409b85fb0f2a46fc3cb4a2d8f1628e45164a3b80d601bc2004a3988720fcc3cb8f630c021e52516c5190f1610e41f987970b2228b42eb85e30f0e1df439d841f231d28b621c83f31ec61e5427e8e06944314942d29118805f0ca40178ffe941b014402a83f08faf1f5c3ea803293e7126488649d19db602ca4d1c13f1c45256e09380e307c60e9c1db906c917309fc0ce444f80aa424a20dc1ff05a5105e20b895b117239c45064417882e22e48cd8a0c882f)))) (q (q (ReplayFast.packedGroup 6 0x2e8431a862715b5194e32980988c6b045404c8013075a0bdc25c8a6501860cbc26c83b50e82139c1b5853f1792296c089803706960c743508a89212e189474886351f261a6484d81c7166a2b1c5508b588d43026400983ad065e13641da874109ce0bdc1b5853f09722f245328a5b022a010c02788b714722cd48078ac689730264009832f09b20eb41da874109ce0bdc1b5853f022a010c238845b14ee013c6ff88b7208e3ab425c816514722f345d1831d159112e604c8013065e13641d683b50e82139c17b836b0a7e29dc45b90471d5a11c46ff84b914b6034c51a811502260264009832f09b20eb41da874109ce0bdc1b5853f17a229ac56f8ba701861a8253bca7f14ee2b32577c0c30c4f3e0c3139082959b026400983ad076a0bdc0ac4a7f822a116c26c809900260eb41da874109ce0bdc1b580d3065e28d45e74a7794b60264009832f09b20eb41da874109ce0bdc1b5853f01a60454021902102c629dc5218a8b150229bc18e8fa9038e06ec53c907514e929de52d809900260cbc26c83ad076a1d0427382f706d614fc069834b022a02fc53b90970c4a18d41c4909b0a822b3253bd02f14d22974523831d1efe2afc13b81bb15ba293a52dc4d90132004c1d683b50e82139c17b836b01a60cbc5588a358a820e22350c31d0c350bde0fe809906220bdc58b826f16d50bde04c8013076a0c44553401385ee026453f801301320bdc80f86a1038a070451a8b1703fa2d02528cb2103fa3ab251ac01314b6294451a80130d42070452d81b3038a2b3c02e8aa114ed2b3e81a8b0694ef11c423a81ab041e3ff413b88b7206a2a545268ab714e6467c6e6904c94a340d475646a181320bdc80f8bb88027026417b901f1756296c04c82f7203e04545df8013018e0b445a04013822a296c04c82f7203e463c5288aef023629dc01b861500ce18cc3508acf0c362b64009815314bd004e5ce90d71f52004c56183031f5a44b253bc09905ee407c53b4aff848240f2577c4b9154240ba567c1150236026480f8b9d009a0f441e98bb51586058c56c861b14ef0ee45534a518132294417b4a5b81320bdc80f8b5505ee02641dc901f154e09ac5b5461b81b2186a528c473064a296a51ac09907720bda4f7c37f1c451c860e281bd03862c7481a8b5a8d7f1384274847108ea07340d58def01a63bf230cc05114ed0bde04c8619065a11cc17b831109d211d47b9464b818e030c5284619a056045225cc04d00962cb21fdca3517410f0e2c28f06866311d40c7411d8a760e2208acb030c3202642bc856714e2045408e8af5203e192c1e1411d95ea11cc08a83b515f60cc417b834b08e20c4429d8dff1bca14fc52584b915e22ba457281b3009a0c6c08e86be822b2bd408a8541065a03341c44115862213a426c820716022bd481a8ae9038e11c46ff8af1063a0134239832d05ee0d2c1888a4b07f60ed45499047022a2b9435fc0c50e310fee239832d05ee0d2c1888a4b203e2bf42bc84710ace2bec1e18323023a16c44928acf0116028431286bf07f611641e58aff0e422bc41e9816715691cc60ed8dfa8c970ed44f790292019186604c864b08e237fc578837315ea2bfc239832d05ee0d2c1888a4b212e189431a901f0c322a4c0ac909b02c62ad230cc311149602f401a832d008611d41da8afb06362bbc55a86190366063c570873103822c02577c0f1015e0144712813b1d892b5e09c8b088c97192c04c4abf8216460a317c6650c5d14fe238853e8c9711cc57a832d06220bdc525834b0c9514fe29f8dc495430a3c7fe4a7f88e60cc452dc43305ed28d65e183d3158d1d062bc84730ace381c17b465388e237fa188c473065a42c2049c05101ce024a04ecf79013904ce19483108133194c550803f146a0264099873f14b6038c3a0815102aa059c762474182661d0252dc133167d1cfe2b785790363014402a83ee826702641e58a3508e240841f18b8f205e2afc099804f00a629fc5958aef021a02fc52d8b9b063a11fc0dd873f0c1606c431d8ad701ba03e252dc133046b01b4037873082672bbc3298aa1007e03c47128087013228d41f18abf046a2e5c1e5810d02762b5c06e813301f218f47488b4f14b6030c20f809e969f026451a83e3157e08d43298aa1007e03c471280a707fa404c5c84b3f957e08d43a0c5790ace0efa11ac6531542054456b8b3f15dd026651a8653154200fc27384e9046a0144071816302ce38940528098846b2afc0d88b4f15ad06c63298aa1007e15bc2bd80e5124a04ec7128a7f1702014c75b8235165606c4140874096bf013c79c4b53821a037481b44d38c76134a5a7caef167e2e5c3298aa108be2e4454f8b94967f04343298aa102aa296c59ec0c3166f188c8244b118a823e9254fc12720dd29f609b893705fa24a253bc0e31c4928d651a8b971732116c5774a358ca62a841d88b99172a11745774925809e29f2467c47108e6461a049c47508e600f404948b78396089c71f465395de22dc0758653018e2cfc457d047153d194e45b8b53022a05cc45b8b530ca609b458888b716a6411c59f81c3022a00dc238847508e640a40c78b9b01063e4c45748bd8e2a16ca45bd035162209bc5b148af861e2e3a42dc0bd233d1a6602581bb0c2914be314919e836311c423a820f043e06c459542b7817e031c53b424f8932) (q (ReplayFast.packedGroup 6 0x177c23888b7059628c409b82c11439015e008805d001e2b940608a7101e2015a02ec01100260bac2bc856700ba054c1e3405d8022003c2bc857b01d2015c5498a7101822b940fe8ae104de2bb202dc01305d615e42b383c680af00f423a847316bd00460078057018a2b940ac80d50132233c007801305d611c409a818d002209dc56e8ab515f62c045188af107a6279c81a8db08023015c05e800f002222dc538401182b204d406a8099119e003c02d805f00ba004c15b8afb15c628c457882dd07a60c0c07d869f00220c5215bc00f156906360ac813501aa0264467800f20322b740c68ae908e22bec5808a310b6223fa0c6d01915ba150a04cc56f0af202641f740d581aa05660078af481ab0ccc02b80c5001e02ec57283890a822c0a04cc3272059015e525800f80be02ec00980c3017e02640079041148604d445b8a69149e0b2c52e82dd08fe0354523818d1492037402b81590606191481841598596297400982eb09ce0f4c53183330762415a02bc00f01860354523805f208202fc5218099116e293c09a8a690596297423f805700260b7402780bb148a05641e98a6306663a148238a5304da29320c6c0130596297416e892502ca291453383d702b33df438140d58186003c04c9041026a29a405f8a43116e293c1658a5d08fe015c0278a3901a9015e00984710082015c40d40d5801e030c04c80bf148622dc5279041026a29a41658a5d08fe13a42bd84711492295c7258137055a296202bc4771499003e04c81fd001e413c58b804f01222dac0ac80d500ad05660fe8b172016063202bc00f0132004c0fe8b1700ae11dc5dc81d9209e013c01e80911c4a02ec2bc857b01d203bc0aa8085066e40aa06acb6b007a0ada02bc09903fa003c58b904f116e2cbc027803d0122389406a8b6b170a015c32b815915860ade30c818d84de2a9a0acc05b05023eaa02bc17700ba0632007c09903fa02fc0098135001e2a2c539847705962a0402b8a87056e014c56e8277057e2a8453c81590b62271417e810513d50afe5438a81002629bc34a8a6d201605a215bc0bf001e015c1658a810026026409a8a8b03fa29cc23b8a7508fe05641688a8c82b32a1c545847114f216c450d4057817e003c1658a810026026409a8a8b03fa29cc23b803d017611c4199815914de015c53a847f103a3a1480c8a7904fe23ca0acc333002602fc00782cb15020b7404c8135151607f45398477007a017c05d805102463a140428a79039629d423f81450d2e0bba0a2c17700be017433286cd033a0a8c257405780a62b747429018801f003c027803d012204e4712400f809e00f40488e25013222dc09a81fd00ae02ec2bd8471001e02e410782bf056e0b2c0ac8145160a2b445898b0f08fe04dc1568b0c82b3035400984e70af215ec2388ab301d22adc55c8ac1145205540bb82dd1f6204dc20c81590cbd0b2e2388473214d051600982b708ee024405d80b90132013c01e8e25116e15bc2bc857b08e2159c30c816702063dd479b88cf028a0bdc5568a9705962a8a17bc0910ade02ec05c8f37028a15ec2b385791eea004c23b88b708e209bc5ba8b2716ce0b2e4d8847f13fd0ade04c8091001e00f409a8acb0c322abc0fe8b1d04de2de20acc013007611c40bb84770c0e04bc4ff4135866a14fa007c0910176003c05c401985ba0bfa007c09903fa0244027803d1c4a03542bc857b01ea03a40aa8159116e017410780190c86003c3328ad315a20b2c84a401981aa026445b804f00b602ec81880f70796233c00c828104fe2e0c5a8905903ae04943ca8b86803303545948b2d04fa41645918b3303ae0062007c099041e0244027803d1c4a035445b81fd00be017400986430c7a19943248691056e0b2c5948b27055a04d4098841f001d0b2e0fe803d00ba02ec140827f161e2d440bb81d7207604940cd808517160c9c23f8b82856f1a2433282b705962c3c84a8b28856f2c9c84a8b0c82b3026445b805b00ba02ec58d8b3502ee02e41078b890502045632080f68133031c05d85790af60adc3258b41009e024401e8e25013203d408a8b4702a6055407441158c960adc027841d007a0244712801305d615e42b380f1078d026655d81671692117422d8b45168e0ccc85d40138132045417b80130c960c4425c4013822a0564089801302e5024e0e281c703822b3c59c40138ca202640098159022a18cc7c183ad076a1d041a5852f213618841888ad901262b0a310c09900260eb408a8a651492291c22d816314cd14be74886331c0a027a25cc2f7022a031c5a04159813211c46ff809900260ed45518aa70132004c1da8159155e026400983b5075a1d044f7832f023a2ac20acc09900260ed41888a45022a0eb417b8a99018e1d041a5832f008612e454d81290d7e056454b80cd14da425c10b852f0c4112e617b809900260ed454c81c50622291401a8115075a031c5558741069604647c9862508b6425c8418aad14da05945484159863a0bdc04c8013076a2a640e28311148a04541d6804d018e1d041a58043097229b4027871902b2043451c8a8e8973026400983b5065e04a40218def152e11fc52283ad05ee2a643a0834b09c213a423880af212e085c11786250eae19840428fb103a605dc54a42f785ee026400983ad076a1d041a5811514b612e453280c30ca6) (ReplayFast.packedGroup 6 0x30bc1a78bd2826b0bfc1e2813500e601c403b8761109620ec288858b09e60e242ef87c31d9e118c39545df878a04d442584f300e61d84288803d0082010c15fc363083a45fc39586ef0a6208dc28382be8aab15cc78b43c78586436a17bc2f7078d017602e8c2e85ef128424c8828826b374c09a82ff106a155487e8237107a208c2c3813521ba3ef43b782c705ed155603981351ba61d722a1c2c103e10afe3318368842300f402081eb1ff107c61638554826b04d403982110a861c8c6dc82bf0e8a39143c787670f4a1edc80182c703e21de215fc433057d150e15f841d026a12e62c5917e84230844395834d8b163b3a108c07100ee04d4295834b071600f42e485e10c062fcc0218d87069a01046838bbd0a1a12e427985bb00e61bbc37a852d0a6211dc41087530422400a25cc4f30e72118e3778531046e43f215fc1350a5617242f0807100ee0afc1a5838b0c06240a15fc2bf007e010c1e083f3026a1edc2c887ad1c921e8a15fc1350a5601c401e804300ee0afa09ac2ff0b1601cc3ac81351d9e1c8c6dc8dd908c61e4c03987591c8a397c3b6442d8b2216da17fc03d00821c0209ac073007a010421681350e8a12e416382fe89731eb427b80730e8a00f402090db05ff1be43bc413585fe12e427b81350bbe0b1c31085428bbf01cc2ef4621807a010437c44b980e600f40208753058e1be43c442ff8a020bfc26084f700e61d4c3e784450bd21cd433e84631d561e2217fc03d0082162c17f84b90e6a18342e6841d21fe3d7a17fc59105fd10b63da8507103e13dc310881f09ee11a40398759059210b43b6462180e61d6486d8eab0f25177e3a38e390e9d15560f085548a871dfc71c878485ff0bfc3db452f8b36110c2f145059cbe1de225cc073227e385428c874688c70b1c7a5442d80e61d6428d85bb007a010c72f85070f2607841638f4b05824484340841d0dea0ce41b643259cca384c8bf42f79cbe1e6a0acc049157d04d601e8043068610b482a40df8c0238ea039c07500ee01cc75784be80e70bdc0ac8463064a161406f859100e601c401f804300ea01dc25c81351f1e1ec424c8e6d0e6e14bc36f87bd0b6637442c783f31d761e9225cc2f702b20c9423180df0ece00543bc83c50f7a12e42108e730f5112e627b85850b9a1ca475786df0b1a1ed20acc463064a056425084b91d5e141225cc4a101be3c8c3918db9086212e229fc4311c263c8a0acc2f701be1784038807500ee3abc25f838b1b4e0564301452f8b0a00fc02187370e6a1b7c30685b31e260fcc20e83c08a0b056441a44b99d5e1f52192c0df05ee118c1e2883d0f6e12e44078325088a1f62192c4251e261cb43078324897338dc3ec44a7887e45aa231c82105ee1eb42318823078b163c1e244639e461c8c6dc80df0f9e10c622283508833111428c8fea878f126c40d42ff878e20f441084f700e200f402180770fb238e4407842705fd0bde757807700e200f40218433057d037e01f804100ea01dc06f88431d5e20ec23184190f86209425f858505ee0f1c425860318f63424137826d0f163aca1e3c073007e010c03b858f08620f1a20cc15908310bde06f88430b26165c17b882e88c701cc038807500ee1284744441981be3abc421884b0b0620ec20c917f0e561bbc27a88251d8e1f8220cc34b1076210c038803d008601d403b8825097e0e142508d85069e2fc21e3c3c11f820f1a1e2c073007e010c03b83c5072a14121e2c03f008614ba192c03f008611841f9854284f311a474b40df80e600fc0218077064a12e429f8279072a10041e0841d01be1fdc3ec880f232a1b2c3968f131041037e19284b90a7e09e41ca803f008601cc03b8401078210742c1857101bd0b7e1fa85950b6d09e613c8073007e010c03b83c52256100213cc53f064a12e4039803f008601dc2b2858122563cdc20084390782107406f87f70fb2208440784f71fd1037e79b84392256037c3f383f510ce3abc40f40df8b7211a478987290e461cb435b86df1cb2183c20c87c70f960fd42ca838f1ba23dbc37b83dd08c616dc38584a709320b7c08680df04f11066789872b0dde13dc76390990832202a29fc03f008614fc2a1c42b078114fe039807722821002297c435078d14162008435078112e6039803f008601dc3ee883d225610043ff83c107ea165420e84b9106a141440991950d8e1adc7b782fd1056169484c4505807e010c1cb8eb50aca0f1225cce49104510667f487ee864b01cc01f804300ee163c2fe8ddf0ae2169c20083c4862b15f41e343118aca15c41e342ff8686415c1b142f79f1e1dca15fc38906c50ade2c18fe4813b022405e809d233d06362c28fd0826b04d404282bf056e04d4042801d05ee3824187818d13450bde15f8135010a111422187c6857f04d4042843921f61f8415f844110090afe09a8085087243ec3f0843d2336205a15bc43f088a1f2a0c6cf8f09d60dbc12384be82b3079c282904a826b10e487d81350fc6015421c90fb026a014c7c88441100d04d621c81351fee11143e48449027e1f3209ac05500a6014421c85af0cd503ee19290ac81d3085c11e4099874e0edc2bf405d9b060dcc6c04057a08a2d02008c00f15ea003c008805d00ae053c04c816881ab0b0409b409983fa004c1758135212615ec0a784e91c962bb426c856702aa))) (q (ReplayFast.packedGroup 6 0x10841bb8e6f22fd1f1e37f87be8cd3145433447c3817e308a142c5bd067a14c437e8e31050a36f23dec0d1065a421208ec33502391eee1a58aee8f5316e479241ad80521ea20c0c18103591ede6018cbd042e330a3dacd0304da350a3d8c45702d5032e06580848f5b032c16c429780a2014c14b47a9804e09920e7c053039e021215fc105057d1e96288850f0a1622123d1c45d1b351e6e01d8039006a2f7a3cace9b1b691e4e12988c48f170cf420f840e8b970cf48da4553898a154c2e5840a8f13153c36591928f0b162c16089568eff33cc69a826d18c51de615887348ee704fc821476f87ea1cca3b6c4531f391c9623287250ba512062bf83bf05d6004a1e6c5951c221b7c7a28481079a16ca0a4c26302920ae23b4c2a30b2e16da3b3c5110de11d860408f188cdf13d43dd466d863e0bba13cc25504f108f6307919c833304340b9400d842a030c0db866d047a0034337866103311cee0eb81d3040518fe2c8843f0bc50ac616082b08bd3133426491628bcf10fc2a785e70bd21b2c7a84115836e18fc31680b10016003408a45dd858e3d722a7c43f0e763d5470784170bba10fc39d8f550a9e17a428c89d68a9f10fc39d8f550e5a10842a745dd8c021d8427e85dc8ec310d421f873b1eaa1074396854f9caa179c2f4854f098217344eb430b839244520d0c1a1096644f205bc105198a069c2938f530616097405b915e8c93192431781988ebb16f48bd4759815a43fc7874385865a0e123abc58b1d991cce2cf82fd0a2a111c19f838f0e660dda00bc01715ad186600b8618889f005c2274755802e44c23a9c01721d5097600b825c829b005c0a640ff802e03fa3a7c0171d090af600b82bc8e8f005c6ee4745802e382a1a2c01706890e6e00b839a8e83005c712470f802e37ba383c017197d1be600b8de68067005c0194085802e0212367c85705920b1c46545898b12376a35fc5c322851a8609e8e4c8d3308cc82e46958a5214940d54689802e0ccc740468188763fa233bc0cb083519ae27a8fb48c2716e430946638b0a46ba32bc5bd1cc5010e20f80428ca7162c74342e589c60b92180c51b0601192e228870e80330c6400c4649817e414a323c4e31f3116862d086768c8b16e488f46438b161c1a320c4dd228d18d62de911c8c4f161c86e4621866a3a722a6c03b20d10c160dd8304898f10fc2a642b18c1a19f412a8fb9098e0ac230bc24105a5177e2d5911881d306dc30b80e88ad315942b483ee8bab046c08c85b68a5b014c0278051052e0b4411541319dae3a7c25b40038232023405f8fb3055a193c7348647000604c2282c01704ba391a203c017080d118e16e831905dd0f1601a80bd0c150da62d7810507dd0c3e17e8f6e85ff165428782fd09360bde24086e506ed0afe14b8f43053509f62c88599141108461998b10826b13c42ca83f51c5901de28786ef0d5e3c1203ac6df0cea165c151910d0506125487c40738676143c1bb40718432085c68c405d9832304410a8c2c80873b5c21d8e590d9e4672020c11101f100fe10190af041100f600b80511d41007613e904c8037135c272820a802f0bfc039807100ee0e2400d801d0eb2147440f8043007a005c17f87b5078a20d42dc80730eb20844283879306d20b040f083390c25007600d807100ee0bfc1c48017078a00f402080430a1e007441e87b70b1613cc15f401d826a017401f849500ee0bfc00e82f71f7e4324186405d878a13c42798822807f006c00b83c5007e1ef43df86ff0dfa1b7c306910d214614143b3403f8b0e006c038807705fe04d41c483c5007a010c1b18367007e1efc37f86df1ba244343ff91330edd00fe20e91b30b99006e038807705fe04d41c48017078a00f402187dd0faa1e8c3ec858b09e60d8c1b3841d0b9a1ca436f801b1ba244343e391330ed1005e17f83c500e6005c3ee87470faa162c27d85110fb23b3c39586ef0a5a006e25087ce802f01cc17f86210eb2143c1e2875d09f60cec038807706960e1409a801b008201d400b8439007e0c3c39586af0dde0ddc29682f9092a01747df81ab0eaa11fc676403f807e01040218cfb18da09bc6a74017826a3e9c00b430f89f6162c2e785cd069e177a02ec0730c4d005e03982ff0c421d6428783c50eba13ec2c5807100ee0d2c1c28017017200fc01e801b003a0104021807503560c3c3aa805d0c6a118c1b98bef18ea340c68f834f0ba9118e03982ff0c421d6428783c50eba13ec2c5807100ee0d2c1c28017017200fc0208c0717ea118c60785d584de175423f8fdc8c6b0f14039875d09f6162c01f803d00822fb46388cfd069e09bc2ea872b0dde14b4313c4770ea5188617f862100e201dc1a58385002e01cc05c803f0c4e18d45fa826f184518d6310862705fe0f1441a84fb0b1616e4038807706960e1431a821d0c8245743918ece8c8300fc552826f16d118d617f83c5106a13ec86d8dd70f25189e17f83c5106a162c2dc851d00e201dc1a58385002e01cc05c803d0082010c58a8cfb180e2f841a78ecd0e56447c10e8cf88c4301c403b82ff06960e1400b8073017201043108b151632301c67c847d89ea086410e847d22ba1bea310c03f007a01043108c7904063194168826918bd1886137826d1a6e09bc01e804104060b446b245df807e00f40208bd904de2f82231c03d0086) (q (ReplayFast.packedGroup 6 0x4a4168870701f617b400e85c30a5600241d883af07460eb47a68af51f7e15142bf81cd05160602004c00505a2007406283630a563d3400440c5876a057a02cc4ab01890016295844f0e0e007402c83b50762049c0ae881f000a03ec29587c31f7e04241f0c49d1b160c646c241098f36042424f88cb12ad04264028108800b00743838059076a0ec40ae881f024e03ec6fb8cd919be2f746638c7f000a331c0df8cb880b31c1c00e852b0f86055c0af83ad103e20d41f0816500b2188c252881b0945129683c882280b3016403284a4906b14ac3e18c49198e219c492481f82ca20d2402c04d0092328a3e1c337097e42dc03f80fa8e0f007410082d10405151665b85448ce335ec6998bf1001a3482004c52b0702031466f8ce317ba32e466c834f00111516062892518910016087834f000912ae063883a818b031441d44a38c4620d40b984a30ca1113e4a482d287c300dc01c803517ad080610082d2818b03145ee42f1892e128447f420184824412084c9c51cd1007651485ed021204a400e81d30556068e8b28dfd053d03ee1948e9c803b14ac51481090252210c16885ed003a170c05480a50402014c0e687070e1e0aac18b8ef104ee0a2c6fc820509b203ec81e81a3073615fc1d783b70ce103ee0b4814f01f611dc0ac8c7705373dfc64d826f1915056624f8545093e0564402826f192d080608482d11f1a029451481290bda00740d5812900de020c19482ab053e15f4174825c83f708c471f41af82523b8429a83e1092504265148a3902ca113c1ff810900fe020451485ed003a28e40a78153062a0a6c169805b0bde170c29580ad03fa07ec1008241042213b46fa82f11dde06ba178c14f18a214ac40f84931b8a0bc43e18173094a194424e84a38c66208c63b449d894612ac24e8a1a889f28a451c8165089d1296311884a889f14ac514884314720b4c06785ed003a053c0a983150536176c30b81fd0492314422784a51f7e378440f81ab062e0bc431187c3109739a40b9884b116e1942178c14f05e128e61698aff02d128d62988e770e0928a600e816b029e054c1888f37207a05ba07dc0fb1892330c67181c512490c562b58314941b00dc01d8c6c87e308ac0e683f093df2ebc22d8bb4938b043408c8c94919706fc68240b3811a02ca45bc63310451f0e05f87c3180e09bc5fa484386663e82417c5a91051208e84d8842903f012445b480f8092232a00ec0ad003919c60b2815a8ac3031c6994477818e208a1f8cfa70a5243ec33841ab88aa100207dc81f1045007619783a5003a0fc4200401d876a0cbc29580a5015240542b082eb0026170c03f810902520b4c23b824103fa07ec1008faf01f60b8c77784ed035617bc05c801d1086310a00ec01d18d231d462b8c7718e22fd462983d702ee087c1b98304803b426c31886330c7619440b980bf00390fc622a85a71f4e0fc2269c4d32061188e089882e87e337fc1f845618c4608dc29585db0ac202a4169812903b612922b0c623046e0cbc2b08df1198204a4054870e8ac314ac80a8623046e0cbc1da80a9014a0b4c094870f0ac2440c05c8dff103e336c63f8c49101e338a311c52b202a330c2959015076a07f41784477865e4312178cc49199a09bc65c40a38c46425a004c32108ee0bc40514005801243a43128004936311d42bf45458a8a31da402cc891a0a201467d4957992a351469e8cf117ca3504024810d0642070406190e8924b37cc0ac8c7e919f3124663826d1971232e026804b191922de025804717f5219e0df81c71975215e82381d1220e063a42ac05303960212421c843190a09bc649484b909631840e08c4c909706fc0e38c54908709ac1368c8685e30bc431247a38f4636923f0c7e107dd0bc634682f0907b158481e44a5866e12f4301449f895a129424f8a1a8197013c065483b9986030c5f14835906a2f7405e8c02906b030c05f8bd2803b306c5fe801d185520be08c810d188120ae02780c9010920a679b903c904b02fc61c48239eca305a29ac337080114ce29a84c10a6520862108724822f044c08b481f8182300a25ec4bd144202121aec35d1f9515166218c6d009204342a2481b97b2310c6368035009204347c548179b3e117c6cc481382420a3c083480f863a05622a2c03b1f15045e08b810b190102ce2a280b29017043408d8c44900b0c840ac47ff81ce041a2e0cc7308b631d21f5cea5048e4002122caf7048a2edc22e83eb10262eb2122caf7048a17045db845d175a0ca4094856d0aee2b122e0cb5704d62db22bbc40107963dea2b6c32907ca14f60918400848b2edc1228af707d7116c5d84245976e0fac2b685770b8a170c3ca83f1024628343ff8bc115ee2e7c402880b102e0914407853d16ae0b445a181b71f5a2cc229ec5c30b82070c0e38b430a7a2eea122c0bb018e030c05f80851686298454282452079205e089881387622aa2407c04d1cd1202e01b803515520554530480586320eb45c9453d8a7a180a3ffc3eb07fa1ffa1f5c5770ada0fac3ffce99176d1fde01d8eea858b0b1416388548fdf09ac1378cee8fcf3e5c23147e182c60faa3eecf2b00651f662d583ee8fab10fc79e863e8da70be47ea4115842e045213ac43d08c21b4c36886df1c6209d42db47cf887a0fd436191948ecf07843b342f385e600ca3e5c50f067e) (ReplayFast.packedGroup 6 0x2fc05945c79c663fb22e0cceb08be36aa208c54f0d9610422d5c45908b6333a2ccccd308be35a22c4c45908b6339a2b6c8c31d2625922b0c5ab1dd9154e009834f14bd151600982eb015a07ea298c3370666151a275ca132346285a197c33321550456197811489bf004c19083191749136e6c88daf1a49134e27d84250e4912ae2e985530ba11296210849c894716ec2cc8ee91cd9127e2c484f70cae1caa24ece330ba21c8c72c8db90e1911de21f842108c1119e4ae82c71175113e84b847d20f910a62d385f487e3373442d43e18d360c0a1e2c52b1f290ef608683b781ba134a1d3c0dd20610e8e2c18e1e831b164c0c6436b89e61efa1b2c04707890d8e089880a868b06d485f43298b0a171a17bc51505ed0c562c585d68627142c21443118b561d52182c5ab0ea50a6e6d08da508b63392132c5a7224d09062c191968463193c456420b8dba11ea07dc6cf01f6258c161890881f71b3c46040cf81f6033a0c2c01511d505f626b84df0459041e70c8530819f26744ca40278006033c8398ed3004e0614397816f00f60902013c003019e41cc769816b02da048c0838027046602e20acc35902bd04561998362819f0454067814f02b2000c06785a9024e418415582d482b3033c1d383b70006170c83085f309ae1394004820a819f04540b280cf0a561f0a067c1150462054c00181151d0603a4830852b202e08c40b180cf06220c541f085f305aa423c13b829f02fa33944128159053631ea067ca3b065e033a120d08f0f5908c600190610b86057c1d183af05aa0b5c8478f4f0b52215c00d422f817e030c5ea40ab8156057208ac003022a0ec41d783a320c2170c0ab82d502520aac7a38f4f207a13847c28168819f0b5c16a80cf0e9d0456830815b024e057400185c305aa0aac7a38f4f207a138408a41af8f82107c40a411592b605a2038c1c31cd10176038805d035e34ba087c10f0229080626c84e706c907ee26c84e706d900761a282f3003907667fd81490fb906be10f8d0c8357038c8c4411584fe04520c2c1230ffd05f60bc869481970764065407180e201720bdcdb3020d05de26e8f2082eb135c8aa41098b0e1c2445e40fb8942126c4c840e986520c4a073c50706d5016627885851fa63f6202bc22b0462014c27581ef03e60072006c529045d00161618678800714ac002800305a23eb402c85ed0bde06bc09183e30802020c155828d04ee0cbc199831702c615b47d685c302ce003402b895b206a2bd47568b1716822b6459781771505015e0ad83af074615fc81a903f15ea3ab402b8e6902262a9a02cc0030a5601647d38ee080b3000c002812305a2170c07d805902da039c0ff82ab010610041f3912b0d4217e441480b909c2055c0d6809881cf170c14685a91b6620bc270809902ad01662ed8fad220615b409180510b8604fc00b816102760fc400680e703a60aac1de818f051a041426d817b0132100418b83331cb608240a98a0d00b230dc6718d331a42158463b811301d101660c080590426367468e8c351a62085c44040e781ce3eb42b68109218642d42fc410980a20a346d984e509c6061400e40fb800600147d691030ada048c16885c30a560bac1da83ad074a0cbc1d9801308023e1435f83cb02060aac7ca815b0d4206cc0b0826502ea0424006849d01f611dc2e08037022639a207dccbd0f6e336c0d58304803b00cc1cd82e88007001400e83e302fa000c16940598302128424d84f30b06279c4ff86811385000e0028123003a0f8c29a80fb1f7e176c0b185ed0b86114c0fd83b101e205748c48e5f015a059c1f1812308020ccc18b80fb02c60fcc001829301322d5458b826916d5000e87b82370872003412087a50a621bf4382860d0c1e119c02c82010b06173c2278d7b1a0a30dc6a28cb5037e000a227c4a109363c8c4c84201842628d202cc18104020162109c421084a262a0fdc01d000a048c1f181fa840335ec65a82ad1ac50076002801d02fa0ff40918051051505f60918401010637f40c7802d02fa041c2d4829882ef05dc10b86488347084c04e401d800a048c028801d07fa0a2a084cda31b3e116c671401d800a15b400e80f107620e9c1db81a3024601442e181070b5236cc27184e105d215fc12e813b02da20bc0ae401d8a5604242198381003904260d183110bf2138c26b80050a5608041fe81090a560e0446785c10f6a116c680826d1a810a2e3a282d28403048c0fdc401066600720d1c52b065e0ed41699005003b00740d141ab99c2300c1b98cda803b0074135826918a5068e69b8c6504da33d20c0c93f21de2872084c43306da0d940558388818b044c30d4059826e24e44958733128900766788c5f04de34da006c04d0096011c6064005800a003409481d3055616a40d1400d800a170c10085ed001a0edc1d3801c801b170c00282010bda00341d783a3003b215c169400d803a057a004c18f1f0e26c2002c52b0e0e405c383801d018a0ec40ab8165018a0eb43838005025203ec2f685ef003a0e8c1d7800905a2016400681aa818b002400e800505a2016438385ef0bda03140af815d08aa0e9c1db812901f610040b2800d8252020c155852b1e9a3efc2e1800d051615fc27481fa801b04a404182ab04ee14ac7a683e10f36203c338849f1cd204346488bdb193e00346474009800a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c274805b024e004c238807d066e380c0e79067036603c405289ef165e2d5452f9021009604640e440a588ea11cc05241c98f6a43a2049c38509d2004c01d82eb15fa003c02d812705962f241908093069608040fd8333153e034480583cb010a2b6c0d981c9158e01240868ed9074d07261e584e900260f8c0998619178e2e84048905b06e62a22049c4e9070a016c23a84730e7e0724049820781e202960528032839313a41088bca812713a439f8013070a016c09382cb17920c8457e800f00762d1c0498207206a2d6408c833100f6072482e8b350a56012c11f473f89d22eba165c4e915fa003c009803b08e240cc25a807d066e380c5a3852b20ce073c0d98b59166a0464025823f09d2004c18c8ba105962eba1fdc73f046a0154029805109d211c45e48b3517420fec3d447af88e21ee43d984990f5d15d611a8bb8819f11c40678993049e266a1c2c57509d20e123e1c06900de0e223e0c43307051ede8238fde89d313a482384e90f6e1f0445747b789d21f0c16890470f6d1d3e06983330e9d13a616990351ec106be0d78421084a1eaa103c4e909b2081a3e1d0350f8305547ef47b796fa2ac41378b1e8f6b004c18c8b9c8f5b01bc03483828c4723343118e8c8f5311fc3f547a3a00245d236dc5830db51e6e2a581db229a3a0c38380818102020c155435f86be404a383c4bb0a950b9617289ac8413418484741d984064604104414b83b2052c0194215842a1c1a386c5970e191dce01b803b18dd1da62ec885e8c3712247b8457d9186186c43643ef8afa0fba3a9c39507dd1c362c98900842b08543a945eb9a2234a410b8c20873704942f543639aba1c346b0411186c6044208bc0cd1bd1044608b839b022230fa3aac7ef189e09a462e47538432302a39dc43d0f951cbe24d84a1114d1c3622e8ccc8e0f342c60a45078e7600fe283803e8487148c0f382430489131670884c50f8d1c16220919c8dbb0fd43b446db893645fc70e836a856f374415b8715098a3daa367d14b1ba11a8624a82f91f7e04da337c49b0cdd1a562c38768841713c410542458a0e0914104451788d6145c3ae467193f20a8c47346638b0645fa324c5830c91106e125841a8c93162c51f405989420162251c46b094519060c090f08c473a3c2b6461f82de1ffc0b645b38b0616ca0c2c1851405186e42c8015117d17d688b89d68be7164489f45d9911a222400a885082130954084457b92fe00544694579a2e21bea24fc6570c3d094e234849e80eb094c03a456f82c60a7a2b3c313026d01de27a807685ef0bf417b43858ade0e122a0c51f0b5a12c485e8327213d12062c587a8882b168c12b870a882717741e4cdc70829043e060810e87370d8c08b8c4a870b159c2bd8579090101e6040807886db15041c243578f463392174c08b011a2f52122c35f048a0d5a159c175217904e619c82d281cb162c12a82b280f301e41c4405d80ba16642f9805d0b1203940ae816d0c06437c81e405d80ba115a072c05d073604e402e841302be03941b683c905e60b4417445718ae20efa20ac2c71b9d0db609c860305a90bce28381771cb60db40f681e905e50f261c0813980ba04e41cdc4570b310ba622b858885c70934280870104121cec85741398272093428080ad122a057c0bb81ed03d20394179836c8273093409d813905d205dc0a783c1065a0b8a174c24d0a020f240a78701041207a4019839b031e0ba403d83828793186c0af434386860e0202ec13f00ba0f24821405d882a175c02e86028b57205c6714415882a0d0c3b9441580ba0e02209d015057b053c1e0405d857a0172174c32d064e0ba21a4c5e31cda146428d888486730aa4153808485cb246c4d4801511b1026e2c88fbb0b690176126850122c2104c21c85f700ba04fc8dc904302ba03c42718349068e19047c680a9030e05e486f864901723c0404d8d2b19a2359c6578d13184e046c06385d881371594172809b0d2a10944ba8999130626ac33189a08137159417283390c46109404d899112f23f244b5409b89ee3acc3918db91cda04dc2a1887680bb093420984390a0245842fa813f2372410c0ae80f10672138c1a483470c823e3404d80a9030e05e486f864901723c042b282e500ba1a5420a82c112a101762b282e50b020ce431184150b5613ec767872b0e461a9c6dc805d1b7e39b4442441589ee3a8c789867120721caa209c397082610542cc8177029e186e3de83c08beb10e4126850122c204fc8dc904301e2138c1a386411f1a061c0bc90df0c923c042b282e50bea186c34aca3f13fa28ac51b89db0cc70fd433145f58aca0b9431184250b5619c487186db1b7217d2338c2c1026e126448c46499f9640742a34623867215942c082e50c923af477f85e30e721cdc36f8623127204dc8de89608c93271c4f68fc91439188e3118981135246f44cf46238dc213e48da847b117e126445a461b884a0b0448e45f59cda03522d5c2c1122516662cc85aa8be736dc27e8fd7070109e62df82788b83186c6af437f86fe17022ebc5d71b4116262c485f48b83359c668845d1ad916ae66f8d9d08ba36522ccc5f30b810dfe2d5859886fb0dfc1be80848c37333422f8d5c8bf707a401945f599d236a422e8dac8baf17ec67245c18bae33822c4c5890b8117ce22c845b19b9175e22f8d968167) (q (ReplayFast.packedGroup 6 0x7c21980330f890a5e3e1801e806701a403790b88047007c034806f1f9a10dc1c1401f803e00cc011804f036a3394412810d02e6193c314863b1afa0a047d19064835f1f8c0d784df0e9106be16385e90f01009616380248067014465440258bd21e7a011c0531a45008602a8f131b221fa4745881c803f14b4873801f0042105c011845310221f6c279858b0d0211543fd40238a5a00842e486028043007c29685ff108e1f6c0108619102100862108e37093a1ee472e82c10f2d007e29685c921ce01ac0348021003e008c012806d00de00cc3018a21097a114c22a81af0fae20342a687f2835f01ac0378401035e107421085ab093620220d7c58322fe1cb430781af0fd61b6c3e441af87ea1c141ce87d2806714b487381af09be17fc21c804f00a205a4095813f027a115c019829705a210cc0c540338b06015401185610066171c2a484210b19171e02987a10ec61dd484e82c31a2d16363c3876b21421d422a4cdc11e5e16343c385490ed506be26f85ff009e01440b4813d035d137e029804f22b106be2c185c90872013c0288169025604fc0d785fb0b8e1e8426f87868bf7160c3e284df0f55171e2e48051009e05a409f81af0256160c21c84fb1d9a1c8c72c858d03c201f22c6c7631c4e1d42296d0e70bf6374c2c685e90a591636035806900a6013c028806d00de20e43018a21097a20b424d8c371a42329c6bd8281043e171a296c79f0bfe10e442780150ee21634296882d0ebe39b439a867d0c21186609f917c8c2307841638ed1025645f22b9c8190f0e0b1c3a843ef80aa01442b983ee8bf7374c41f45e9827a45f22e3c7710a5a1d7a2dac76d0fc9163602a80530aff147c865457b9dea174a241c43d1c19088e4d489f91dae284a0cbc65b0ba105c612b82c303c21444375849b0906065c09586790dd203d4308822302e115d621d8ec88ae3125c10545538a1e3afa10ec4fb0a3216e421284451d9e1cac39186a70d5e36e46df8ebf1caa178c04e821d0aae45722a6c4210f9d152612b859d08251516285913b1c55150e0568edc814f029c4d3426f8aca15c20dacc29036a3012117c7e701d906d62a181b5186209bc5fc83b9076a30f422f8c3a836b014c60981b5007201445ff810d00aa30cc60f83190a8a2f5411787190c2a09bc1a78e9117f230f48248151180115161378bf9029e45f22a1ceb9181113f60ae83bb02ad13be06b90d6876f0f2c1db44ed84fe04347b344e9851a0a4404c4335866a073a273c63321351386018902689bf164479741eb9ff607aa26cc45d1a7d07ae0f580ad1ee5132e219874505e511fe06e828101ed086610c8a1e88e70fd420b43eb8936125c4a642cb817e0dea06fc2cb0bb6260c06f857b1bae243a06fc983059625fc72f890f07d61ce4377896708e60b1c43980df08fd11ce4c18967088a0b2c4bf847308ff25f4217897888e718048bc84571afd0b2e4c08dd7121e0b2c4c1857b08e625f427990a30a861cac39188730dde36e44b3844506d639b424a847e88e7375c48782cb130615ec4c082c104aa162c3d3897f0b223ddc4398523048e0fac39a860d1f721744277841d0c2e3d0479f805d054e0aa4298882a87d710c44b342cb930213646eb890f05823ee439587290dde1b7c165914d12ce0e044be836b004e0fac43981e11f8e25dc229836287d712548a6897d1f1e11cc4bf42cb91a6132c439897f221a1254165897d0b1a25e2165c5ff07d639e4165808121551366279897d0bfe456a265c3c70586190c279842112fa394c4bb447f9f1e25ea23ac4211c4d11ce24d897a88e30fd46cd444989fa45342fe8247219e152486c87a287f713cc34043ab84aa162c1608f5b21450e16317885a86db166c33d8449071e1c9a127c36d049e22c425088b286db22ac39788a882870e7c0a1893303da17ea198c5831fc50bde27d84f713250b2e73c82470f350a7627d84f713090a16163888284eb0e5489242438b3e0bda0c2c1851279003e0078242848b003c12241f9801e07e211fc00f1f0908d600786be8133003c04c4225801e256a108c00f1bd9081e00783aa8403003c11241fb801e0a720e4c00f09d9052e007857e8267078476840e592b24652067cffb0295029e00a8916814b257c71a8926813f164c285916e812716442da407d8582039202dc4210b8d0116069836c806716443864017883e09d2009c4f50509004679d84cb0bd1003e2748471001e014c02a823500222bf45188dc3105a10942a287b2802313a42a28017001e0044034806f09d2004c17584e70f5e00cc82b8552806713a4007801700b6053c6e18e6b035d005e00783fb002e0f2c51d4011801e08d402a8051002201a4029806f09d2004c17584e715962e942ba810d0706415c1a58a510a99005e11a805509be01440088053008a13a4009803b158e2cd45d08bc9021a06ec16e847f07c2182a007c4e900260bac00780a70e8203c4274805a801f003c274801702b9003e1c290770126003c24a84e109b200cc2a980cf0f6e151a019c47508e613a4103805a801f024c1c284e9002611d4239805b014a0ccc54f807d1602003c0788033010e404c534834f013e1894346813308b62f445e6821120420f8c5a584df205e1c8487441338026018c08682ed15960b740998ba480fb029403e9172814b0e140498af51772) (ReplayFast.packedGroup 6 0x11bc23583b3074a08fc5a681c706eb06745928293052a052a1b8c46d08d60f2c1f28b65063a0c0a1a9c35306ea2baa1a9c353169a29040dc837116490dd613b8063148211bc236846b08d20ed45b08371164a067432f865d0d22193c177805f02e50dc6149829501310d4e52084e880c729045758113023604640868a9d16de2d3455e84e915d6043455e8113153a038c08d8b6f00c611b4235846903563ffc1e583b516ca08a45b043018a1a3be210dc21b06020e1a19cc0770e55068e19d850f09ea1a9c35786ef0dea0d4c75f81a321e505261fa8d76819f052406743318c1218da17ec43f003d023e04785fd0672023c2ff833105fa44ac49a42fd884a0bf48a083311d6a24dc2d2856685fb0cc4895892f126e247c7918e1d05f90cc6198892908821db42c58e4312850cc604785ff0b2a13ec1fa8f23084a08ec198872d124e126c307813722521182189c3f51e46109477a408f8696023c1b88ed308a60c4c74181371da6114c224838106ea126c25a8da686eb249c3b7894086e30dc42298ed28627023c1898371128a248411dc58307ea08ea189c371011e15d418943719252250c0478131026e16946ef408f9d96023c2ed8938811f023c7658936811f083c7658ed31d0610e409b8453125e3c8c3918e59084a0d2c010833d0e5a183c39586af09f616e448f84230a2a442c1fc846506f6023c50f43398eda25144b08313225624e2189c92b083e1f3a179c6e5096d08ee2208ef6828708ec43181430eda21ba11dc14310de08ec430886b07ea176c4368865084210ec77a878c828721ac2c3823b10c20fd4221814310c63fb443691a105e621a20a1c313028621a2189c23b10c2110c43583f505e73d8c4324143a2f2050c43642eb884212aa11dc2eb10de08ec2ed886c85d708ec4368435047621b48b0885f10d221ac1798430847708ec43484f310d6160c17588630842173439587230dde36e4253886f10be0bf621085830e761b6c350836a85d721ac11d886905d621742138ed5214a10e4437885f22d60bce39c86ef085e2192175c86b047621a479184250e460c4c6dc813710be10c4864886e847708ec43782b78b4e426211dc8650286218c27b8e3910bd050e11d87350c1a21ac791814310b908ee435843110bd050e0a1891484730f2410d40138a22004c2308465047608e41fc83f71cd107060e080c4856b15642054025804a331a0efc08f03c2077c32642978942082a145c13f0c950a062ff8ff084bb048c037421b8a363fba108c4210b060ada05bc11b0d81003600680b6836b00342654143801a050a067c00d019d06c6006874e835f0034788405d801a01720a6c00d06f904f600683388273003409c4107801a0bca00ec00d003903fe006828a810b0034282406f801a1a22036c00d080d01ae006873080d3003412e4055801a0532029c00d01fd01460068746809f00343a24033801a0212012c4d91a85008e6bc845d1aed0086812840f067a037a00fc50d020d003630c800d0042007c3fd85910046200c2c185e10fca10fc2108f2f0256115c7fb401f8c32007c011883f001a166c01080331022162c263401f8c320fd400684430b36007c23080510da2133428d850d1c621bdc3a884df1019007e01283f5001a110c010806b003e41bc034806f0712008400685e1003e015422b8dab1b1a01b41ce402587ea0034221802100d6007c83785e10842374c14b87df08ae1ccc6d5806d1059008601090e68047007c034806f0361008600f806900de0e24011802122fa04ac21c800d0bc2009409f8053035e04f43e68781036a10840274053801a14648be80210046009409584390bc2137c09e82110ae60cfc02982c708421f543ad405380a60e343a183ef0592391c3b24211801a395439a8e310cfa06d423a8786836b137c00681b5056a077448a41b580a609442ad8e470d8a1632012c12b087200343ef813f027a205426f879f067e1d7c01283010821008e30080228363163c1d08503071501466e585e2809f39fc39e86830d961032006c04f001a007c034806f00a220c41c4806d80aa014c29d918a80a3013c423800d003e01a4037806d0c02213c1c1804f00aa0144219882709ee06d41f983f5100e0e542b481b1077e16bc175877505460f0a0dac49909ee160c2c983310b66108438d88190dc211e417590e080db013c006801f00d201bc1c58fd70c05013e00685ff052d00ce408838f0ff5003600f806900de00cc3e0800d003e01a40378389009e1f7c510882d00aa014c0288ea721521dc440182fd1a3632941408d74809f007c034806f0d460e0a006c01f00d201bc00690a9071100863d6801e801b01b400f800d084216d2006c7e909ee28843f587c90a2a11ac2dc804f036a01540298d251b22136c0108371200e1cac37a81dd043600343a6406d80da014465680551b220f5c1e984610da218341e58a21004101b61e5801f00d641bc028806d1956117c641406d8842288402781b5003e01a4037806d07aa0f641e98bc507120e0c290839d1f6e08440ee843705fa0dc41ba87910c26207221bc7810fa213dc240439d90120bf43e6406d80aa363c22c83f51b26114c40840338c322064011884f0066007c210806b00de211c0368807080217c2036c06d00de0e7425f84bb0a6e177a1cec05500a6430426d88308067))) (q (ReplayFast.packedGroup 6 0x1c5b08159065d0116236846f00022af40058a9d01ae012c024805f14aa0224303863d0c5618140328b6516d2018c0238703209a216c17d8277041e0d940c98b251f8a2c2c02281bf167606c45a6404780022af40058a9d01ae012c024805f14aa022405e804680cb001c5b082e116d241ac5b983ad16e2116c575405f800e2d843de8b688017001c0058b608097001c5b08037153a002e57583b516de0ee4005404788de11b44e84039800e2d840008abd07960f4c05d400780722dbc234846d000e19b201cc039153a2da41998001157a011c5a681290aed011e01c8a9d000e000455e846d08d20bbc2318f7f1ef60c845b2827704fe0f2c5bb8deb164900e6003846d08d200e45bb832105dd00e6003846d08d20bbc032831916d22d9401c8a7b019a04745bd4039824e014459d833700022af401c806b039e2d340878b24807311bc23580d114aa00e45928217070a066a01cc0d114aa000455e80630912422c07480310796423430d8277041e0fc407e40078d2e1a3c34886650c5219445758007062e019402f831f06420c645b78b6916ee2d9401c8b3b115a2a7402380cd01a229ec52a885b041e085c592908b0062186a023c001157a11bc235812700d6073c5a688b9164900e6003832116ee2da418f8b6f0d1618e40008abd00c601440938f891539001e575868f0c76000455e800716de011c54e81270096031c1a9803916762da45928ad5036213b45a6404b95d61a44328800103322af2023c68b0c72000455e80631f1101160e181c5169a43545bb400795d61a2c31c8001157a001c2778a9c8073030c0a78a54800f00ec347868b15d6001c56a8aeb02a2002e22f8b70800f18ec0008abd0092018c237846d074e03741e583d301ee18145b28277010e02340458a7b14aa032405c8b5d08fe2c941138deb16762ddc06381c500cd00060008b61007611bc2368aeb00162a740038b7302ce058c53d8ad5008e02fc04680d90c0a08c2003c00715d611745b48b6f006b0ccc29e400795d600045b0800708da11ac23483cb020600d45b9845d16de3ffc5b28319045100d60058a9d00022d84031846902c60fa456a8b6501b208ba005c00116c2001c236846b08d206ac1e5800b16e60f8c1f48b6f16ca0c7c114400b95d6117422d8b6f07622dc2000cb6915d600045b7832d0a7a00045b783e316e6116c1d68b7080030cb40258001006e00d454e8a55023e0344019400180022ddc191800b1676071457580ed00890006575800b1676001c52080b100022c9403d8b65007203b40de91b7161500e601c80cb09c22c2a076c04d018e001c031846d08d6380430586550d360c0c1e581ab115a2a72065c03506ba295203dc2e1090e0d6c03d4001836e0002058c0b115d501ee846848902fe3b0c0e4404b80162cec575807b00fe06cc0258b77066a2c9400080b1863601165b282e11f020112025c1b3018e018c1918001164a07345a683890d26418a000c0c700c6000453d8167008b11745b94001809611bc235821703361974330860b0c5a0004058400b95d62da40508b4d000e002c0d58a9d008a2dbc12e81d106e901160228b6880172da40508b4d065a002c5b7804588be2dc45bd83590089002e069812304ba014442a81b303a22ddc592800b161502860eb80a081773bec5b2400b807211ac234837106fa051434f400781762c940058121000e06ec0db8b77167601445b440a1865a034c01e40078016032c0e9827708de11ac05d8b25033a197432780a1153a001c5b08b69065a00f457580d112a62952065c27708de11ac05d8b25033a197c32c8469068a2c2a050c00716c2002c148828d1482081a003c00b16ba048405d8b25000e2dbc13b846f08da11ac234831f070e06ec0db8b7716760bbc34b868f0cca1a6c0cf821f14f6032c1958b6506060f440b38b72801702ec592800716de09dc237846b169a06e40ce865f0d22002c14a8b6080172d3405d8b25037209dc237846b033a197c1498a9d04da2c2c0038b6f0cce1bb41c48b770c663a44031902700623f2c1a580ad01da295400580a08527001c5b78b4d01762c940dc838716c20ee41498b70870f09dc237846b01762c940ce865f0d22001c5b7829588da11a4336429388be2baa05dc00716de0a3c5a6846908da0a4c14a8a41070e081c5b0831f05de1a5c366838916ee1a44328811f00c62bac1c580bb02e50e2e19a8b68870f0a3c1c3438988d611a42d881c7064612ba1c3ca9d07162d321bec3e516ca01340318371063a42421a9c0c716d22cec0e5c1cb00dd001e1a98a9d04ee2904237846b15d6001c1d983ad074a08fc5b88b4d071209b45858387033a0df459291b716ed0e1e32f86331f062b540b1845b16e5001e5b0838706a62a745a680070aca15ac14c838b9bfa0dd61368b0a800f2d84003838904ee2904237846b06ea048c23684690cbe1a4423182ef16ca0c841f2853516ed0e260dc81bf164a37f4585400782460e1c5a680070366070c59d806f16d1001e1ef839915d60d4c54e803700c611b4234838905de1a4434586391f06435c56a800702c2185405f8a7a87130c645b4908916c90e1e5758353153a09dc237846d08d611a41478b5d164a0e1c0ce865f0cc218cc348862d1f06435c1778ad50016017c0b0906514f50e1e0db8b3b05a22dea1bec2771482) (q (ReplayFast.packedGroup 6 0x374c495423d9ba626da11acdd3144d08c66e989a8845f374c4eb42299ba627e2113cdd312c108966e98938843f374c3ce421b9ba61e6210ccdd3142508566e98944840f374c4f142039ba6282a100cdd311c107f66e9890a83a3374c51941cf9ba622fa0e5cdd3147d07266e989cc838f374c44541c59ba6230a0e1cdd313e107066e989fc837f374c4b241bd9ba628da0ddcdd313e906e66e98904836f374c51141b59ba6274a0d9cdd3117506c66e989da8353374c4d6419f9ba628f20cecdd312b9066e6e989be8327374c50b417f9ba6283a0accdd3145d05566e9883682a3374c4b941459ba6269209dcdd310f9049e6e9898c8247374c46c411d9ba6246a089cdd3133d043e6e98a04821b374c4e3410b9ba6265a084cdd313d9041e6e9894e8207374c50e4101884245fc39586ef0d5e13cc21e8fe70e2e157431a40ed81da26f421d89b481fb0fd42ca86b90e361b3c1ed40f783a23e1a076c441087a2782074c13f20fd0376006845681b30e3c2ca846b1de60c3a06bc5bb1b723c7c30e40d3878240540af40d181e2011a066d10f1479032e09d9100819302b486640c7842a17aa060c1290a6902ee00a804c802315742af801080ab3b5c21d86c2809b013406088f8809b015402688e501760adc47a404d818223e4026805580aa23ea026c0c111f202ec47a85ff11ee16541fa804d092a16cc38a860d1e463ac446a40c18176468447a40bb817623ec06085fd11f223dc46e80c71f4e23cc36d84250842235489b88ea818f02ec47d88dd018223dc2fe88f90b06114c22a88eb07f62392060c0bb11f61b5c46e8e8311ca110447980c108a623ac19f82ff11ed030605d88fb0dae239446e8441004e36ac1fa88f68177374c47c80558176231c46e805511d6108471b878311aa397447a405591ba02ec463858b00aa17dc46a4055884a39d402a88e48177030446a858b0175030606088dc818b0574095821a818317dc47580bd8582129205dc21d11b902de279833f0a1e10f41b590f3232a0dec1bb846108ca0714060831d016d02c61ca823481471ca439b8f0a80f314ac03c40a198b6316410b8bf6811b263c51689ac8047008c66b408b811626ec21d89b28117110421e89de810f180c00c407b811a046c50f40718e5a10ec11e406b8d62434a033c493210e1232032c2c10031018e311856c80c316fc20a405f8b7e1d9a023c0ad008d01462c2871e809b1484140404b89e60bda024c5bf0211011e2198106808b0e541fe83090fb101063aa877e807b144428588b4807702b41018759225e0cb40274035815a06d2017c9550c0500660178019193a00d463380d7021641ec66a4035806a01146b58127076a35546b2803b06420c646b986211ab500ee0228d6b024e00f466a8d6501a20ccc01981b3076a355401d80350082006464e810d0092019c3458047069600e41768d5b05b641aa023c0451ad6359419990130079011601e806319a900f616b804b008a0ec46b28d6b0772355418f8cd517d6030c00c8c9d021a0124069803d07a6356c1939007061a06bc1c18d7305b634ec1a581c70fed00f65f58047196200f466a404b97d6011c6588cd500323274061810d076d011e0a8804599aa35bc022845f1ad5011601a83b51aaa35bc5f5834f02ba33540618019193a04340b280a3185100f60618019077a327201ac04719a900be0208cd4803300d466a80191ad600f422e8d708033359466a802f008a0062017ccd5007a35c40898c670762012a00cc05107ca356c02683df07ce0f2c0178cd5007a35c45bf845b1ade0ec41d683af18ce35543b9814b00321a7434d860b036601847c38cf680a30f946ad8cd5007a35c418c8d55075a012e22d8d6e8083030c0208bea805f00bc01accd5007a35c422e8d65006a35aa017c1050096319c66a803d1ae2116c22e8d651ade35ac199835f005e2fac6148161065e1eec658404596fe031c06180bf1a5a2fac6148045207a0d541b082008097335401e80479ae2116c22e8d6f076235aa017c03d1ae20dcc0178d5a807b3354023804b1ad6359416a8163196235340b3811b1852023410c8d2d03ae034c01e8a1f041e087c02f8d148097059c0b18cb119aa30a4046805118ce044c0258d4d043234b40d88d648097058c6588c290246012c6a6405f851e06a2028c1631962048c5bf81671a9a30a4112804b811a335469d8119143e086410f8d2d1aca072c68a404780a2012c633803719aa017c080804680a3014402583e31ad60fa46ad831b009a335402f8d6508be35bc0a98cb105ae0484068806d1ae6319c0fe81c119ed0146090804b18ce0f8c6b583e91ab60c6c0268cd502360f2c02f816302ce32c46a68c2905d2036410c8d651a5a02840288d551ae608bc06284a90d79012e0358cd500be0f8c6b580650096046c0b18167020a32c46a68c291aca0ba410c8d2d01a602040d7406b99aa0f8c6b5806382aa018a032c03b1aaa0ee4031c45f1add017e05f81671851012e08f80479a760f8c6b583e91ab60c6c0268cd5023601c46b28d2d00a239a40e38d72808b024406480b9008a0a241c04045819245ca020c0c7017e34b457f8c2880730b7418c82ec801714ac3b04007a18212440d5400180022af40058a9d01ae001c5b78039008218f40008abd0016139c54e400780162da40228a7b00be) (ReplayFast.packedGroup 6 0x3640ac8525220602c4865404b8376012c06781b3004a06e40dd81b701c6397c0ce40e38b36177412a87390e6e104c13c812b071e05fc1cf907f21020512067c4170b0e033c0cf81bb05da110c16a82a105be1c4c6dc83510369033e01281b91cbe067412a85bf037616a475a81b5082e05fc2c380d902b233147c780b185f212547b7871d1ba100966eb802504ee033420b404b889a06d2012c19d0b7e09dc19981bb0b460b740aa81b5088200947d38453082e11cc0bf838f067e161c151869501fa1c5438986af1c621acc30e82591fe6399c23684c9009604bc09682cb22ae0662025caf904122b9a012c76d037611cc0ac81b5088205fc1c783170cd100262d385f909ca135c0158fa70012009413a8dff02a60af2012c01b07fe0ff4169820503a602a401940098b4e17e40ba842905a214a40158fa70b86002200dc3ff07fa013a004c1750036092c1249177009e0afc8bb8509072a0ff43f08de91bfe1be41838367019e00242c08599027e04ac20e818700460094058841705f6012c2e6872b01ee038c151804c81c71b8423480e308f503de44f888710f222a421e8f1a81630c2c0c380b104f603dc161824f1a4103de09b83eb1a4102c602682f1041500ae015816d225605ac082830f207a13f405880e5835a01d2071c499140e272432b8136805705b40158157207a05ac0ab883d1f5a185a015c16d02d606ac417815d0762107427e8fa71fea43ec015811f01c605ec28485a9061e170c3b6843307520e0411f814b06c6008c01282d3046e0ab4072849501ee09a2156c38101da32cc6c482ad14f903961c083110746022c07282ad19650c461958311047a037c14081c3044a081c27a81e10a890c461c083f50636365a187c5551dbd0c162c8859b045109a61348cff0b623412044c089143d045e12184c50e2102e6295811680eb19dc05c40419bae0a040dd8511052208a411281e1002a0b0c0e0876d061a161c103823d0db20cfc0e185a50a4a01d421e867f0d5a0ddc1bd8ed105f202bc095849302d23f147d681ab00810bce4a18e3912510afe2d782be85370034443426b8b0e036210bcca11efe31aa037c58900de0a6a109c2130432107c11840a19a2602841358c1d1a1e085c69340e5826e249c4a080e51269097e7ac8dbe83e702b401f41a5834a43941b781a704be07cc18242eb884238c43068f9f09050b260388f568577154426142b985420b52158ceb31dca01420fbcfdd1d9d07d6158873505823da473d8dc88283386c72781f703ea050400e42638a560bb2114c2b904520bb413142299bae24dc15c89fb04520aec4f584f703e2437c44b42bb9bae24dc16082288573375c49b82290ff21fd43b689e10842098c2ff841709e63ee439587230e5a1abc3778e590c1e02dc4da42639bae24dc0328228823b0784163851b0bc9032e2ae81a281370bcc24240998b16173a034c09900d2037c228809a80d3032c131891d023a01a448b89190b220ae42f187370dbe160c1fa85b70542093416942b984c6247421c809b01be1134486409b813623146ea8098850738c430682ea8197098c48e8519121902664888263123a032c21f809881972444210811c81330474131891d122224642c885831e5e3c54204839107260044131891d023a01a448b85b90eee1dec48990df09ee3c4c0a187230a36077c3784069823a098c48e89190b22160c0348247122101a648c890d2336037c1cb85c5023a160c131891d0136231471087390e6a1b9c306919122fe04dc20e85ad237246a402e80cb068e01a404c4247887e1084192409b9226026c09b890d04c624742228e6d0e6e1b7c4f9891881370ae448b82830a4e098c48e890d0a3204742c582470a023d04054891905461114218809b0e6e125436f85470d2a0e0c1fa848b01bd0ae6131891d121a167408e852b0b160e042228e51064a1cdc20e86df04c614ac48c82ed0d2a0fcc2eb428392320a0c48b8263123a050c31389128507098c48e81430592167448685191c2a1cdc36f828307e61a5448c428384c624740a182c90b3a243428c8e150e6e1b7c1418495221a2462141c263123a050c164859d121a146408e8e150e6a183439b867504ee244c789841d057206443c982830546246215cc51f21ea3aa42478efb04dd098e1318911228a037c48c82631222114c1fa8ff501be243422089170702009c6cb4263823a098c06f838f121a108424186cb0e5a3c4c489421188420e3c24186c70d6e08447b7830f0d41098e22a8ff5023a24642c18917121a098c1fd80de84c704742c1912b0202050a130c193058207ac4a3425b84c2398415d82b909ca07dc131825b06210cce0ce825703710cbe3d28570865b3c4c8bf89e8865705fc0a281bb036a04c40ac432388a6114402e40cd9ba60332043cdd3010d00be6e9802e807b374c01e43019ba60c02111cdd304450c866e985f4863f374c32442e59ba60b9218ecdd309d50c6e6e991c08633374c2be43179ba61902186cdd30ce1018e6e9806283cb374c0f243099ba6119a046cdd3011906066e981808607374c88942fb9ba6431a17bcdd31ed90bbe6e98ec085db374c30142e99ba6213216ecdd310650b6e6e98a2a852b374c42442939ba623ba148cdd311cd0a366e988a28513374c45a42819ba6226213fcdd3100109b66e987fc84bb)))) (q (q (ReplayFast.packedGroup 6 0x128c3258105024e05a40a88409015e0dea116c1d50e6e1b7c0e882310b0e164410b80df07ea16dc109c2a105a50756100823106a205420e8c2310b0e16442f082630a1a075406f82011cca074439c83f30d5e0e54109812702a21b4c1b4421384621784131858703aa466c06f4201888a05420e8c2310bc2098c2c3859103a239920eac59107ea1e3c0e8c7370dbe0ae42db41c78bc2375c172418d84ba00140cd4117885e16142508fce821b24ec47482c3113503d6182916c807b3b9c7f94005822e01dc1ca85a708aa432489581c9007a071c24d800520be0fb417c83f3031a0432002c0f5020a080412b8004822f01dc6eb82ef047a0fd411e838f047a165412a8329021903b628786af0dde3a5203bc07701da28244de80090452110408b8497140503b6004807700be13cc6eb822903aa08a41c784f3139624a4235859f090101de02f90c903a201dc11480ed042625c42c58e42842713cc0eac58b0d0101de0e890c90a4a169402f8dd712860b044c589bd09e6084c07683390ba5017e03b805f03a314942d281d5030710cc056815f01e600ea02fc05f09e208d202fc219045e10f419f81d11bae089c02f81cf225608a40c0824280bf0cfc0e8846b00be1bec0c087be80ef0864118822f00ee07440988009045101de11782310432169429290c904520e3c22380770d9238ba08fc11f023a00ca0bec5a500cd01862df870b00c2165c11440e58bda03940a5402f8cee02041cd81af21561c3c16b817d005e170c2f685ef0296060c116424d8b16173211fcf9b07821d4c1708f1c83ab37f40ea409d813a44e2110c44f10b500262958008808314ac0204015856e005210bc24d002908462bf801481a714ac06941d58a560752043c52b010d07ae29591aa83cb1c1c00a400f801e00520e9c541002906ee1598014837314ac1a141b785c600520a6c14d002906d629581e4836714c400a41ad8ac200520d5c52b0d3106860d08014833f44f400a419d891600520bfc4ff002905ee48a801482eb426400a4159a1be00520aace530029051e2958646828b466400a4141a29a0052096c52b202904963808014823f12cc00a411d8962005207ec539002903de291801481c7148400a40d78a3e0052066c5010029029e2ff8014814b151c00a408b8a960052032c4210bcd012e0e7828d0502010c09d4037887a0bac72b40118aae0042012c4f505f9006e01b8330802b00540048024802b009400d841705da012c05280151bae01944af40158036160c0538015084210fc3c68f571e5e0b040958a191295005605387231b72112c00d8583014e108431f84c111be0054045404b8036009472f804b12be0b04043404b8036029c72f843f00961cd430682830f1a0b044a5404b814e105c21f863f086239b428d804a814b105c2c88f33120d022e00d85cd0e463964053843f1c4e04ac052808a816310fc79482830e461cd472c82b50bc50296053801b084210fc2e687231b7239b412d88fc8117029c052801a804b029c20180b10116006c21084170b06375c06680d70fe21fb44d9825505823d5c39587230d4e3964012812d01c613ec77b8dbf09a646141fc8195018641ec152831481c7006c16080a70842037c4f482531e4e225206bc01b014e033e21082c105910336053801b126a084449340b1814e006c21080b113ee28943c68071082d02c6053801b084202c473e80cd1c6e26ca066c0a7003610840588e7d01be0cb4396860f0866029c00d805d07e611da058c58b0035029e06685f7019e006c20b80e301ae029c11d80f6814f105c05380b081ef105c05889d5002a249a071c76d0199033e73880cd819e277c20b801b0b0602c407180cd0e521b7c36e40e38036033c4ef84170b0602c407189410dba1c540f5860d1e462622071c2c10035035e20b80cf016224d400a89f6819f375c004919b1282466c50880b10f0a006a058c0b1233602c447680cf01ae397c4a040d79422006c16080cd0e4636e408e889f001a281c3be89ba819f0024058c0b111da397c20b89df0036250416080cd0e463764067889f22a204ac4dd823b0a862622067c01b0b16105c16080cd0e521b7c6e8849507ea3e3c50382b11401033600d8eb3140102c620b801b0eda02c44fb85f7136614fc06f40b18036160c3b682ed05aa0a842fb82df00361c5430680b11d9e269a058c7131b721c54306801b1c423b3c4b7409b814616e406b870b0e460aea025c29b11f900962079023067e26ca00dc01b082e375c01280090199006e02580250036002622a8008803700940828277072a375c0cf82ed03ca0c2416a82490496006c10b812500660da41938d7c8097009489582ed1e6900960dd809b033e166c0258191019e06cc01281b9088602c40bf8147033a088411b81e4816306ec23981bb071e026c0cf80cf0366146c2cd80250372105c31f836d0e6e1cd417c8e311dae05140a0819d04f206da04dc0250372397c0ce809b02fe06d40dd85bd082e11cc2d482550b0e03640ac8525009211a40db40498b0e0e3c2de85950e12012435a84951e063dba04dc04b032206ec0da84531f4e056404d91370289012e025819f037611cc20b80b10eda05fa058c587037600940dc85a90b7a038c12880b10369038e21d838f0b2a0a7c14c80f505420f7438e82de816300940dc81bb0b0e) (q (ReplayFast.packedGroup 6 0xc00480011bae17842198015002e36ec2c1872b0e521c8c35386ef0cea1b7c013811102ae40f441e8617041e023c0c882a1005e18ec34382cf0b2e095c03082870b6e03841e780f8805f193c318802f18fa426c623402f8cd605ca013c433041a005420e81670012333433580270d0e193c0cc8c96804f17b41d485c30776052c1288433041a00246668dd902ce375c2f0802701ca09dc16782cd229e2d4c64b402781e603c41dd83a90866083c1678277005e185a001c00300320026004842b223600266eb802700120bbc0028225042a0e3c03b810707ea1654194826700b1001600282071bae063403b8135021d00162f08dd7002602b417785c3000a01dc01f84330306143c2c38237049609540a3818703f237f41a0817d030214cc10586ff02120f3408140278012162c03b80271bae010c02580ad1e4e433401f8433030603cc124824b009e0b040c78147030e37f417a8055006209bc0808067127a0cbc09b404b8a1e13cc6eb82ef002a01a4212823b03ee1cac39184a11cb2012c4ee404380fa0054160891f0086248203ecf27030601f41608923030e0a5a03ec5110582050a01fc0ad086600fc1e2818a80e704ac3c540699bae0054791801680bf22740f8813680ab375c0a1404b890610f406540418382012c1f98041002608cc371813f20fe138c26e842b042e029429a80f32371012e0e0804b07ea072a025c1c1008204fc838842b0645004e00b804b0026070410681cb04c611c2009c04b002e06fc8cd81cb04c600540c9833d011a16fc14a82e90362083421e8d9b177a33940d186c90daa1e2c02a81e10025015600a820d177a0c040d885bf09ea01ec75f810b0d560abc6de404d934611440dc83568097005c025804d0252098c1fe804f05ad013600b826305a9012e00b81cb04c606ac16a80c11b4e128416d4041802a064c0468054802f00540048017041a01f4229804100e6012a020c0150012005c106807d08a601a4044850f0872009c026820700be0fd45d480411aed013600a8009002e083403e845300d2078427a804d087202242d4805f013a027c29280ed0da901a611280690429027e20f804304da09fc009409d80e600540048017041a022403e8453009a10e427a805f0096027423582ff0cde15e41124073802a002400b820d011201f4229843909ea01cc3df84951f1e017c24d809d8386010c1014073841e13d437e86fb1c621a9435480730aa60be4662809f013a081a04fced7096e080a044c07d08a6063203ecdb321f6142403e876d031901f67d3807d044a04dc3b68131042901f619d8fa709ea16fc03e82810386078488486fb0cde08a203ecfa708822ecc6bc804105121db4098828c808316fc19d84f503c211f426a86b10aa5005e3b680170012081c00a8293042a009c27a820d009a066c020828d0a520c6c149805f07ea0bfc6cd8d97040617b4076871b0d290106161814900bd005e0048017087610f411e4017801201f400b820f0081005e004807d05220bbc02f82f7061a017c00a841f04fe09b427a820d047a005c1fc809f0d4e1abc0d191390aa60224579409f87f20fdc00a841f09ea1b2436a871b00421194886807b095a154c0ca825e80fb0054034c04300bd013619d833d0335005603e804d0352375c03485bf013e05540538141024e048c1188257002a037c741815104d6044a00ac04d00fa06a400a809f809a01f40d4809f0eda049a04fc04d00fa06a404f85a91bae01a405880df004e01f421d823107ea01340d48151041a1ccc6cd8d971752044c2f7804984aa0122058c07d009a06a404f83950b521b5c22a810500060fb204fc04d00fa06a46eb80690b7e048c10682310eda049c04f80df2256432422a813b02e2044a04fc2a30b0e0f2c1fa838f05be009c5d48fe10e2501f603e809f02ea085c05381410b4a0b640ff80810706022e0f281db0115027e03e876d00fa01dc106809f004e037c6eb806907ea0b046ae409f80fa162c6eb806908aa451486486d7002a01dc1608003048209d439582f90dce027c4c3873b12d901f66eb80690582021c03e8dd700d101f6026807d11b6266427b83c702b221fa03ec04d13560b0410b82d30542085c0268999036e3acc0548729027a1b7c0e99122809b375c026806900fa04cc006828b02d603dc0d28421017a25c44b685911e2a0b047988513081202c20d2c0f70b1609f44b482c1053a10620b5c43f237504ce0268069026601f408282c7034a10e421f816b027e21d20d2c0f700d204cc16382c110f601f40d28735086221c20d2c283233621d203ec0f701be01a42c581a5054201f439b87350dbe183416f82c11d6626520d2c5e105aa098c07ac21705a501f606f844301ee013409980690b163fb416380f50a5e39b426784c100fa04ac438896908560b9c4b6413381ee01a40fa813301be01a407b8445034a25b43bc8e40834b013403480f7001a25c443887790be504ce22180f703ea01a2026c06901ee1e1403480f70b160b044688133083213dc02641338b22235a07bc0f7038d042e1068d7c81ef074410b8213045a04cc0e882310b0e075439b86df0b22085c07b81a502263b8c0854133845a0744099819d833a085c1698139015206da099c1d50e6a19f472f806902760b1c099812b040208c428d822d0e721abc2c382550226) (ReplayFast.packedGroup 6 0x15c03480670a3a07841608255003e0b4c0008f2905421cac39486450ce60054138818703050076005821705a6007400a80ad0a0d0076005802f042e0b4c06680310016162c76787231b7208746eb801d087e23241a485e30a36067405c402f8016085c01782d3019a00c60a29149039a05e40c7402f805e1cd4306800b042e0d3400b402f80ca469c4de85f3110500ae1608dd700f10036005821705ad00261c784cd09a23ba433d40059f1e080a001c00b013a002400a84f9009e161400280550b2e000c10b80cd0546003410281871bfa101401c80d71e5a12547e1400d8016002400a800500aa375c01f82570b7e013c001809d03ba079c0f4804b0026168401c81ad005e0be428e833b001a01ac1bb40098016001410b8029015a05ec89a8433008e04940bb81ed03d2012c07380f11f8a42cc80880a08007375c021802f009e000c2fb80290f9e00aa002c04f000a010c004802b1cbe00fc12a85bf0b0e00c401c80d9005d00c60058587000a010c2ca800900560e3c72f803f04aa16fc018821105f2027423485630d763dba018c0050086165472f803f0b0e00240158255034e012c1c7802f013a37f40188183002900c62df846909f2127a004c0051cbe17dc0014005801600bc0068009002a00141fe83ff015a06dc07f400d887a466c0154009805e002428a851d007200340254009805e397c01f85bf013a009402581e10de6434c05786cb23360414015807302d100160178395233600ac1b4843d05f2002400a8e5f007e16fc04e80250096078428e8004804b002c0ac40098016085c004401f884a010200ec2851241006620f80148027375c031400b81a2375c00980190016089c00e84330bee086421f8f35005202b406281ce803b03446eb80190016089c0098f35039e0b1c08540118aa20042005c0d105aa0b5c11b81d70496002c154813d003a00542198183015a0bd40378f871bfa057408a826f0add00760688f35002616446eb850d003213d401281e3003e1bec21c8db91f3a400c10a82c70519002e06882d704960b540eb8f351bae00640318081055606bc6be80c90015004e00c804f002601541518597005e045c04e40138032397c0098433003a010c06882d5054e0aa401d8f871bfa391a00ec0190026013c01f85bf04aa02742fb802b0b2a0e3c1fa8328803300c42c180d100320b5415082d7046e00d4216801d07e600ca01ac50d09e643b438d40338062006428684f300ba10747148662803b034416a8087003200c42c18dd7012610b488883f3006a007415382a9020a092c019804501a900d601884a10032160c2c8824701a2375c02681848033375c0188035003a006479184b9008300a400a401989e61cac3778019011500c6018807f0452010403b858b07f601f2020c0d10bee10ac020801480ff162c8cd803100ee027c05284f30842173439587230e5a1abc3778e590c1e02dc03e4041841a240a018c031006b0b0404340319bae13cc01880150bee0bca018c58b1bae0874494402d8176041a014c41d005201fc0418035015a03c40af4029805200b4056841d031e00ec077815e805302b420e81f3042e057c07980d1007600d416a8dfd0062063c08a82ab0052021402e40318062063a001c0030081034e001810c810f000c04340d18006098a065c00304c1031e00180dc8183000c18f40bf80060c7205ec003063102e600187688167000c2ec40638006018a02ec00300b902c600180fa8157000c3d840a780061e52052c0031081027e0018844813b000c16d4099800624ea04ac0031371024600188e2811f000c4e7408d80062232045c0031259022600188c080fb000c4ec40798006258a03bc003142901b6001845680d3000c4a3406780062292030c00313c9016600188f080af000c4e04055800607f2027c0030395012e00181c48087000c0e0403f800606fa01cc003037900be00181b08057000c0c940278006254200ec0030369006611b90f3042d005e00a800981a20322003c217085603a48dc84e301e606cc2004005a1a61ac47ed40038006050400180e3042e029c0ba85a505b207fc04080050706419c0bf40058006029c10b808a8007002400c80270bde10e400e80030012375c229845505de01dc00b8079041a10cc06980eb01e200e4002802b08be3524612802f017e06640b98c990232058c69c815d01560b440368813025a07ac0638057000e0c0c6ab402b8056309a002cdd700ee000c0048ccf07ea0014112403985de13cc04c858b0e561ca437786730dbe00e4667882107ea26bc497836b0b620eaa01cc039184a117c6134039817e00ac22f8d49005e05cc08c85d50ab609ca017c20d0696000432786510c523a44348822117ce04b40f58d510072355a015c0bf041a0d2c0008d671a960fe40b9864f0ca218a4748869104422fa409681eb1aa600e46ac4017804e114c03b8dd705de115421c801d0006002400085c1083a10cc00a801700d213d418987250e561c8c2bd8c230236068c72c80b30f1626ba013c00300120dfc1b184330419007600e8003001205941b1801d012a083479390b2803b00ac2298009003a000c6a48ccb004e10cc22f8d4a804f00241068d46803b00ac2f780030012170c013815d02b640f407885c10122083405c81fb03de0072013c41d0056059c2f7826500ee))) (q (q (ReplayFast.packedGroup 5 0x2c003800f0b0e003400083051cbe085c1698011055239b42f18013026e146c0cf8143016a047a009c001060a003472f8e6d0bc604dc28d81a70285004600587370dbe003c0068e5f0002085c169805d054210cc16f8015044a385c4974007801603a426e842b0002001a007c00b001a397c0008229001e0c142218011044e09540668025039e177411c8735025638c42a182230856001e003805c8023002c00881870026003c2c5800104523fb42218305042e005a008c0130021005e066801f22923e3412687231b7203a42f1851b1141004e007858b000208a47f684fb09ee00542fb8a028023002c006858b000208a40078443060a397c10b801f004a028c12686730e4636e416985e30542146c3298142801f002c00680030056397c03c80c1000208a410b801f004a0b4c2e8808905420aa415387290e4600bc3398e591bb2005432991511dae061c09580771f1a41fa006c00f0002082402e800d085601b2007c00b01e90036005821705a6000400b80cd08360824040805d00260054008800f0019004e0058dd7042e0b4c000820900ba0a8400e841d0856008c012801300321d5a011c0010856029a00cc0130b1602c400087290e461b7c6dc82df01a60c148048018803b002c10b82d30002005c00e841b041202040118029001b002c00680fd042e01d41c18097048900a67938382803b002c10b82d30002082402e40198002050c05e81f50f0a162c1628fed10a5005e30f812102dd00068cd80008023002c10b80ad03b206ea000c001002e375c00e802500c602f4016801100520062008c003087e3d2439c854f0d96375c00880330d0a0c82019c0030256150c00a87890722000c3c485cb0726087c019402d800600b411a40338006146c27c85cb0eba086c0ef401d8016085c16982a9054e00bc0db800b004a041410b80a9207a04e40b483fd02a6053c11f4017801600040018219042e375c05f821505a6009415482a703360a340178431002a38f40874001803a005c02b80170002007421080331bae022c0128643016500ce6eb80910116009416180b2802f00cc00582170b16005c19f843d084213ec2118ecf006e1cac391811b0d4e39646df8b3d081d00ce0128001003a019c03b80590b06375c00f80690582065a018c43d05061aac19f84210846134c6df9185023601ec664837907c2193a000c025003a000400584210b16085c16982a9054e00bc00a84fb1d9e1cac391872d0d4e39643078031087a108c6df878b08ca030c08d8b368063002c2c58ecf0e5613ec72f808b011a078428b819d011d00be0058217086605340c540018016162c72f801d042e) (ReplayFast.packedGroup 4 0x81c10982de800b0084389801b0026004412a8007001e161c0068001060a16ec26684c90a12146428d8513002e02ac09580291ba2008c24a80048053000411e4023871e00f2010c01b0026001c00780011b7210c4055812b047a3c340cd401b80220004182801b0e2a1c4c3068db91e123ee200dc00b0022003c160916704aa001c2c3800d00020c1410b801f004a0b4c6e080a301360a8415482a70ce616dc16f827104e600bc1fc888f0e96224406d8021072204bc0c4801a803b04ac05540138022003c00987350c1a0074160801f1ead007600580130e6e1b7c0078587042e0064169800b001e003400082a1051e024c16f8495033e070a00cc00b001e161c000821705a60a8416f8ee30211004e0088007001e000418284311cda178c8a984c90a12004c00b81c90016003410b81a1034e3e3c063822b023a05840294017801e00340008289051a0a042d683f50091004e005800d042e004c14782d28027004400083050bc613047dc87290e5a183c36f82c122a639b400380250016003c2c382170026125410980928027002c007800d1cbe00040cf889300be0fd423b4011801603340058007001a000410b80110466004c0d981388027002c00083f3001a0c140078e5f0a12035c2f181370e6e1b7c0288923127a041c02d89308023)) (q (ReplayFast.packedGroup 3 0x3ca439587230d4e3964207812b02da02bc00780150866002a007c0050006108472c84830722157419f840f05061aac0068e5f0002026427d8ebf22e214540184009800201b405380050006003c004801504763b2402b4009800a10cc00480cb00170014001801f1ad900260028003001e003472f8421019e01c43c68026800b00040028439088610fc2228f9d135d0016012800b000a0084389801b0026004412a800d0002085c00c8281038608e40d0812b05a6074c0b482a9105606da002c0070022004c00d80210e26005c0008305000a178c39a8e3104aa003c2c385bb001200747f940178016003c2c38001042e) (ReplayFast.packedGroup 0 0x3800d000a000c72f8001014e01b40048099012a01841608421067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23111 : (runProg 6 (evenMask 217) (s23111,get4 s23111 0) p23111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h78 h79 h86 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23111 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1118 86),(R Z5824 u114 114),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6931 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u68 Z172 68),(R Z5259 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1358,Z6074,Z1358,Z1358⟩,⟨Z2634,(R Z7197 u80 80),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u79 Z526 79),Z5502,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1788,(R Z6342 u80 80),Z1788,Z1788⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7553 u40 40),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3829⟩,⟨⟨(R u65 Z851 65),Z5678,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6570 u95 95),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2946,(R Z7797 u40 40),Z2946,Z2946⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4682 u114 114) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R (R Z5857 u114 114) u124 124),Z1151,Z1151⟩,⟨(R u48 Z2351 48),(R (R Z6992 u94 94) u95 95),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3372⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z5289 u124 124),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨Z2677,(R (R Z7264 u64 64) u95 95),Z2677,Z2677⟩,Z3651⟩,⟨⟨(R u68 Z580 68),(R Z5534 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1834 4),Z6402,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2834 117),(R Z7621 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩,⟨⟨Z952,Z5701,Z952,Z952⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),(R (R Z7839 u40 40) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4420⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4725 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5914 u94 94),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u48 Z2406 48),Z7042,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3427⟩,⟨⟨(R u4 Z340 4),(R Z5311 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1507 26),Z6206,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u53 Z2721 53),(R Z7423 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨(R u78 Z631 78),Z5562,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u117 Z1903 117),(R Z6470 u40 40),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2905,(R Z7719 u40 40),Z2905,Z2905⟩,Z4196⟩,⟨⟨(R u4 Z986 4),(R Z5731 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2184 106),(R (R Z6672 u40 40) u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 (R u117 Z3136 117) 121),Z4508⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5226,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),(R Z6008 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z7126,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,Z3501⟩,⟨⟨(R u1 Z402 1),(R Z5462 u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1689 65),(R Z6294 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),(R (R Z7476 u40 40) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩,⟨⟨(R u79 Z742 79),(R Z5584 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1966,(R Z6537 u94 94),Z1966,Z1966⟩,⟨(R u57 Z2928 57),(R (R Z7756 u40 40) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4250⟩,⟨⟨(R u53 Z1038 53),(R Z5793 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2220,(R Z6800 u40 40),Z2220,Z2220⟩,Z3211,(R Z4550 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5829 u124 124),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2313,(R Z6958 u64 64),Z2313,Z2313⟩,Z3323⟩,⟨⟨(R u1 Z176 1),(R (R Z5265 u103 103) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1367,Z6086,Z1367,Z1367⟩,⟨Z2649,(R Z7209 u40 40),Z2649,Z2649⟩,Z3611⟩,⟨⟨Z546,(R Z5507 u124 124),Z546,Z546⟩,⟨Z1799,Z6358,Z1799,Z1799⟩,⟨Z2806,(R Z7566 u64 64),Z2806,Z2806⟩,Z3835⟩,⟨⟨(R u26 Z873 26),Z5683,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6586 u95 95),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),(R Z7820 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R (R Z5861 u114 114) u124 124),Z1165,Z1165⟩,⟨(R u106 Z2380 106),(R (R Z7000 u64 64) u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3382⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z5299 u114 114),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u96 Z1426 96),(R Z6148 u40 40),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2681,(R (R Z7282 u40 40) u64 64),Z2681,Z2681⟩,Z3680⟩,⟨⟨(R u68 Z592 68),(R (R Z5539 u103 103) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1853 68),(R Z6414 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R (R Z7643 u94 94) u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3876⟩,⟨⟨Z964,(R Z5705 u124 124),Z964,Z964⟩,⟨(R u106 Z2169 106),(R Z6653 u40 40),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3038 121),(R Z7845 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z4482⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5966,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2413,(R (R Z7076 u40 40) u80 80),Z2413,Z2413⟩,Z3443⟩,⟨⟨(R u68 Z361 68),Z5426,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1571,Z6222,Z1571,Z1571⟩,⟨(R u53 Z2726 53),(R Z7442 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩,⟨⟨(R u79 Z637 79),(R Z5572 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u117 Z1917 117),Z6482,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2909,(R (R Z7736 u94 94) u95 95),Z2909,Z2909⟩,(R Z4212 u103 103)⟩,⟨⟨(R u68 Z999 68),(R Z5743 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2188 106),Z6694,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3158,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5231,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u26 Z1299 26),Z6022,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7139 u40 40) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨Z436,Z5480,Z436,Z436⟩,⟨Z1706,(R Z6306 u80 80),Z1706,Z1706⟩,⟨(R u117 Z2748 117),(R (R Z7485 u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3792⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R Z5655 u103 103),(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨Z1973,(R (R Z6545 u40 40) u94 94),Z1973,Z1973⟩,⟨(R u121 Z2933 121),(R Z7760 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4326 u103 103)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5803 u114 114),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2233,(R Z6844 u94 94),Z2233,Z2233⟩,(R Z3235 u64 64),(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4640 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1131,Z5834,Z1131,Z1131⟩,⟨Z2321,Z6967,Z2321,Z2321⟩,Z3339⟩,⟨⟨(R u65 Z202 65),(R Z5279 u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1377,Z6106,Z1377,Z1377⟩,⟨Z2663,(R Z7232 u40 40),Z2663,Z2663⟩,Z3633⟩,⟨⟨(R u4 Z555 4),Z5524,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,⟨(R u53 Z2810 53),(R (R Z7588 u94 94) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨Z917,(R Z5693 u114 114),Z917,Z917⟩,⟨(R u57 Z2100 57),(R Z6606 u40 40),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),(R Z7829 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1179 u95 95),Z5865,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2391 106),(R Z7015 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3412⟩,⟨⟨(R Z302 u15 15),Z5303,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1469,(R Z6166 u64 64),Z1469,Z1469⟩,⟨Z2698,(R (R Z7361 u64 64) u94 94),Z2698,Z2698⟩,Z3686⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5553 u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u68 Z1860 68),(R Z6428 u40 40),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7674 u40 40),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3880⟩,⟨⟨Z969,(R (R Z5719 u103 103) u114 114),Z969,Z969⟩,⟨(R u106 Z2175 106),(R Z6660 u40 40),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3072,Z4494⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5211 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨(R u79 Z2440 79),Z7087,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3470⟩,⟨⟨(R u68 Z373 68),(R Z5443 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1650 96),Z6238,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2731 53),(R (R Z7449 u80 80) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3759⟩,⟨⟨(R u78 Z685 78),(R Z5576 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1945 u40 40),(R Z6498 u95 95),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2916 57),(R Z7743 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4224⟩,⟨⟨(R u68 Z1008 68),(R (R Z5747 u103 103) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2194,(R Z6710 u64 64),Z2194,Z2194⟩,(R Z3181 u64 64),(R (R Z4532 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5247 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u26 Z1310 26),(R Z6042 u80 80),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7152 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5487,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1738 u42 42),(R Z6322 u80 80),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2754 53),(R Z7516 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3801⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5660 u103 103) u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1990,(R Z6553 u94 94),Z1990,Z1990⟩,⟨(R u121 Z2937 121),(R (R Z7767 u64 64) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4364⟩,⟨⟨(R u117 Z1064 117),Z5809,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2241,(R Z6872 u40 40),Z2241,Z2241⟩,Z3258,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R Z5853 u114 114),Z1137,Z1137⟩,⟨Z2346,Z6978,Z2346,Z2346⟩,Z3353⟩,⟨⟨Z225,Z5283,Z225,Z225⟩,⟨(R Z1389 u95 95),Z6122,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2668,(R Z7252 u94 94),Z2668,Z2668⟩,Z3641⟩,⟨⟨(R u4 Z563 4),(R Z5529 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),(R Z6379 u40 40),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),(R Z7601 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩,⟨⟨Z938,(R Z5697 u114 114),Z938,Z938⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6618,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7835 u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4413⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4716,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1189,(R Z5869 u124 124),Z1189,Z1189⟩,⟨Z2401,(R (R Z7026 u40 40) u64 64),Z2401,Z2401⟩,Z3420⟩,⟨⟨(R Z330 u103 103),(R Z5307 u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6182,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2715 u114 114),(R (R Z7405 u40 40) u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3721⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5557,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨Z2893,(R Z7692 u94 94),Z2893,Z2893⟩,Z3884⟩,⟨⟨(R u4 Z978 4),(R Z5724 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2180 106),(R Z6666 u40 40),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5220,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1250 57),(R Z5994 u95 95),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2455 48),Z7103,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3489⟩,⟨⟨(R u1 Z392 1),Z5452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z6270 u40 40),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u117 Z2738 117),(R (R Z7462 u40 40) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5580,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1961,Z6518,Z1961,Z1961⟩,⟨(R u57 Z2921 57),(R Z7750 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4238⟩,⟨⟨(R u68 Z1015 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2209,(R Z6742 u40 40),Z2209,Z2209⟩,(R Z3206 u94 94),(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5254,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1344,Z6058,Z1344,Z1344⟩,⟨Z2581,(R (R Z7162 u40 40) u64 64),Z2581,Z2581⟩,Z3579⟩,⟨⟨(R Z515 u15 15),(R Z5497 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1765,(R Z6329 u80 80),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R (R Z7533 u40 40) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R Z5674 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1999 u40 40),(R Z6562 u94 94),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u121 Z2942 121),(R (R Z7784 u40 40) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4374⟩,⟨⟨(R u86 Z1103 86),(R Z5814 u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u48 Z2261 48),(R Z6900 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3263 u95 95),(R Z4611 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5825 u114 114) u124 124),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2295,(R (R Z6940 u40 40) u80 80),Z2295,Z2295⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u68 Z173 68),(R Z5260 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,(R Z6078 u40 40),Z1363,Z1363⟩,⟨Z2635,(R (R Z7201 u64 64) u80 80),Z2635,Z2635⟩,Z3595⟩,⟨⟨(R u79 Z532 79),(R Z5503 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1789,(R (R Z6346 u64 64) u80 80),Z1789,Z1789⟩,⟨(R u117 Z2787 117),(R Z7554 u40 40),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),Z5679,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6574 u95 95),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2947 57),(R Z7805 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4686 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R Z5858 u114 114),Z1155,Z1155⟩,⟨Z2356,(R (R Z6995 u40 40) u94 94),Z2356,Z2356⟩,Z3373⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z5290,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u26 Z1398 26),Z6142,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2678,(R Z7272 u40 40),Z2678,Z2678⟩,Z3671⟩,⟨⟨(R u68 Z581 68),(R (R Z5536 u103 103) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1838 4),Z6406,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2836 117),(R (R Z7622 u40 40) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3873⟩,⟨⟨Z954,(R Z5702 u124 124),Z954,Z954⟩,⟨(R u106 Z2163 106),Z6642,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3015 57),(R Z7840 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4726 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1212 86),Z5954,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u48 Z2407 48),(R Z7047 u40 40),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3428⟩,⟨⟨(R u4 Z345 4),Z5312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1564,(R Z6210 u40 40),Z1564,Z1564⟩,⟨(R u53 Z2722 53),(R (R Z7428 u40 40) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3733⟩,⟨⟨(R u78 Z632 78),(R Z5563 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u117 Z1905 117),(R Z6472 u40 40),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2906,(R Z7720 u40 40),Z2906,Z2906⟩,Z4200⟩,⟨⟨(R u4 Z987 4),(R (R Z5738 u103 103) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2185 106),Z6674,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 (R u117 Z3142 117) 121),Z4510⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5227,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1280 121),Z6010,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u48 Z2477 48) u64 64),(R (R Z7128 u94 94) u95 95),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z5463 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z6298 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2744 117),(R (R Z7477 u40 40) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩,⟨⟨(R u79 Z744 79),(R Z5585 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1970,(R Z6538 u94 94),Z1970,Z1970⟩,⟨(R u57 Z2929 57),(R (R Z7757 u40 40) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4252⟩,⟨⟨(R u53 Z1041 53),Z5794,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2222,(R Z6823 u40 40),Z2222,Z2222⟩,(R Z3232 u64 64),(R Z4552 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4634,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5830,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2316,(R Z6961 u94 94),Z2316,Z2316⟩,Z3327⟩,⟨⟨(R u1 Z180 1),(R Z5266 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1369,Z6094,Z1369,Z1369⟩,⟨Z2660,Z7213,Z2660,Z2660⟩,Z3613⟩,⟨⟨(R u4 Z548 4),Z5508,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1805,(R Z6361 u94 94),Z1805,Z1805⟩,⟨(R u53 Z2807 53),(R Z7568 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩,⟨⟨(R u26 Z879 26),(R Z5684 u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z2082 u112 112),(R Z6594 u95 95),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7821 u40 40),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4702,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1176 u95 95),(R Z5862 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7003 u40 40) u95 95),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3384⟩,⟨⟨(R u78 Z269 78),(R (R Z5300 u114 114) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1444 u90 90) u124 124),Z6154,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2683,(R Z7286 u64 64),Z2683,Z2683⟩,Z3682⟩,⟨⟨Z599,(R Z5540 u103 103),Z599,Z599⟩,⟨(R u68 Z1854 68),Z6418,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2859,(R Z7648 u94 94),Z2859,Z2859⟩,Z3877⟩,⟨⟨Z966,(R Z5706 u124 124),Z966,Z966⟩,⟨(R u106 Z2171 106),(R Z6654 u40 40),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3039 121),(R Z7847 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4484⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4730,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5970 u80 80),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2415,(R Z7077 u80 80),Z2415,Z2415⟩,Z3445⟩,⟨⟨(R u68 Z366 68),(R Z5428 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6226,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u53 Z2727 53),(R (R (R Z7444 u80 80) u94 94) u95 95),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3739⟩,⟨⟨(R u79 Z639 79),(R Z5573 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨Z2910,(R (R Z7737 u94 94) u95 95),Z2910,Z2910⟩,Z4219⟩,⟨⟨(R u68 Z1002 68),(R (R Z5744 u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2189,(R Z6698 u64 64),Z2189,Z2189⟩,Z3175,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5232 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u26 Z1300 26),(R Z6026 u64 64),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7144 u64 64) u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3543⟩,⟨⟨Z440,(R Z5482 u114 114),Z440,Z440⟩,⟨Z1712,(R (R Z6309 u80 80) u94 94),Z1712,Z1712⟩,⟨(R u117 Z2751 117),(R (R Z7487 u64 64) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3795⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),(R (R Z5657 u103 103) u114 114),(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨Z1974,(R (R Z6546 u40 40) u94 94),Z1974,Z1974⟩,⟨(R u121 Z2934 121),(R (R Z7762 u64 64) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4340⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5804 u114 114) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2236,(R (R Z6847 u64 64) u94 94),Z2236,Z2236⟩,Z3237,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1132,(R Z5835 u124 124),Z1132,Z1132⟩,⟨Z2342,(R Z6970 u64 64),Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u65 Z206 65),Z5280,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1381,(R Z6110 u80 80),Z1381,Z1381⟩,⟨Z2665,(R Z7238 u94 94),Z2665,Z2665⟩,Z3635⟩,⟨⟨(R u4 Z557 4),(R Z5526 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1816 u103 103),Z6374,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2817 53),(R Z7593 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3858⟩,⟨⟨Z922,(R Z5694 u114 114),Z922,Z922⟩,⟨(R u57 Z2102 57),(R Z6608 u40 40),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),(R Z7831 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4406⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1180 u95 95),(R Z5866 u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7021 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3413⟩,⟨⟨(R Z303 u15 15),(R Z5304 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1472,Z6170,Z1472,Z1472⟩,⟨Z2699,(R Z7385 u40 40),Z2699,Z2699⟩,Z3716⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5554,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u68 Z1862 68),Z6430,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7676 u40 40),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,Z3881⟩,⟨⟨Z970,(R Z5721 u103 103),Z970,Z970⟩,⟨(R u106 Z2176 106),(R Z6661 u40 40),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3073 u64 64),Z4496⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5213,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5986,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u79 Z2443 79),(R Z7089 u40 40),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3471⟩,⟨⟨(R u68 Z379 68),Z5445,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),Z6242,(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96)⟩,⟨(R u53 Z2735 53),(R (R Z7450 u80 80) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3760⟩,⟨⟨(R u78 Z687 78),Z5577,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1948 u40 40),Z6502,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2917 57),(R Z7744 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u68 Z1010 68),(R Z5748 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2198,(R Z6725 u40 40),Z2198,Z2198⟩,(R Z3182 u64 64),(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5249,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u26 Z1311 26),Z6046,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7159 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3566⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5494 u114 114),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u106 Z1743 106),(R (R Z6325 u40 40) u80 80),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2755 53),(R (R Z7522 u94 94) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3803⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5661 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1995,(R Z6557 u94 94),Z1995,Z1995⟩,⟨(R u121 Z2938 121),(R (R Z7768 u64 64) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4366⟩,⟨⟨(R u117 Z1065 117),(R Z5811 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2242,(R (R Z6873 u40 40) u64 64),Z2242,Z2242⟩,(R Z3259 u95 95),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4674 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z5854 u114 114) u124 124),Z1141,Z1141⟩,⟨Z2347,(R Z6986 u40 40),Z2347,Z2347⟩,Z3355⟩,⟨⟨Z228,Z5284,Z228,Z228⟩,⟨(R Z1390 u95 95),Z6126,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2671,(R Z7255 u94 94),Z2671,Z2671⟩,Z3642⟩,⟨⟨(R u4 Z564 4),Z5530,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1827 4),Z6386,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),(R Z7617 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3862⟩,⟨⟨Z940,Z5698,Z940,Z940⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6622,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),(R (R Z7836 u40 40) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4414⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4718,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1192,(R Z5870 u124 124),Z1192,Z1192⟩,⟨(R u48 Z2402 48),(R Z7030 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3422⟩,⟨⟨Z334,Z5308,Z334,Z334⟩,⟨(R (R Z1497 u94 94) u95 95),Z6186,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7409 u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3722⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5558,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u53 Z1874 53),(R Z6453 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2902,(R (R Z7696 u64 64) u94 94),Z2902,Z2902⟩,Z3885⟩,⟨⟨(R u4 Z980 4),(R Z5728 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2181 106),(R Z6668 u40 40),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 (R u53 Z3116 53) 57),Z4505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5221,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1274 121),Z5998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2458 48),Z7114,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩,⟨⟨(R u1 Z396 1),Z5453,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1659,Z6278,Z1659,Z1659⟩,⟨(R u117 Z2739 117),(R (R Z7468 u40 40) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5581 u124 124),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1962,Z6526,Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R (R Z7753 u64 64) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4244 u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z5752 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2210,(R Z6758 u40 40),Z2210,Z2210⟩,(R Z3207 u94 94),(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5255 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1346,(R Z6061 u94 94),Z1346,Z1346⟩,⟨Z2582,(R Z7172 u64 64),Z2582,Z2582⟩,Z3589⟩,⟨⟨Z517,(R Z5498 u114 114),Z517,Z517⟩,⟨Z1770,(R Z6330 u80 80),Z1770,Z1770⟩,⟨(R u53 Z2761 53),(R Z7540 u40 40),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3826⟩,⟨⟨(R u65 Z843 65),Z5675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2001 u40 40),(R (R Z6565 u64 64) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2943 121),(R (R Z7785 u40 40) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4375⟩,⟨⟨(R u86 Z1105 86),(R Z5815 u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2266 u42 42),Z6904,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3292,(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5826 u114 114),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2302,(R (R Z6945 u64 64) u80 80),Z2302,Z2302⟩,Z3317⟩,⟨⟨(R u68 Z174 68),(R Z5263 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1364,(R Z6080 u40 40),Z1364,Z1364⟩,⟨Z2639,Z7204,Z2639,Z2639⟩,Z3596⟩,⟨⟨(R u79 Z538 79),Z5504,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1790,Z6350,Z1790,Z1790⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7555 u40 40),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3831⟩,⟨⟨Z859,(R Z5681 u114 114),Z859,Z859⟩,⟨(R Z2079 u103 103),(R (R Z6578 u40 40) u95 95),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2948 57),(R Z7806 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4690 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R Z5859 u114 114),Z1158,Z1158⟩,⟨(R u48 Z2362 48),(R Z6996 u94 94),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z5291,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u26 Z1409 26),(R Z6145 u40 40),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2679,(R Z7277 u64 64),Z2679,Z2679⟩,Z3672⟩,⟨⟨(R u68 Z586 68),(R Z5537 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1848 68),(R Z6409 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2843 117),(R Z7629 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3874⟩,⟨⟨Z956,Z5703,Z956,Z956⟩,⟨(R u106 Z2164 106),Z6646,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),(R (R Z7841 u40 40) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4478⟩⟩,⟨⟨⟨Z88,(R Z4727 u124 124),Z88,Z88⟩,⟨(R u96 Z1213 96),Z5958,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2409 48),Z7048,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3430⟩,⟨⟨(R u4 Z346 4),Z5419,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1566,(R Z6212 u40 40),Z1566,Z1566⟩,⟨(R u53 Z2724 53),(R Z7432 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩,⟨⟨(R u78 Z633 78),Z5564,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u117 Z1907 117),Z6474,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2907,(R Z7721 u40 40),Z2907,Z2907⟩,Z4206⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2186 106),(R Z6685 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u117 Z3148 117) 121),Z4512⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5229 u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u90 90),Z6014,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R Z7131 u40 40) u94 94),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R Z5475 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R Z6302 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),(R (R (R Z7478 u40 40) u64 64) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩,⟨⟨(R u79 Z746 79),Z5586,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1971,(R Z6541 u94 94),Z1971,Z1971⟩,⟨(R u121 Z2930 121),(R (R (R Z7758 u40 40) u64 64) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4316⟩,⟨⟨(R u53 Z1043 53),Z5795,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2224,(R Z6833 u40 40),Z2224,Z2224⟩,(R Z3233 u64 64),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4636,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5832 u124 124),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2318,Z6964,Z2318,Z2318⟩,Z3331⟩,⟨⟨(R u1 Z186 1),(R Z5267 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1370,(R Z6098 u64 64),Z1370,Z1370⟩,⟨Z2661,Z7220,Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u4 Z551 4),(R Z5521 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1813 u103 103),(R Z6362 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2808 53),Z7574,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3839⟩,⟨⟨(R Z887 u22 22),Z5685,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2083,(R (R Z6598 u64 64) u95 95),Z2083,Z2083⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7824,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩,Z4401⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1177 u95 95),(R Z5863 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u78 Z2383 78),(R Z7005 u95 95),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3385⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z5301 u114 114),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1450,Z6158,Z1450,Z1450⟩,⟨Z2684,(R Z7289 u64 64),Z2684,Z2684⟩,Z3683⟩,⟨⟨Z618,(R Z5541 u103 103),Z618,Z618⟩,⟨(R u68 Z1857 68),Z6422,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7651 u64 64) u94 94),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3878⟩,⟨⟨Z967,Z5707,Z967,Z967⟩,⟨(R u106 Z2173 106),(R Z6656 u40 40),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3040 121),(R Z7850 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4731,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5974,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2418,Z7084,Z2418,Z2418⟩,Z3446⟩,⟨⟨(R u68 Z367 68),Z5429,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6230 u64 64),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u53 Z2728 53),(R (R (R Z7447 u40 40) u80 80) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩,⟨⟨(R u79 Z641 79),(R (R Z5574 u114 114) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1931,(R Z6493 u94 94),Z1931,Z1931⟩,⟨Z2911,(R (R (R Z7740 u64 64) u94 94) u95 95),Z2911,Z2911⟩,Z4220⟩,⟨⟨(R u68 Z1004 68),(R Z5745 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2191,Z6702,Z2191,Z2191⟩,(R Z3179 u64 64),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5233,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u26 Z1302 26),Z6030,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7146 u40 40),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3546⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5484,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1734 u42 42),(R (R Z6310 u80 80) u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2752 117),(R Z7495 u40 40),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3799⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R Z5658 u103 103),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨Z1975,(R (R Z6548 u40 40) u94 94),Z1975,Z1975⟩,⟨(R u121 Z2935 121),(R Z7763 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4354⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5805 u114 114),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2238,(R Z6863 u40 40),Z2238,Z2238⟩,Z3243,Z4605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z5836 u124 124),Z1134,Z1134⟩,⟨Z2344,(R Z6972 u94 94),Z2344,Z2344⟩,Z3351⟩,⟨⟨(R u65 Z212 65),Z5281,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1387,Z6114,Z1387,Z1387⟩,⟨Z2666,(R Z7242 u40 40),Z2666,Z2666⟩,Z3637⟩,⟨⟨(R u4 Z560 4),Z5527,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1817 u103 103),(R Z6377 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2818 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3859⟩,⟨⟨Z928,(R (R Z5695 u114 114) u124 124),Z928,Z928⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6610,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7833 u40 40),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4714,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1181 u95 95),(R Z5867 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7023 u40 40),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3415⟩,⟨⟨(R u79 Z315 79),Z5305,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1473,(R Z6174 u80 80),Z1473,Z1473⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7386 u40 40),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3718⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5555,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u68 Z1863 68),Z6434,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7688 u94 94) u95 95),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,Z3882⟩,⟨⟨(R u4 Z973 4),(R (R Z5722 u103 103) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2177 106),(R Z6662 u40 40),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3074 u64 64),Z4498⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5214,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5989 u94 94),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u79 Z2446 79),Z7093,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3472⟩,⟨⟨Z387,(R Z5448 u114 114),Z387,Z387⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z6253 u94 94),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u53 Z2736 53),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3761⟩,⟨⟨(R u78 Z696 78),(R Z5578 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1954,(R Z6510 u40 40),Z1954,Z1954⟩,⟨(R u57 Z2918 57),(R (R Z7747 u64 64) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4234⟩,⟨⟨(R u68 Z1012 68),(R Z5749 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2204,(R Z6730 u64 64),Z2204,Z2204⟩,Z3183,(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5250,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u26 Z1312 26),Z6050,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7160 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩,⟨⟨Z493,(R Z5495 u114 114),Z493,Z493⟩,⟨(R u106 Z1749 106),(R (R Z6326 u40 40) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2756 53),(R (R Z7525 u40 40) u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3806⟩,⟨⟨Z811,(R Z5662 u103 103),Z811,Z811⟩,⟨Z1996,(R Z6558 u94 94),Z1996,Z1996⟩,⟨(R u121 Z2939 121),(R (R Z7781 u64 64) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4368⟩,⟨⟨(R u117 Z1067 117),Z5812,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 Z2248 48),(R Z6895 u40 40),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3260 u95 95),(R Z4609 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4676 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,(R Z5855 u114 114),Z1143,Z1143⟩,⟨Z2348,Z6988,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z5287,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1392 u95 95),(R Z6129 u94 94),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2672,(R (R Z7256 u64 64) u94 94),Z2672,Z2672⟩,Z3644⟩,⟨⟨(R u4 Z566 4),Z5531,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1828 4),Z6394,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R Z7619 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3863⟩,⟨⟨Z941,(R Z5699 u124 124),Z941,Z941⟩,⟨(R u121 Z2121 121),(R Z6630 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R Z7837 u40 40),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4722 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5871,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u48 Z2403 48),(R Z7033 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3424⟩,⟨⟨(R u4 Z335 4),Z5309,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1498 u94 94),(R Z6193 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2717 u124 124),(R (R Z7417 u40 40) u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3726⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5560 u114 114),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u53 Z1879 53),(R Z6458 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2903,(R Z7706 u40 40),Z2903,Z2903⟩,Z3886⟩,⟨⟨(R u4 Z982 4),(R (R Z5729 u103 103) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2182 106),(R (R Z6669 u40 40) u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 (R u53 Z3122 53) 57),Z4506⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5223,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2461 48),(R Z7119 u95 95),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3498⟩,⟨⟨(R u1 Z398 1),(R (R Z5458 u103 103) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z6286,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R (R Z7474 u40 40) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5582,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1963,(R (R Z6533 u94 94) u95 95),Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R (R Z7754 u40 40) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4246⟩,⟨⟨Z1023,(R Z5790 u114 114),Z1023,Z1023⟩,⟨Z2212,(R (R Z6787 u40 40) u80 80),Z2212,Z2212⟩,(R Z3208 u94 94),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5256,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1347,(R Z6066 u95 95),Z1347,Z1347⟩,⟨Z2585,(R (R Z7192 u80 80) u94 94),Z2585,Z2585⟩,Z3591⟩,⟨⟨(R Z518 u15 15),Z5499,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1782,(R Z6334 u80 80),Z1782,Z1782⟩,⟨(R u117 Z2781 117),(R Z7546 u40 40),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3827⟩,⟨⟨(R u65 Z845 65),Z5676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2068,(R (R Z6566 u64 64) u94 94),Z2068,Z2068⟩,⟨(R u121 Z2944 121),(R (R (R Z7786 u40 40) u64 64) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4376⟩,⟨⟨(R u86 Z1114 86),Z5816,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2270 106),(R Z6911 u40 40),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u96 Z3294 96),Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1125 86),Z5828,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2304,(R Z6953 u40 40),Z2304,Z2304⟩,Z3319⟩,⟨⟨Z175,(R Z5264 u103 103),Z175,Z175⟩,⟨Z1365,Z6082,Z1365,Z1365⟩,⟨Z2645,(R Z7205 u94 94),Z2645,Z2645⟩,Z3606⟩,⟨⟨Z543,Z5505,Z543,Z543⟩,⟨Z1793,Z6354,Z1793,Z1793⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7556 u40 40) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3833⟩,⟨⟨Z864,Z5682,Z864,Z864⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6582 u95 95),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R Z7807 u40 40) u64 64),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4692 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5860 u114 114) u124 124),Z1161,Z1161⟩,⟨(R u106 Z2379 106),(R Z6997 u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3376⟩,⟨⟨(R u78 Z263 78),(R Z5298 u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1425 96),(R Z6146 u40 40),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2680,(R Z7281 u40 40),Z2680,Z2680⟩,Z3675⟩,⟨⟨(R u68 Z587 68),(R Z5538 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1851 68),(R Z6410 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2845 117),Z7639,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3875⟩,⟨⟨Z961,Z5704,Z961,Z961⟩,⟨(R u106 Z2166 106),(R Z6650 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),(R (R Z7842 u40 40) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4480⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4728 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1217 96),Z5962,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2412,(R (R Z7072 u80 80) u94 94),Z2412,Z2412⟩,Z3441⟩,⟨⟨(R u4 Z351 4),(R Z5425 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1568,Z6218,Z1568,Z1568⟩,⟨(R u53 Z2725 53),(R (R Z7438 u40 40) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩,⟨⟨(R u78 Z635 78),Z5565,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u117 Z1914 117),Z6478,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2908,(R (R (R Z7735 u40 40) u94 94) u95 95),Z2908,Z2908⟩,(R Z4210 u103 103)⟩,⟨⟨(R u4 Z990 4),(R (R Z5741 u103 103) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2187 106),Z6690,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5230,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u26 Z1293 26),Z6018,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R Z7136 u64 64) u94 94),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,Z3506⟩,⟨⟨(R u65 Z424 65),Z5479,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),(R Z6305 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),(R (R Z7482 u64 64) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩,⟨⟨(R u79 Z749 79),(R Z5654 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1972,(R Z6542 u94 94),Z1972,Z1972⟩,⟨(R u121 Z2932 121),(R Z7759 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4322⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5802 u114 114),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2225,(R Z6843 u94 94),Z2225,Z2225⟩,(R Z3234 u64 64),(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4638 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z5833,Z1129,Z1129⟩,⟨Z2319,(R Z6965 u40 40),Z2319,Z2319⟩,Z3337⟩,⟨⟨(R u1 Z192 1),Z5277,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1375,Z6102,Z1375,Z1375⟩,⟨Z2662,(R Z7221 u40 40),Z2662,Z2662⟩,Z3632⟩,⟨⟨(R u4 Z554 4),Z5523,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1814 u103 103),(R Z6366 u95 95),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2809 53),Z7584,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3840⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5686,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7826 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z5864,Z1178,Z1178⟩,⟨(R u78 Z2384 78),(R Z7010 u40 40),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3388⟩,⟨⟨Z281,(R Z5302 u114 114),Z281,Z281⟩,⟨Z1461,Z6162,Z1461,Z1461⟩,⟨Z2690,(R Z7358 u94 94),Z2690,Z2690⟩,Z3684⟩,⟨⟨Z619,Z5551,Z619,Z619⟩,⟨(R u68 Z1859 68),(R Z6426 u40 40),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2881 u64 64),(R Z7656 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3879⟩,⟨⟨Z968,(R Z5717 u103 103),Z968,Z968⟩,⟨(R u106 Z2174 106),(R Z6658 u40 40),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3041 121),(R Z7851 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩,(R Z4492 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1226 96),Z5978,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2439,(R Z7086 u95 95),Z2439,Z2439⟩,Z3469⟩,⟨⟨(R u68 Z372 68),Z5430,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6234 u80 80),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u53 Z2729 53),(R (R Z7448 u80 80) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3758⟩,⟨⟨(R u78 Z683 78),(R Z5575 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1942,(R Z6494 u94 94),Z1942,Z1942⟩,⟨(R u57 Z2914 57),(R (R Z7742 u40 40) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4222⟩,⟨⟨(R u68 Z1006 68),(R Z5746 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2193,(R Z6706 u64 64),Z2193,Z2193⟩,(R Z3180 u64 64),(R (R Z4530 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5234,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u26 Z1305 26),Z6034,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3547⟩,⟨⟨(R u78 Z467 78),Z5486,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1736 u42 42),(R Z6318 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2753,(R Z7513 u95 95),Z2753,Z2753⟩,Z3800⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z5659 u103 103),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1976,(R Z6549 u94 94),Z1976,Z1976⟩,⟨(R u121 Z2936 121),(R (R Z7765 u64 64) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4362⟩,⟨⟨(R u117 Z1062 117),Z5807,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2239,(R Z6871 u40 40),Z2239,Z2239⟩,Z3245,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4646,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,Z5837,Z1135,Z1135⟩,⟨Z2345,(R Z6976 u40 40),Z2345,Z2345⟩,Z3352⟩,⟨⟨(R u65 Z213 65),(R Z5282 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1388 u95 95),Z6118,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2667,(R (R Z7251 u40 40) u94 94),Z2667,Z2667⟩,Z3639⟩,⟨⟨(R u4 Z561 4),Z5528,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1818,(R Z6378 u40 40),Z1818,Z1818⟩,⟨(R u53 Z2819 53),(R (R Z7599 u40 40) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩,⟨⟨Z935,(R Z5696 u114 114),Z935,Z935⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6614,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3003 57),(R Z7834 u40 40),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4715,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1182,Z5868,Z1182,Z1182⟩,⟨(R u78 Z2394 78),(R Z7025 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3417⟩,⟨⟨(R u79 Z321 79),Z5306,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6178,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7398 u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3719⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5556 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u68 Z1864 68),Z6442,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2891,(R (R Z7691 u40 40) u94 94),Z2891,Z2891⟩,Z3883⟩,⟨⟨(R u4 Z976 4),(R Z5723 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2178 106),(R Z6664 u40 40),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3075 u64 64),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5219 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1248 57),(R Z5990 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7101 u40 40),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3488⟩,⟨⟨(R u1 Z389 1),(R Z5451 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),Z6262,(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96)⟩,⟨(R u117 Z2737 117),(R (R (R Z7455 u40 40) u80 80) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5579,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1959,(R Z6512 u40 40),Z1959,Z1959⟩,⟨(R u57 Z2920 57),(R Z7749 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4236⟩,⟨⟨(R u68 Z1013 68),(R (R Z5750 u103 103) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2207,Z6734,Z2207,Z2207⟩,Z3205,(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5253,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1341,Z6054,Z1341,Z1341⟩,⟨Z2576,(R Z7161 u40 40),Z2576,Z2576⟩,Z3577⟩,⟨⟨(R Z514 u15 15),(R (R Z5496 u114 114) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1761 u114 114),(R (R Z6328 u40 40) u80 80),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2758 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩,⟨⟨(R u1 Z814 1),Z5672,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1998 u40 40),(R Z6561 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2940 121),(R (R Z7782 u40 40) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4373⟩,⟨⟨(R u117 Z1069 117),Z5813,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2259 48),Z6897,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3261 u95 95),(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4678 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z5856 u114 114),Z1146,Z1146⟩,⟨(R u48 Z2350 48),(R Z6991 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3359⟩,⟨⟨(R Z250 u14 14),Z5288,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1393 u95 95),(R Z6130 u94 94),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2673,(R (R Z7259 u40 40) u95 95),Z2673,Z2673⟩,Z3649⟩,⟨⟨(R u68 Z574 68),(R Z5533 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1833 4),(R Z6398 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2833 117),(R Z7620 u40 40),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩,⟨⟨Z943,Z5700,Z943,Z943⟩,⟨(R u121 Z2126 121),(R Z6632 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),(R Z7838 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4724 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5872 u124 124),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u48 Z2404 48),(R Z7038 u80 80),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3425⟩,⟨⟨(R u4 Z339 4),(R Z5310 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u95 95),Z6202,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7421 u80 80),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3727⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5561,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u53 Z1885 53),Z6462,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2904,(R Z7718 u40 40),Z2904,Z2904⟩,Z3954⟩,⟨⟨(R u4 Z984 4),(R Z5730 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2183 106),(R (R Z6670 u40 40) u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u53 Z3123 53) 57),Z4507⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5224 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),(R Z6006 u40 40),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2467 48),(R Z7122 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3500⟩,⟨⟨(R u1 Z401 1),(R Z5460 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u1 Z1672 1),(R Z6290 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2741 117),(R (R Z7475 u40 40) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5583,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1965,(R (R Z6534 u94 94) u95 95),Z1965,Z1965⟩,⟨(R u57 Z2927 57),(R (R Z7755 u40 40) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4248⟩,⟨⟨(R u53 Z1036 53),Z5792,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2219,Z6798,Z2219,Z2219⟩,(R Z3209 u94 94),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5257,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1349,Z6070,Z1349,Z1349⟩,⟨Z2623,(R (R Z7196 u40 40) u80 80),Z2623,Z2623⟩,Z3593⟩,⟨⟨(R u79 Z525 79),(R Z5500 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1787,(R Z6338 u80 80),Z1787,Z1787⟩,⟨(R u117 Z2782 117),(R Z7552 u40 40),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3828⟩,⟨⟨(R u65 Z849 65),(R Z5677 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2072,(R (R Z6568 u64 64) u94 94),Z2072,Z2072⟩,⟨(R u121 Z2945 121),(R (R Z7795 u64 64) u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4378 u103 103)⟩,⟨⟨(R u86 Z1115 86),(R Z5823 u114 114),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u106 Z2272 106),(R Z6916 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u96 Z3299 96),Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23111 ok23111)
