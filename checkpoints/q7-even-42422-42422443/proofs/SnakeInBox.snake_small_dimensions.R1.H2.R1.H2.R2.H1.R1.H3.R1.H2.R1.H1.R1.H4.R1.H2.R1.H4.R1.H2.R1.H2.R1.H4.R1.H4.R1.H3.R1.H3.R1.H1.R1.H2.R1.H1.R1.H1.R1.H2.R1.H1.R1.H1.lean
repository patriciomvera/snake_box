import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23156 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131956831289446) (lf 155659) (lf 155659)) (node (lf 31339638579237) (lf 15571116136) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 14899724350) (lf 122609976631447) (lf 122609976631447)) (lf 8121147495)) (node (node (lf 11879587985) (lf 8412724202890844700724) (lf 11879587985) (lf 11879587985)) (node (lf 16980091067) (lf 7674566188674247294990) (lf 16980091067) (lf 16980091067)) (lf 123709622460577) (lf 3178761)) (node (node (lf 2214813717) (lf 9298167921729048674362) (lf 2214813717) (lf 2214813717)) (node (lf 7047028805) (lf 107762206408726) (lf 7047028805) (lf 7047028805)) (lf 9150634525732254580904) (lf 3227993)) (node (node (lf 15637815465) (lf 15234924564) (lf 15637815465) (lf 15637815465)) (node (lf 131406606491847) (lf 103365099356196) (lf 131406606491847) (lf 131406606491847)) (lf 17114718383) (lf 131953073193006))) (node (node (node (lf 1384601) (lf 113261375242286) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 82472767504396) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 127557845188696) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 13872496543863466164280)) (node (node (lf 12013756563) (lf 113262180548666) (lf 12013756563) (lf 12013756563)) (node (lf 12819308705) (lf 127552879132686) (lf 12819308705) (lf 12819308705)) (lf 107598678076773038304280612) (lf 3522845)) (node (node (lf 15100813457) (lf 9371972923417646891086) (lf 15100813457) (lf 15100813457)) (node (lf 630859) (lf 990893083426488346) (lf 630859) (lf 630859)) (lf 1941707) (lf 3424613)) (node (node (lf 4094042125) (lf 1022435873407041568) (lf 4094042125) (lf 4094042125)) (node (lf 62128917192777) (lf 114360350015526) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587504) (lf 1687630))) (node (node (node (lf 630797) (lf 9298194936729743179822) (lf 630797) (lf 630797)) (node (lf 16711622825) (lf 999889286625263628) (lf 16711622825) (lf 16711622825)) (lf 23220273178) (lf 2056379)) (node (node (lf 117657945956498) (lf 136353267253326) (lf 117657945956498) (lf 117657945956498)) (node (lf 13624729795) (lf 87970862596116) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 3506485)) (node (node (lf 1026919682362613922) (lf 9298276032309361573990) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 121510062301387) (lf 91270202834976) (lf 121510062301387) (lf 121510062301387)) (lf 925805) (lf 3359091)) (node (node (lf 97318524477583) (lf 1130506872374657072) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 118759067680816) (lf 123709085556881) (lf 123709085556881)) (lf 2007219) (lf 138550948364346))) (node (node (node (lf 1140973581) (lf 7896044232040197341236) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150620029082) (lf 108861046964236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139653010940110) (lf 1720444884563640382)) (node (node (lf 14563877015) (lf 139653412798566) (lf 14563877015) (lf 14563877015)) (node (lf 12027736546106405347394) (lf 114359142055956) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 132506789404901) (lf 3260743)) (node (node (lf 3825541159) (lf 1044959917515800588) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 114359947362336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211023) (lf 3473789)) (node (node (lf 11879702697) (lf 16845930564) (lf 11879702697) (lf 11879702697)) (node (lf 186924762071060) (lf 104466221613116) (lf 186924762071060) (lf 186924762071060)) (lf 8121131061) (lf 138552290541646)))) (node (node (node (node (lf 548883) (lf 138554572243056) (lf 548883) (lf 548883)) (node (lf 33538661720085) (lf 5903624713299868942348) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 8560262135479863541828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986798679)) (node (node (lf 1204243) (lf 8486529193584326639668) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7674638246268285353998) (lf 1564735) (lf 1564735)) (lf 1013431976714698912) (lf 3293449)) (node (node (lf 4093861909) (lf 9371972912422530613306) (lf 4093861909) (lf 4093861909)) (node (lf 13490512069) (lf 118757322850326) (lf 13490512069) (lf 13490512069)) (lf 893003) (lf 3440987)) (node (node (lf 483371) (lf 1022418280818081818) (lf 483371) (lf 483371)) (node (lf 8191291231262545068174) (lf 14899511332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695761) (lf 1474612))) (node (node (node (lf 1006739467) (lf 126455514972206) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 7969687071156861091852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136903762043081) (lf 136905775325369)) (node (node (lf 99516071190675) (lf 126456320278586) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025441) (lf 7674539170375017906196) (lf 12685025441) (lf 12685025441)) (lf 9003074085041039229124) (lf 3162407)) (node (node (lf 11208532131) (lf 9371972927815693402198) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 8560136011600552755226) (lf 13758980291) (lf 13758980291)) (lf 1958091) (lf 3424615)) (node (node (lf 11068532865974057385996) (lf 16845635616) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 101553901350691461164236816) (lf 8560118009296671146032) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1085497268139327664) (lf 1884262))) (node (node (node (lf 13691363466) (lf 112162266251316) (lf 13691363466) (lf 13691363466)) (node (lf 11584834534455804051498) (lf 990893082486964236) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15034196172) (lf 208915598835772)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (node (lf 6778560579) (lf 96766955749396) (lf 6778560579) (lf 6778560579)) (lf 62129454243941) (lf 3277113)) (node (node (lf 1324083581899038754) (lf 1022399588180606988) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 121510062301381) (lf 101165807632416) (lf 121510062301381) (lf 121510062301381)) (lf 8389501005) (lf 3252619)) (node (node (lf 105015105904783) (lf 16845766704) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609906966728) (lf 990895284463042616) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023603) (lf 123158993305676))) (node (node (node (lf 2214731789) (lf 9150422829054728552500) (lf 2214731789) (lf 2214731789)) (node (lf 1548349) (lf 122060555780108) (lf 1548349) (lf 1548349)) (lf 53332287299617) (lf 140204310388959)) (node (node (lf 12416458905) (lf 139654620758136) (lf 12416458905) (lf 12416458905)) (node (lf 127008023044291) (lf 14765162516) (lf 127008023044291) (lf 127008023044291)) (lf 136904835915977) (lf 3457357)) (node (node (lf 7046766629) (lf 15234875406) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 14765260832) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7449927727) (lf 3383707)) (node (node (lf 16174686377) (lf 1022435876628267088) (lf 16174686377) (lf 16174686377)) (node (lf 1540295949653041222) (lf 999907981544439868) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 958565) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593222676) (lf 7969660049559096819724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 14899789894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783975)) (node (node (lf 3422773267) (lf 9371972909123995729972) (lf 3422773267) (lf 3422773267)) (node (lf 17114325179) (lf 103363622961166) (lf 17114325179) (lf 17114325179)) (lf 843875) (lf 3260687)) (node (node (lf 4093911053) (lf 9371873843126332932172) (lf 4093911053) (lf 4093911053)) (node (lf 14027399365) (lf 6936696432321592819738) (lf 14027399365) (lf 14027399365)) (lf 909355) (lf 3318163)) (node (node (lf 12550791339) (lf 1022435873004388378) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 96768163708966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577312605488510795824) (lf 117659824472116))) (node (node (node (lf 11476770955) (lf 7600896323561772761134) (lf 11476770955) (lf 11476770955)) (node (lf 1405154423310975000) (lf 6936696424625011425292) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1117015867454570696) (lf 1121531563521933528)) (node (node (lf 12080816274) (lf 139650460008506) (lf 12080816274) (lf 12080816274)) (node (lf 104466222612640) (lf 84672327663636) (lf 104466222612640) (lf 104466222612640)) (lf 57731273252903) (lf 3457325)) (node (node (lf 12013854883) (lf 9372026976508780085344) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 114359544709146) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056395) (lf 3359083)) (node (node (lf 26941189349415) (lf 1130506871569350692) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573321) (lf 103365904662576) (lf 123709085573321) (lf 123709085573321)) (lf 974947) (lf 2080894))) (node (node (node (lf 9961593105863934074890) (lf 125356405981236) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11584834533905444192282) (lf 990895281510252556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 138553499295948) (lf 139104127525053)) (node (node (lf 3825410069) (lf 139653010145376) (lf 3825410069) (lf 3825410069)) (node (lf 112163609419970) (lf 990895282047123476) (lf 112163609419970) (lf 112163609419970)) (lf 62129454243881) (lf 3440955)) (node (node (lf 95668787273890) (lf 1022408384273760268) (lf 95668787273890) (lf 95668787273890)) (node (lf 130306155323533) (lf 103364830920736) (lf 130306155323533) (lf 130306155323533)) (lf 16980517101) (lf 3449251)) (node (node (lf 8781442908838841073806) (lf 15235219512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 118759604551736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1859795) (lf 138552156323916))) (node (node (node (lf 5436219409) (lf 8265060178308352278580) (lf 5436219409) (lf 5436219409)) (node (lf 499771) (lf 127552744914956) (lf 499771) (lf 499771)) (lf 123710025212113) (lf 1148555360443678910)) (node (node (lf 1269787) (lf 8855355991966666555450) (lf 1269787) (lf 1269787)) (node (lf 1035945575865450695) (lf 6789122477532624715798) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 132506789388457) (lf 3178833)) (node (node (lf 11342766245) (lf 1022413882368851988) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945543) (lf 990888686051000356) (lf 122609573945543) (lf 122609573945543)) (lf 16175194343) (lf 3506559)) (node (node (lf 3959857203) (lf 124809335472216) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 990910677894496316) (lf 119311441748167) (lf 119311441748167)) (lf 16712114405) (lf 125359358771296)))) (node (node (node (node (lf 1188989886728962064) (lf 8264952088618760306734) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103916265447589) (lf 81373255860236) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901719) (lf 14899871824) (lf 8120901719) (lf 8120901719)) (lf 2039929)) (node (node (lf 14161191059) (lf 9150666023434607001652) (lf 14161191059) (lf 14161191059)) (node (lf 12819341497) (lf 114358739402766) (lf 12819341497) (lf 12819341497)) (lf 1859747) (lf 3293463)) (node (node (lf 1279055281669701644) (lf 9150621000632472748108) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 15638077641) (lf 87971265249306) (lf 15638077641) (lf 15638077641)) (lf 13355938164704931299370) (lf 3490145)) (node (node (lf 837765199679471754) (lf 16845586458) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434569) (lf 990895283255083046) (lf 62127843434569) (lf 62127843434569)) (lf 132507057856689) (lf 138550545711156))) (node (node (node (lf 13624270987) (lf 9150512897748741242926) (lf 13624270987) (lf 13624270987)) (node (lf 12416622761) (lf 990879888347234316) (lf 12416622761) (lf 12416622761)) (lf 9150593986187843141784) (lf 1121531562716496056)) (node (node (lf 1252047977019793426) (lf 138552156323916) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4765294659) (lf 7674566191972782178324) (lf 4765294659) (lf 4765294659)) (lf 135805324288167) (lf 3309873)) (node (node (lf 6778429477) (lf 9298240002412830916708) (lf 6778429477) (lf 6778429477)) (node (lf 12248998395249496195084) (lf 14765211674) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1941613) (lf 3408241)) (node (node (lf 34637770711055) (lf 16845668388) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595473) (lf 108863462883376) (lf 132505178595473) (lf 132505178595473)) (lf 2023669) (lf 123157785346106))) (node (node (node (lf 113259362508938) (lf 138550545711156) (lf 113259362508938) (lf 113259362508938)) (node (lf 103916399648923) (lf 999903580276637708) (lf 103916399648923) (lf 103916399648923)) (lf 140202699579599) (lf 1139548160517701820)) (node (node (lf 5973155865) (lf 139653278580836) (lf 5973155865) (lf 5973155865)) (node (lf 125358017413317) (lf 7969849205141493235732) (lf 125358017413317) (lf 125358017413317)) (lf 66527500738601) (lf 3350935)) (node (node (lf 126455515504802) (lf 1022431474018287628) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132676) (lf 7969885240535582031904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980484301) (lf 3375485)) (node (node (lf 1450033) (lf 1044959920737026108) (lf 1450033) (lf 1450033)) (node (lf 117661905731730) (lf 7969849227131725791292) (lf 117661905731730) (lf 117661905731730)) (lf 2007157) (lf 125358150811726))) (node (node (node (lf 14026940559) (lf 8265069185507607035956) (lf 14026940559) (lf 14026940559)) (node (lf 8389107765) (lf 6051207674188580175886) (lf 8389107765) (lf 8389107765)) (lf 123710025113761) (lf 3416479)) (node (node (lf 12483518610) (lf 9150512904345811009594) (lf 12483518610) (lf 12483518610)) (node (lf 5973286983) (lf 101165136543766) (lf 5973286983) (lf 5973286983)) (lf 136905372803241) (lf 3424597)) (node (node (lf 11879653541) (lf 1022431474555158548) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 990893084097576996) (lf 122609573945487) (lf 122609573945487)) (lf 17114718439) (lf 113261375242286)) (node (node (lf 12550824099) (lf 1859804) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 14765490236) (lf 122610110881943) (lf 122610110881943)) (lf 16443547829) (lf 126459138850916))))) (node (node (node (node (node (lf 286731) (lf 136354877866086) (lf 286731) (lf 286731)) (node (lf 31339638579221) (lf 5534662810227242549260) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 990900782826569796) (lf 135804653068487) (lf 135804653068487)) (lf 8121147479)) (node (node (lf 14027071633) (lf 8486511179185817124916) (lf 14027071633) (lf 14027071633)) (node (lf 139100906021045) (lf 87970459942926) (lf 139100906021045) (lf 139100906021045)) (lf 1013431976714764496) (lf 3211529)) (node (node (lf 2214813709) (lf 8855464078357723643962) (lf 2214813709) (lf 2214813709)) (node (lf 5973352521) (lf 108861718052886) (lf 5973352521) (lf 5973352521)) (lf 9150666052579047833768) (lf 3277145)) (node (node (lf 15637881001) (lf 16845537300) (lf 15637881001) (lf 15637881001)) (node (lf 122609439662223) (lf 107763145932836) (lf 122609439662223) (lf 122609439662223)) (lf 16040714415) (lf 136351119769646))) (node (node (node (lf 1646745) (lf 117659421818926) (lf 1646745) (lf 1646745)) (node (lf 6936804533563976614036) (lf 5903651734897633214476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 1818844) (lf 123709622509769) (lf 123709622509769)) (lf 13872496543863466033208)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (node (lf 12819243169) (lf 82473304375316) (lf 12819243169) (lf 12819243169)) (lf 107598678076771388835266596) (lf 3178785)) (node (node (lf 123156108083344) (lf 9371981930616901648462) (lf 123156108083344) (lf 123156108083344)) (node (lf 647243) (lf 101165404979226) (lf 647243) (lf 647243)) (lf 1941675) (lf 3457381)) (node (node (lf 4093943821) (lf 124809335013408) (lf 4093943821) (lf 4093943821)) (node (lf 101553310987325458780586000) (lf 118758396592166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8892402629997261095088) (lf 1753174))) (node (node (node (lf 112709673787531) (lf 9372026949020989390894) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 90169349013516) (lf 16711622809) (lf 16711622809)) (lf 23220273178) (lf 2072701)) (node (node (lf 14362542231) (lf 138552290541646) (lf 14362542231) (lf 14362542231)) (node (lf 14161600707) (lf 990882087907393556) (lf 14161600707) (lf 14161600707)) (lf 9076843046387410583718) (lf 3178809)) (node (node (lf 125356406513826) (lf 9298276037806919712880) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912724082829) (lf 7674638256163890004000) (lf 114912724082829) (lf 114912724082829)) (lf 8389501029) (lf 3391859)) (node (node (lf 105015240155279) (lf 138003608895536) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579089) (lf 14765391920) (lf 132505178579089) (lf 132505178579089)) (lf 2056439) (lf 139650460008506))) (node (node (node (lf 2214731791) (lf 8264979113515059462196) (lf 2214731791) (lf 2214731791)) (node (lf 9224227824150619963546) (lf 114358605185036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1144037465621446862) (lf 210015244697662)) (node (node (lf 10805780629) (lf 136355548954736) (lf 10805780629) (lf 10805780629)) (node (lf 12027736550504451858498) (lf 990910675210141716) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 136904835916005) (lf 3342663)) (node (node (lf 7046766631) (lf 15234859020) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 118757993938976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584210991) (lf 3506557)) (node (node (lf 11879702673) (lf 138003609075782) (lf 11879702673) (lf 11879702673)) (node (lf 186924761907220) (lf 990899682778054716) (lf 186924761907220) (lf 186924761907220)) (lf 8389566565) (lf 139651802185806)))) (node (node (node (node (lf 1204363) (lf 139654083887216) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 6936642381429482881036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 14765555780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114800375)) (node (node (lf 1543675923) (lf 8855464075059188760628) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705583) (lf 990888684574605326) (lf 69823216705583) (lf 69823216705583)) (lf 1013431976446263456) (lf 3326217)) (node (node (lf 4093861901) (lf 9298239979323086733370) (lf 4093861901) (lf 4093861901)) (node (lf 14027399367) (lf 14765178902) (lf 14027399367) (lf 14027399367)) (lf 892971) (lf 3473755)) (node (node (lf 3959808043) (lf 1022420479841370138) (lf 3959808043) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 6789194543922755797030) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 62129454063665) (lf 102266661453876))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (node (lf 9002857884217955877012) (lf 990876589812301836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136903762043033) (lf 136905641238745)) (node (node (lf 98966248267922) (lf 131953878499386) (lf 98966248267922) (lf 98966248267922)) (node (lf 12416589985) (lf 7969687075554907602964) (lf 12416589985) (lf 12416589985)) (lf 9003074085041039229092) (lf 3227943)) (node (node (lf 11476967587) (lf 9372026971011221946454) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 103364428267546) (lf 13758980235) (lf 13758980235)) (lf 1958059) (lf 3457383)) (node (node (lf 11068532865973654683660) (lf 1022408385884373028) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 123709085573325) (lf 101166881374256) (lf 123709085573325) (lf 123709085573325)) (lf 974965) (lf 1966192))) (node (node (node (lf 13691388045) (lf 113261777895476) (lf 13691388045) (lf 13691388045)) (node (lf 11584834534455804051482) (lf 101164465455116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16913268957) (lf 208915598770236)) (node (node (lf 3825410071) (lf 136353804124246) (lf 3825410071) (lf 3825410071)) (node (lf 6778593349) (lf 7969822183543728963604) (lf 6778593349) (lf 6778593349)) (lf 66527500755045) (lf 3309881)) (node (node (lf 1324114368627277863) (lf 1022401787203895308) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 114912724033677) (lf 7010609512704666730528) (lf 114912724033677) (lf 114912724033677)) (lf 1024109) (lf 3375481)) (node (node (lf 131403384938639) (lf 1022435875017654328) (lf 131403384938639) (lf 131403384938639)) (node (lf 8265082710607389065360) (lf 103366441533496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2056419) (lf 125358016593996))) (node (node (node (lf 5435957261) (lf 9297996781644673400884) (lf 5435957261) (lf 5435957261)) (node (lf 4094124085) (lf 1044956069225103372) (lf 4094124085) (lf 4094124085)) (lf 193520556769360) (lf 140204310257855)) (node (node (lf 14563942553) (lf 139654889193596) (lf 14563942553) (lf 14563942553)) (node (lf 127008023109831) (lf 14899380244) (lf 127008023109831) (lf 127008023109831)) (lf 136904835915945) (lf 3490125)) (node (node (lf 3825606697) (lf 16845488142) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 14899478560) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8523735119) (lf 3408255)) (node (node (lf 16174686353) (lf 1044959922079203408) (lf 16174686353) (lf 16174686353)) (node (lf 1540295949653041174) (lf 108864268189756) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 7852564533) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 98967723868206) (lf 1597587) (lf 1597587)) (node (lf 103916265447603) (lf 990873291277369356) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 127556637229126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783959)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 17114325167) (lf 990896381156114446) (lf 17114325167) (lf 17114325167)) (lf 1876195) (lf 3162391)) (node (node (lf 4093812749) (lf 8486529206778466173004) (lf 4093812749) (lf 4093812749)) (node (lf 14564270277) (lf 7674566195271317061658) (lf 14564270277) (lf 14564270277)) (lf 811083) (lf 3375457)) (node (node (lf 11745452171) (lf 124809334964250) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 7969822193439333613606) (lf 1712209) (lf 1712209)) (lf 132507192074449) (lf 125356405981236))) (node (node (node (lf 13624254603) (lf 9297996778346138517550) (lf 13624254603) (lf 13624254603)) (node (lf 1405189058262892568) (lf 7010483400919983849484) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 1008925627905540248) (lf 1121531563521933496)) (node (node (lf 12080840853) (lf 117661435084876) (lf 12080840853) (lf 12080840853)) (node (lf 104466222547104) (lf 6789122476433113088020) (lf 104466222547104) (lf 104466222547104)) (lf 108203214782563847118798918) (lf 3178801)) (node (node (lf 12013887651) (lf 9150621013826612281444) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 118757591285786) (lf 1679437) (lf 1679437)) (lf 2056363) (lf 3391851)) (node (node (lf 34637904994343) (lf 1130507971080994852) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 990896383437815856) (lf 132505178595529) (lf 132505178595529)) (lf 974899) (lf 112162668904506))) (node (node (node (lf 113811198713999) (lf 126455917625396) (lf 113811198713999) (lf 113811198713999)) (node (lf 105016045559987) (lf 999902480764993548) (lf 105016045559987) (lf 105016045559987)) (lf 123710025162959) (lf 1139548161054703836)) (node (node (lf 5972893717) (lf 126459138850916) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649893058) (lf 999902481301864468) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 66528037642341) (lf 3506491)) (node (node (lf 1035923583082487970) (lf 1022418279878557708) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 121509793800333) (lf 104464342564896) (lf 121509793800333) (lf 121509793800333)) (lf 16175177933) (lf 3473785)) (node (node (lf 8781505959783715651726) (lf 16845832248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 14765457464) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859763) (lf 139651667968076))) (node (node (node (lf 9731956877) (lf 8855355988668131672116) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 7969660050658608447502) (lf 8389107771) (lf 8389107771)) (lf 123710025212065) (lf 1148555360443547838)) (node (node (lf 483355) (lf 9150503897146556252218) (lf 483355) (lf 483355)) (node (lf 1035945575865442498) (lf 999887088273063958) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136904835899593) (lf 3244369)) (node (node (lf 11879653543) (lf 1022418280415428628) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967751) (lf 8560081973902582349860) (lf 131405666967751) (lf 131405666967751)) (lf 17114734831) (lf 98967723868206)) (node (node (lf 12550840499) (lf 1044959922616074328) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 999917877149237308) (lf 119311441748119) (lf 119311441748119)) (lf 16712114357) (lf 131956428636256)))) (node (node (node (node (lf 1253521) (lf 9297969756748374245422) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 5682272791614206427148) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 127557308317776) (lf 66526963769431) (lf 66526963769431)) (lf 66528440164409)) (node (node (lf 10403111059) (lf 9298239976024551850036) (lf 10403111059) (lf 10403111059)) (node (lf 12819341489) (lf 118756785979406) (lf 12819341489) (lf 12819341489)) (lf 1876069) (lf 3326231)) (node (node (lf 1318945) (lf 8855401038958056620110) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 90170288537626) (lf 15638143177) (lf 15638143177)) (lf 1958125) (lf 3514795)) (node (node (lf 2885984269) (lf 1022413883174158368) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192783) (lf 103365233573926) (lf 62128917192783) (lf 62128917192783)) (lf 132507057660081) (lf 139650057355316))) (node (node (node (lf 11476885643) (lf 9298086850338686091310) (lf 11476885643) (lf 11476885643)) (node (lf 12416622745) (lf 999887087601975308) (lf 12416622745) (lf 12416622745)) (lf 1117015867454455960) (lf 1121530463204868280)) (node (node (lf 152837887819799) (lf 139651667968076) (lf 152837887819799) (lf 152837887819799)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3375413)) (node (node (lf 10773348927599102173218) (lf 9298276031209849946212) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12249124497688531386380) (lf 14899429402) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194661) (lf 3441009)) (node (node (lf 97318524510375) (lf 1022413883576811558) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 990906279042613296) (lf 123709085556937) (lf 123709085556937)) (lf 2056437) (lf 125356808634426))) (node (node (node (lf 113261375783055) (lf 139650057355316) (lf 113261375783055) (lf 113261375783055)) (node (lf 103916399583387) (lf 104463000387596) (lf 103916399583387) (lf 103916399583387)) (lf 1144037465621446862) (lf 9335178535360133824700)) (node (node (lf 10268893333) (lf 131956831289446) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 990896381558767636) (lf 1630279) (lf 1630279)) (lf 66528037642313) (lf 3547567)) (node (node (lf 1384489) (lf 1022435872064864268) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 108862389141536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 3391869)) (node (node (lf 3288719401) (lf 15235252284) (lf 3288719401) (lf 3288719401)) (node (lf 5973254165) (lf 990896384243122236) (lf 5973254165) (lf 5973254165)) (lf 8389599349) (lf 126457662455886))) (node (node (node (lf 10805715085) (lf 9371873829932193398836) (lf 10805715085) (lf 10805715085)) (node (lf 8389107765) (lf 82472901722126) (lf 8389107765) (lf 8389107765)) (lf 123709890961617) (lf 3449251)) (node (node (lf 12483518602) (lf 9371873833230728282170) (lf 12483518602) (lf 12483518602)) (node (lf 7047028807) (lf 990895282181341206) (lf 7047028807) (lf 7047028807)) (lf 9150666052579048063176) (lf 3490133)) (node (node (lf 12416524453) (lf 1022435872601735188) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 8560118002699601379364) (lf 131405666967695) (lf 131405666967695)) (lf 16040911055) (lf 117659421818926)) (node (node (lf 12550824083) (lf 2056412) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 14899707964) (lf 135804250415303) (lf 135804250415303)) (lf 1135043461982748852) (lf 131956697071716))))) (node (node (node (node (node (lf 548875) (lf 138553901154406) (lf 548875) (lf 548875)) (node (lf 33538930286613) (lf 7969633027961332547596) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 7969930296323065118788) (lf 122609976533143) (lf 122609976533143)) (lf 8523800679)) (node (node (lf 14027202705) (lf 8855446060660679245876) (lf 14027202705) (lf 14027202705)) (node (lf 16980091061) (lf 990883187016384526) (lf 16980091061) (lf 16980091061)) (lf 8302034753247350751392) (lf 3227913)) (node (node (lf 4093911067) (lf 9150611983537613340730) (lf 4093911067) (lf 4093911067)) (node (lf 7047094345) (lf 114359276273686) (lf 7047094345) (lf 7047094345)) (lf 9150666052578913616040) (lf 3359067)) (node (node (lf 1400875) (lf 16845553686) (lf 1400875) (lf 1400875)) (node (lf 131406606491791) (lf 990910676283883556) (lf 131406606491791) (lf 131406606491791)) (lf 1974385) (lf 138550143057966))) (node (node (node (lf 1646761) (lf 123156980039726) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759972) (lf 6936669403027247153164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930391) (lf 15571058792) (lf 136904298930391) (lf 136904298930391)) (lf 13872496542763149099064)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 12685090993) (lf 5903651739295679725588) (lf 12685090993) (lf 12685090993)) (lf 130307766132933) (lf 3244321)) (node (node (lf 2617548835) (lf 9372026966613175435342) (lf 2617548835) (lf 2617548835)) (node (lf 614467) (lf 7969840201240773361690) (lf 614467) (lf 614467)) (lf 1958115) (lf 3506533)) (node (node (lf 11068316686594471133196) (lf 138003608764448) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 101553901283135817486237712) (lf 14765309990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1085498367919390896) (lf 1835104))) (node (node (node (lf 9664831626) (lf 9372080992216517935150) (lf 9664831626) (lf 9664831626)) (node (lf 1116994424494424216) (lf 7969786150348663422988) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 139103322218701) (lf 208915598835820)) (node (node (lf 1253401) (lf 139651802185806) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 990883187419037716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 3211577)) (node (node (lf 125356406538405) (lf 1022395190134030348) (lf 125356406538405) (lf 125356406538405)) (node (lf 112713566560397) (lf 96767761055776) (lf 112713566560397) (lf 112713566560397)) (lf 7315693645) (lf 3424627)) (node (node (lf 131403519221903) (lf 1044959919931719728) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 14899609648) (lf 132506252353737) (lf 132506252353737)) (lf 2023651) (lf 113263388508236))) (node (node (node (lf 3288473615) (lf 8412553066105004310580) (lf 3288473615) (lf 3288473615)) (node (lf 9224218816401005428890) (lf 990910674673270796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 139652943757518) (lf 210015244632126)) (node (node (lf 12416393365) (lf 139654083887216) (lf 12416393365) (lf 12416393365)) (node (lf 118211393167559) (lf 118757188632596) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803303) (lf 3375437)) (node (node (lf 3288670245) (lf 1022398488803180558) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 122060555943968) (lf 1695823) (lf 1695823)) (lf 8523735143) (lf 3539325)) (node (node (lf 16174686383) (lf 15235334214) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 107764756545596) (lf 1761367) (lf 1761367)) (lf 1024117) (lf 123159664394326)))) (node (node (node (node (lf 1335435) (lf 138555109113976) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 7010429357724455305228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 114362497499206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130791)) (node (node (lf 3422724115) (lf 9150611980239078457396) (lf 3422724115) (lf 3422724115)) (node (lf 174826577149998) (lf 96766553096206) (lf 174826577149998) (lf 174826577149998)) (lf 1013430876934635680) (lf 3162383)) (node (node (lf 2214764557) (lf 9372062984415078187066) (lf 2214764557) (lf 2214764557)) (node (lf 14564270279) (lf 14899396630) (lf 14564270279) (lf 14564270279)) (lf 909411) (lf 3490139)) (node (node (lf 3959775243) (lf 1022425977399590938) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125297806) (lf 990888686185218086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312605488510992464) (lf 112162266251316))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 8559982881516640485388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136904298930377) (lf 136905641107641)) (node (node (lf 10201768082) (lf 136351925076026) (lf 10201768082) (lf 10201768082)) (node (lf 855787295642878112) (lf 990876590349172756) (lf 855787295642878112) (lf 855787295642878112)) (lf 9003056068993060733092) (lf 3260711)) (node (node (lf 12013838499) (lf 8486529217773582450784) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 7969849208440028119066) (lf 13893198019) (lf 13893198019)) (lf 1859787) (lf 3309929)) (node (node (lf 11068532865974057336844) (lf 1022418281489170468) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 132505178595533) (lf 7010609521500759752752) (lf 132505178595533) (lf 132505178595533)) (lf 958563) (lf 2031736))) (node (node (node (lf 1215997189231337482) (lf 117659824472116) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 11584834534455803985946) (lf 7010609501709550452748) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 138553499295948) (lf 1711436585663037500)) (node (node (lf 5972893719) (lf 138552827412566) (lf 5972893719) (lf 5972893719)) (node (lf 6778626117) (lf 101165002326036) (lf 6778626117) (lf 6778626117)) (lf 66528037642343) (lf 3359035)) (node (node (lf 127005338443943) (lf 1022405085738827788) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960662733) (lf 990895282852429856) (lf 130306960662733) (lf 130306960662733)) (lf 893005) (lf 3408249)) (node (node (lf 7010555477762724118670) (lf 138003608961080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 114361557975096) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056403) (lf 131955086458956))) (node (node (node (lf 3288604689) (lf 9371783757939645825076) (lf 3288604689) (lf 3288604689)) (node (lf 4094124085) (lf 14765096972) (lf 4094124085) (lf 4094124085)) (lf 193520556769312) (lf 140203773386943)) (node (node (lf 14564139161) (lf 7600977394952135344186) (lf 14564139161) (lf 14564139161)) (node (lf 1035941177416278210) (lf 127553281785876) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136905372803301) (lf 3440975)) (node (node (lf 7046832169) (lf 1022401787740766228) (lf 7046832169) (lf 7046832169)) (node (lf 122609573945547) (lf 127554087092256) (lf 122609573945547) (lf 122609573945547)) (lf 8523735087) (lf 3441023)) (node (node (lf 1080961229026295952) (lf 15235416144) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1540295949585793046) (lf 999913479102660668) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 958517) (lf 138552827412566)))) (node (node (node (node (lf 1597603) (lf 6862999539014284247086) (lf 1597603) (lf 1597603)) (node (lf 101716973740181) (lf 999880490532110348) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 10403094675) (lf 9150620987438333214772) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866543) (lf 104463134605326) (lf 140200551866543) (lf 140200551866543)) (lf 1892579) (lf 3227927)) (node (node (lf 1279039888104259596) (lf 9150611993433217990732) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 15638012101) (lf 7969714100451206758426) (lf 15638012101) (lf 15638012101)) (lf 811051) (lf 3408225)) (node (node (lf 12550758563) (lf 1044959918455324698) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 8560118003799113007142) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809) (lf 131953475846196))) (node (node (node (lf 10403045515) (lf 9298077843139431333934) (lf 10403045515) (lf 10403045515)) (node (lf 1405189058262794264) (lf 7674566187574735667212) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1117015867454570648) (lf 1121531563521802424)) (node (node (lf 152833727062034) (lf 126457528238156) (lf 152833727062034) (lf 152833727062034)) (node (lf 104465954111648) (lf 6936696429023057936404) (lf 104465954111648) (lf 104465954111648)) (lf 108203214782563847118798886) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 9298194966416557129828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 122060555894810) (lf 44535388872717) (lf 44535388872717)) (lf 1663147) (lf 3457387)) (node (node (lf 26941189316623) (lf 1044959919126413348) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 104465416306736) (lf 132506252353743) (lf 132506252353743)) (lf 811059) (lf 113262180548666))) (node (node (node (lf 113811198697611) (lf 131953475846196) (lf 113811198697611) (lf 113811198697611)) (node (lf 105016045559979) (lf 103363488743436) (lf 105016045559979) (lf 105016045559979)) (lf 140202833862871) (lf 1139548161054703804)) (node (node (lf 3825475609) (lf 136354743648356) (lf 3825475609) (lf 3825475609)) (node (lf 125357748953282) (lf 8560136008302017871892) (lf 125357748953282) (lf 125357748953282)) (lf 62129454227529) (lf 3522875)) (node (node (lf 126455112851618) (lf 1022420478901846028) (lf 126455112851618) (lf 126455112851618)) (node (lf 130305886822541) (lf 107762877497376) (lf 130305886822541) (lf 130305886822541)) (lf 16980484325) (lf 3187075)) (node (node (lf 8781505959783715618958) (lf 124809335242812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 14899675192) (lf 14430134467) (lf 14430134467)) (lf 1728691) (lf 117661569302606))) (node (node (node (lf 10805715087) (lf 9298077846437966217268) (lf 10805715087) (lf 10805715087)) (node (lf 8389107771) (lf 990873291411587086) (lf 8389107771) (lf 8389107771)) (lf 123710025179345) (lf 1148555359906676926)) (node (node (lf 102264984453258) (lf 9371864826031473524794) (lf 102264984453258) (lf 102264984453258)) (node (lf 4899528773) (lf 87970996813846) (lf 4899528773) (lf 4899528773)) (lf 136904835899561) (lf 3342673)) (node (node (lf 12416524455) (lf 1022420479438716948) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 96768029491236) (lf 114912858267791) (lf 114912858267791)) (lf 16175194319) (lf 1425454)) (node (node (lf 12148170915) (lf 15235481688) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 118759872987196) (lf 122610110881991) (lf 122610110881991)) (lf 16980549861) (lf 138553498501216)))) (node (node (node (node (lf 1384593) (lf 102266258800686) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 990874390789013516) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 14765719640) (lf 8120967257) (lf 8120967257)) (lf 66527500640313)) (node (node (lf 12013723795) (lf 9372080995515052818484) (lf 12013723795) (lf 12013723795)) (node (lf 12819341473) (lf 14765113358) (lf 12819341473) (lf 12819341473)) (lf 57731139018789) (lf 3375389)) (node (node (lf 1297089471455625232) (lf 9150548944137946316878) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 7969786158045244817434) (lf 1663051) (lf 1663051)) (lf 1941731) (lf 3375461)) (node (node (lf 4094042149) (lf 1022420480244023328) (lf 4094042149) (lf 4094042149)) (node (lf 62127843434513) (lf 990896382766727206) (lf 62127843434513) (lf 62127843434513)) (lf 132506789224625) (lf 1523770))) (node (node (node (lf 13624369291) (lf 9150548926545760272430) (lf 13624369291) (lf 13624369291)) (node (lf 16711622837) (lf 87970325725196) (lf 16711622837) (lf 16711622837)) (lf 2834506) (lf 2072827)) (node (node (lf 118207768879251) (lf 123159127523406) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 990879888884105236) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 3424565)) (node (node (lf 98967322140834) (lf 9298240003512342544486) (lf 98967322140834) (lf 98967322140834)) (node (lf 12249124496039062568972) (lf 127553684439066) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389533805) (lf 3457393)) (node (node (lf 105015240155307) (lf 1044959919260631078) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579145) (lf 114361021104176) (lf 132505178579145) (lf 132505178579145)) (lf 2007267) (lf 131953878499386))) (node (node (node (lf 113261375774858) (lf 7527109350565335220276) (lf 113261375774858) (lf 113261375774858)) (node (lf 105015911211163) (lf 107761535320076) (lf 105015911211163) (lf 105015911211163)) (lf 123160269340878) (lf 2089087)) (node (node (lf 10805780631) (lf 136354877866086) (lf 10805780631) (lf 10805780631)) (node (lf 56630687948871) (lf 999903580813508628) (lf 56630687948871) (lf 56630687948871)) (lf 108807751456828358694338600) (lf 3195205)) (node (node (lf 2751782949) (lf 124809334849548) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 7969930276531855818784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211047) (lf 3416479)) (node (node (lf 7583703087) (lf 16845865020) (lf 7583703087) (lf 7583703087)) (node (lf 186924762071108) (lf 999903583497863228) (lf 186924762071108) (lf 186924762071108)) (lf 8121131109) (lf 131955220676686))) (node (node (node (lf 11879456909) (lf 8412679166894570913844) (lf 11879456909) (lf 11879456909)) (node (lf 1024061) (lf 7969687072256372719630) (lf 1024061) (lf 1024061)) (lf 123709890961569) (lf 3514795)) (node (node (lf 102264984453258) (lf 9150548933142830039098) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 999902481436082198) (lf 5436416069) (lf 5436416069)) (lf 9150666052579048063144) (lf 3424599)) (node (node (lf 15637749925) (lf 124809334915092) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 7010609514903689986084) (lf 122609439695047) (lf 122609439695047)) (lf 16040911023) (lf 123156980039726)) (node (node (lf 837768498751226002) (lf 1859806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 127555966140476) (lf 135804250415255) (lf 135804250415255)) (lf 2023543) (lf 136354743648356))))) (node (node (node (node (node (lf 286739) (lf 139653412798566) (lf 286739) (lf 286739)) (node (lf 31339638464533) (lf 5682263784414951669772) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 8560226106682844512324) (lf 135804653068439) (lf 135804653068439)) (lf 8523800663)) (node (node (lf 7674638256168252850316) (lf 9298167918430513791028) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138551150198964) (lf 91268994875406) (lf 138551150198964) (lf 138551150198964)) (lf 1013431976714764448) (lf 3260681)) (node (node (lf 1812111373) (lf 9298185936127558189114) (lf 1812111373) (lf 1812111373)) (node (lf 7047159881) (lf 990910675344359446) (lf 7047159881) (lf 7047159881)) (lf 909421) (lf 3391835)) (node (node (lf 385067) (lf 1022405086678351898) (lf 385067) (lf 385067)) (node (lf 8781650092566125297862) (lf 14765293604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856716849) (lf 139649654702126))) (node (node (node (lf 109962438312080) (lf 125356003328046) (lf 109962438312080) (lf 109962438312080)) (node (lf 9002857885867424759956) (lf 7674539165976971395084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 15571075176) (lf 123709622509721) (lf 123709622509721)) (lf 136905775456473)) (node (node (lf 434197) (lf 125356808634426) (lf 434197) (lf 434197)) (node (lf 12685090977) (lf 6936669407425293664276) (lf 12685090977) (lf 12685090977)) (lf 128108474179749) (lf 3195173)) (node (node (lf 2886000675) (lf 9372081009808703979598) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 990895282449776666) (lf 13893214411) (lf 13893214411)) (lf 2056431) (lf 3359079)) (node (node (lf 11068532865974057386020) (lf 15235022880) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 101553901350691461298454544) (lf 990893084902883376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085498367650955440) (lf 1867876))) (node (node (node (lf 112159850864778) (lf 102266661453876) (lf 112159850864778) (lf 112159850864778)) (node (lf 1531963) (lf 96766418878476) (lf 1531963) (lf 1531963)) (lf 138553499295948) (lf 1711436585663037500)) (node (node (lf 1677910037) (lf 125358687682646) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 7969786154746709934100) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3227961)) (node (node (lf 56628003282983) (lf 1022398488668962828) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 7969822190140798730272) (lf 121509793849485) (lf 121509793849485)) (lf 893029) (lf 3506547)) (node (node (lf 96218744414351) (lf 15235153968) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353681) (lf 127555160834096) (lf 132506252353681) (lf 132506252353681)) (lf 2023635) (lf 117661435084876))) (node (node (node (lf 5435957263) (lf 8855274923874838855732) (lf 5435957263) (lf 5435957263)) (node (lf 9224227823600260169882) (lf 118756651761676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1843297) (lf 1720444884563640382)) (node (node (lf 14563877013) (lf 138555109113976) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 122060555845652) (lf 118211393151171) (lf 118211393151171)) (lf 132506789404873) (lf 3440973)) (node (node (lf 3825541157) (lf 1022431474152505358) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1044956070567280672) (lf 44535523106831) (lf 44535523106831)) (lf 7449927759) (lf 3359103)) (node (node (lf 132503030849681) (lf 16845946950) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 990900782289698876) (lf 48934106488855) (lf 48934106488855)) (lf 8389566517) (lf 126458199326806)))) (node (node (node (node (lf 1597579) (lf 139654620758136) (lf 1597579) (lf 1597579)) (node (lf 93091568025196665124454420) (lf 7674512144379207122956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 14765572166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130775)) (node (node (lf 1812127763) (lf 9298185932829023305780) (lf 1812127763) (lf 1812127763)) (node (lf 12819325103) (lf 990895281644470286) (lf 12819325103) (lf 12819325103)) (lf 827491) (lf 3244303)) (node (node (lf 4093911061) (lf 9372080998813587701818) (lf 4093911061) (lf 4093911061)) (node (lf 15638012103) (lf 127553416003606) (lf 15638012103) (lf 15638012103)) (lf 909387) (lf 3539291)) (node (node (lf 11745452195) (lf 1022431474957811738) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125265038) (lf 8560081975002093977638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577312605488510992432) (lf 113261777895476))) (node (node (node (lf 10403029131) (lf 138550143057966) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 84671790792716) (lf 1515577) (lf 1515577)) (lf 136904298930329) (lf 136904835801273)) (node (node (lf 98966248267922) (lf 138550948364346) (lf 98966248267922) (lf 98966248267922)) (node (lf 104466222612656) (lf 8559982885914686996500) (lf 104466222612656) (lf 104466222612656)) (lf 9003074083391570215076) (lf 3440941)) (node (node (lf 11476983971) (lf 8855464099248444571744) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 104463939911706) (lf 13893197963) (lf 13893197963)) (lf 1859755) (lf 3342697)) (node (node (lf 1433647) (lf 1022420480512458788) (lf 1433647) (lf 1433647)) (node (lf 114912858316945) (lf 999902483180912688) (lf 114912858316945) (lf 114912858316945)) (lf 958515) (lf 2064508))) (node (node (node (lf 1216014781417381898) (lf 123157382692916) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 11584825526706189451290) (lf 7231970430594467725324) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16913244364) (lf 139104664395965)) (node (node (lf 2214797333) (lf 136354475212896) (lf 2214797333) (lf 2214797333)) (node (lf 11953940561512800755778) (lf 7010609506107596963860) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 62129454243913) (lf 3391803)) (node (node (lf 127005338427555) (lf 1022407284762116108) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301325) (lf 999902482107170848) (lf 121510062301325) (lf 121510062301325)) (lf 16175177957) (lf 3424633)) (node (node (lf 8781505959783715651750) (lf 1044959920468590648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966672) (lf 990910677626060856) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056371) (lf 136353133035596))) (node (node (node (lf 5436088337) (lf 7896125296833490157620) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860085) (lf 14899314700) (lf 68723570860085) (lf 68723570860085)) (lf 123710025212121) (lf 1148555360443678942)) (node (node (lf 7969822190145161576596) (lf 8412634134196832010298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035945575462789314) (lf 999883789738131478) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132506789388489) (lf 3457359)) (node (node (lf 7046897705) (lf 1022405086275698708) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 6789194542823244169252) (lf 114912858300559) (lf 114912858300559)) (lf 7449731119) (lf 3473791)) (node (node (lf 1466419) (lf 16846028880) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 114361826410556) (lf 122610110882003) (lf 122610110882003)) (lf 16980582645) (lf 139652339056726)))) (node (node (node (node (lf 106663500726410) (lf 7527082325669036064814) (lf 106663500726410) (lf 106663500726410)) (node (lf 103915996995749) (lf 8559955859918876213260) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288983) (lf 14765654096) (lf 6510288983) (lf 6510288983)) (lf 1144050661371723990)) (node (node (lf 12013707411) (lf 9298194940028278063156) (lf 12013707411) (lf 12013707411)) (node (lf 139650796044462) (lf 107761669537806) (lf 139650796044462) (lf 139650796044462)) (lf 1859779) (lf 3277079)) (node (node (lf 1279055281267048460) (lf 9298185946023162839116) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14564335817) (lf 990879889286758426) (lf 14564335817) (lf 14564335817)) (lf 614443) (lf 3473761)) (node (node (lf 12550758539) (lf 15234973722) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 101166210285606) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 136351522422836))) (node (node (node (lf 11476787339) (lf 8855364992568851546158) (lf 11476787339) (lf 11476787339)) (node (lf 11511308765289616048152) (lf 7969714092754625363980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1117012018962432152) (lf 9187586568371679461560)) (node (node (lf 1252047977019793426) (lf 136353133035596) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 103366442483872) (lf 7010483405318030360596) (lf 103366442483872) (lf 103366442483872)) (lf 131407277777095) (lf 3260721)) (node (node (lf 1351717) (lf 9371981942711529554020) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1044956070164627482) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9224444023323630321834) (lf 3285391)) (node (node (lf 34637904994319) (lf 15235055652) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573265) (lf 107763951239216) (lf 123709085573265) (lf 123709085573265)) (lf 1666396741098553394) (lf 117660227125306))) (node (node (node (lf 95667176464522) (lf 136351522422836) (lf 95667176464522) (lf 95667176464522)) (node (lf 105016045559963) (lf 7969849200743446724620) (lf 105016045559963) (lf 105016045559963)) (lf 140202833862863) (lf 1139548161054572732)) (node (node (lf 5972959257) (lf 138553766936676) (lf 5972959257) (lf 5972959257)) (node (lf 125358017388738) (lf 103364025614356) (lf 125358017388738) (lf 125358017388738)) (lf 66527500738633) (lf 3309887)) (node (node (lf 126455515512999) (lf 1022425976460066828) (lf 126455515512999) (lf 126455515512999)) (node (lf 130306960629901) (lf 7674737335355692335136) (lf 130306960629901) (lf 130306960629901)) (lf 15906676941) (lf 3219847)) (node (node (lf 8781505959233624260750) (lf 138003474776124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 7674701321951836094524) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 123159127523406))) (node (node (node (lf 11879456911) (lf 9371864822732938641460) (lf 11879456911) (lf 11879456911)) (node (lf 499765) (lf 81373390077966) (lf 499765) (lf 499765)) (lf 123710025179297) (lf 9408965512754617893054)) (node (node (lf 10403070090) (lf 8855364999165921312826) (lf 10403070090) (lf 10403070090)) (node (lf 5436416071) (lf 96767089967126) (lf 5436416071) (lf 5436416071)) (lf 136905372803273) (lf 3375445)) (node (node (lf 15637749927) (lf 1022425976996937748) (lf 15637749927) (lf 15637749927)) (node (lf 131406606508239) (lf 7969822192339821985828) (lf 131406606508239) (lf 131406606508239)) (lf 16175194287) (lf 112161863598126)) (node (node (lf 12148170899) (lf 16846094424) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1044956072446328892) (lf 135804653084887) (lf 135804653084887)) (lf 16980549813) (lf 139653010145376)))) (node (node (node (node (lf 1646737) (lf 112161863598126) (lf 1646737) (lf 1646737)) (node (lf 134702591025301) (lf 999881590043754508) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901657) (lf 14899937368) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466164312)) (node (node (lf 14161207443) (lf 112162668904506) (lf 14161207443) (lf 14161207443)) (node (lf 12819308721) (lf 14899331086) (lf 12819308721) (lf 12819308721)) (lf 107598678076773038304280644) (lf 3490077)) (node (node (lf 15100813465) (lf 9298185947122674466894) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 96767358402586) (lf 5302231115) (lf 5302231115)) (lf 2056429) (lf 3391845)) (node (node (lf 3288637453) (lf 1022431475360464928) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192781) (lf 104464745218086) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587536) (lf 1671244))) (node (node (node (lf 106507) (lf 8855473078959908634670) (lf 106507) (lf 106507)) (node (lf 136901614280873) (lf 6936714439023520940044) (lf 136901614280873) (lf 136901614280873)) (lf 2834458) (lf 2089211)) (node (node (lf 10201784466) (lf 126457662455886) (lf 10201784466) (lf 10201784466)) (node (lf 14161584323) (lf 999887088138846228) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 3473717)) (node (node (lf 125355601207458) (lf 9372026979807314968678) (lf 125355601207458) (lf 125355601207458)) (node (lf 12249124497688531337228) (lf 90170691190816) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7584194637) (lf 3482023)) (node (node (lf 97318524510351) (lf 16845684774) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353741) (lf 990910677089189936) (lf 132506252353741) (lf 132506252353741)) (lf 2007251) (lf 136351925076026))) (node (node (node (lf 1187857) (lf 7600896326860307644468) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 990900779068473356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139653010940118) (lf 210015244697710)) (node (node (lf 12416393367) (lf 138553901154406) (lf 12416393367) (lf 12416393367)) (node (lf 12027664488512367419458) (lf 104463537258516) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 108807751488355205487591464) (lf 3162439)) (node (node (lf 3288670247) (lf 138003474382860) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 999913477223612448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523751535) (lf 3441021)) (node (node (lf 11216124826914795094032) (lf 15235317828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 186922882859028) (lf 8560145037491505184828) (lf 186922882859028) (lf 186922882859028)) (lf 991349) (lf 136353267253326))) (node (node (node (lf 14026940557) (lf 9298122882434240004148) (lf 14026940557) (lf 14026940557)) (node (lf 12685107381) (lf 6493974567954688507918) (lf 12685107381) (lf 12685107381)) (lf 123709890896033) (lf 3383707)) (node (node (lf 102264984453258) (lf 9371909862027747311674) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286981) (lf 103364159832086) (lf 5973286981) (lf 5973286981)) (lf 8855486620552901755048) (lf 3178841)) (node (node (lf 12416589993) (lf 1044959918052671508) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 999902482375606308) (lf 122609439694991) (lf 122609439694991)) (lf 17114718415) (lf 126455514972206)) (node (node (lf 1482805) (lf 2056414) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 14765506622) (lf 122609976631495) (lf 122609976631495)) (lf 8523817079) (lf 138553766936676))))))
set_option maxRecDepth 524288 in
private def p23156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26940b5806d03be08d436386b48ccf170c2dd86350c7e225c333896b0e0e0de44ff470780f2016a333c415108a21042b286050cce1d9c3b587690eba1bdc38385e907ba10f41668323106a0eb441d496b82ae26fc4b581b5139126e64d983b9004e10ac22f82ef0721201631f85cd0b861184176841313c61fb440282dd0fc126ce21789b1878e009a44bc289112e009c07582b4912f0a2404182b490d7149c48b85a5123e21ac14485330a4e225c0e9807918bd225e31f8641115e340c475486b9382149c48b85a509ca13e4483891f047a090c24d8145004e0f0c31f886b1362227444b86051a5126c6135813913620a644d9486b8c8221ac09c89b89a5318fc47588b90aca199c693c321196534962f587458ea21d142db468d8eaa1a32691c7490d49245e48f85c30b76348c48b86349a47348c68e4d1f81d6345e04080269a070a2c41749c1923e149c2d0859f010a16ec2e1863302fe347c0134907923e170c29385bb1a4a241c27685a10b3e340c3194907923e149c694890702fe13e42d0491f8b86149c2dd84f70b3e0c5c31849079a4a343c483491783d6317a483cd291a4a345c29386410b4a241c4ee823d122e09e4432491784de349a483c3930c82241c013823d07720f0c447891f122e0514191854d04d626c4649819f138134ae04180269a53349468b85c30b7618cc27c84f70a4e009c68785a501060ada693c273111d349668b85cf0b8619042dd8d1f09da2774121863513a6039c1138983040a223c13988649a3f170c2dd863101da18ca68bc5bb0b86345c31984f70c6a347c69284251a3934962198d2393f611bc4ff4d218aca181421a4d1f8b76170c68b8635085e347622589fa9a370f0c68cc44713f5116e22d89fe9a2f08f432082869a2b1a143a486f29a2701e40134d1181da009a386c1e5056903ee303843f0e1a1c6c3698771049a144433340f981f6002c07c4d0f83d607a40134d0d8aee074a685c43d0bca14243224caf83f607e46574cc38c7e160466146d58daa1b6c3874d098c7e18442bc867099c7338c33846fd8ea21bf2683c49d171134160768d0382fe3406042802699ff03cc2214cfd8db61b52395c73f0e5533ee17584be99f31d9c366866119ef16cc12447158e2a11b267acc590eb131563208c548caf0a0432b4cf38c0a159432f4cf180ee0162677c2dd096533b601a80f698ab315412f46558aa21952675c041059a0cf2674c32706b1314618a80268caf190432b86590b823142343c6870031339e35286c78e921b1a365c7110d9533962a9859e99c7172412f4ce18abe197a66fc0e904891cd62bb85a48a331cd428c4cdd8ae619ba66dc6130cdd19e633c875a99b30e5c2c84cd7887a3356284864a99a70c8421e4cd18c8206441478262999f064429b47058ed21c12666c01f0046048a665c56b0cc933262b986748e3319e4383843e8cfb19f438c4c898032322411b4c99889a308a21ac54b193110c6218802308691046140844a881710442e3840a998f0cbc1968016998b18142b2866097bb12542bd82eb0c2a131252cca5902262f72661c2950ce133060bb8171095532fe24a849902a5193632687318a321d643b48730997b19f43864cbb996a32e63228cb78eb219fe33f8705188932d6191856b0b56197c659c3cf087932c63ae8706995f0cac1948016995b197c1e7c3cf0e0d32ae00980f69953125c24c8016994f181c32f46e98e7e1ba2652c4450ab21962651c58f19431d6c3ae8738993f178c3224c9d8aae14da64dc4930bea15542554c998c961d6433f87670cbd325e64787668e671ccc28c4c958a321c2c39f8734992710f419d87050ed21b92648c705191f1da43ac4c8d82a215f40aa4c8b846a0064644c6c90d0f1cdc3434c8785760bb2116c17102520502111c2230b8208b204bc099012e175a642c1f304bd2d762e485d508112d661f783f70bad2d5e5ab8b5905ee2d725abc2f906062d5a25ec495097a14da641c129027d0df6097819885830b041be82f105de0dc415d835886fb0c24185835885830df41604c818af631fe1938536815702540554c7d82d608c263dc09518f3039405543ff88060ffc2eb4c77861e009a63acb6d0b162d82353c7570d4d31ce0b8812902a931c60b9815698df001400c82df0d021b7e3aa86de98db18fc3058c6298d70eec013424b98ce110412587050b5e31a633f87590c99319e3698c658cfa1c3421f4c638b020a4c338467b827209dc33d4c618c7a15542fa865498bf0904121802698bb1d143a886d0986b024c058467b859a17a4020848f09461c8433d86af0dce30d428b833c98b7006c2194c598ed21b3262bc3e706d11c4e389846a879f19e43b543c98792007c1e74c558b821952367c6cf0da619e433e876b0e1a197c2878440986b153461a4c53814e0f82628c52304bd313e2ac8448989b07cc1154c4b8e0a0b3433f86f707b9312624984a8988f1a543a4868e988b0c8c21e4c4384e206241264c41847a089a61fc3130c611c4e27e8712987b18f432b4c3b8bce152c13c864698731dac3ae86ce986f092c2d98662986b01040d54c3383e20922618c63d0ca930be18a8502985b1c14383867f0cf21d643b586451857141c32f46f18d1a1d5437847338eba1cca614c2bb061217c416a44fd8ed21d9a160c2c105e513ee27d802509f9) (q (ReplayFast.packedGroup 6 0x36c65b08b5b06ce2a0a6d7c17702a1358e2a18d629b5b17946b74dab8aaa17d43294da99a6e0e2a6d3cb6316b60f9c57a44a989e612a26d2c22f0449361e2aa8d869a970b346a54da3806a015a6d0c5ef1a9e0c6c31a4d9f8cf21d32326c31f0c99367604d80df017d366e1db848a9b33004c1764d978242317a6cac18309fd1c563ab87149b27074c0ea818f02a936460c8825e9b1f00d402e4d8d812e02ba35cc6890d72077a685c5451a15352e6a58cd28ea31d446134d8b9922191a6c4c0b90d261a026c3c5f5189135063078021085618e46a086349b0b15643294d83806a01626c0c47d0c7135fe1d58327070d35f6305866e83c7078c0f080269af7160466d4d79852635de2c086749aeb127c6b9c3dd0df61c926b8c4490ca535be2a486449adb184c6314d61831635826b5c28118c135a627d84cb184d359e2ed8d658a92334c6b1cc910c89358613a86471abf33d41264d5d8ab230c26adc57f19b5356604181229aaf0fd421c4d558cfa11aa6a9c57f08ae19ba326c18b04ea19326a8c46d0512046c15a4d4f8bde18ca6a6c18109fd352e1ee8d498df21c226a3c2ed1a8b004c05f4d43881610241eb80be9a8317c427f4d0b859a127a677c41b0c3d338e0bc813c991706042814a318c1625ae2bf866e8ed301dc02d475d8ed61d5e33c8cb11a151d560c38518871314a41c4475197aa187460f474f85760bba3a4c3210a311d1e20c861e8e830c8467f44a9892612a239fc60919dd1cf631f8ce28e6f171c5184727821e25aa38fc60f1915127e247849e8967124425944b5892212d238dc75d0e3d1a2e3b4868a8dc31da439346ad8e6e1ab235bc7370d6d1a4639b86908db71cdc37046ab8e921aaa34ac7490d291a8636d86a08df71c6c37d46eb8e361baa34fc71b0d3d146639f85188e5f1cfc39e472d8ea21d3a35ec7510d791be63a886f88e431d4439046d98db21cba37ac6d90de91b8e36c86e28e231c4439646d78e221b5a35cc7110d711b763ab86dc8d531d5435445b78e8e16da345c7410b6d006634580188d131a2400c46838d060062340c6810031128624784a08947123c251467b8a9a19ea4ffc63f13fd1c0631f870098d30eb46344c338aa630ca00ac63d0029332631f8cc88cab18f432a4cdd8c7e337266dc63f19b534fe03e80449983124c6604ca58c7a3292642c6411909320e0b88c829a7b00bc0224c638c7e318a339c63f0ce519c631f86708ceb18fc33a466f8c7e19ba33bc63f0ced099e3208266826b126409a42c5892e0b12262c495098912ae24984aa895b124c25644c3892a130a260c495098112fe24a84be84bf190412f42618c820982131c64104c509963208264895f124c257465b8c7a196a32cc63d0cb1194e31e86528b97153c2e5419d834206745214d3b852203e269cc269056d34de02b80371a6b00e429b4d338c3e1d6e3a6875d0eb61912698cbc7178218745d54d2f85de125c16185d69a5b0f541eb80169a472d445f7846917e90dbe03c836f1a4534a62de85c50c61348e01c805899f717c42768630834f151c09c81a6973f183c2ba849509ca33ea54aca95036a2e7a254c5f1187e12a268dcb1f0206291a68ccacd02022c8a68bc60f081a16fc31a463b8816103416182ec8c7318e42dc863a9a2b1234420c42d108133e6080810d1455323e07080df0c69322e215840e98d315d4193838c98bb10ac2054c338aea0eb42d24b118aea0ee42d246cd8ed21b34079824e8e3b13f438e4a318b7e0fcc31a4a258bc6150c32346ed892a1bb24ffc60b0e0127de3058cc28d631cfc35849ef97022b5c1038bca93cf041c4c349e38aea0ed41c749e1831630ca376c4e50c1a1bb24e6cac1138728f40838b18938315d41da85a4937f13942b885a09373191c4d9cc8f19f11bbe39f86ee934b25ac5188107162125ae080810d14491c8e1248c690d99082e10586bf8e461cfc35f46af8e421d44357491f8a561692483cc5d0b6d1d9e229848a8e5305744de47018ae619c2376c57109811a162bb81e50b41172e24985ca8ccf1ca43a886ec8b9717c427684a88b871cfc391445b8e921a1400c43a79a2a006200ac45b0b76170c48f89c109f2149c3b385a5120e199c41a84e5098e126c2e785cb0a66161430c89ef135201bc1d3862f03d6009c21580e7002a279c17b896b03ca05143808c71026925ae2f18543091e08a4113813704d2128448bc64710d71c843a8875e802b01bc17780150576278417e81e50e03274c06a8153137e058464543a793de16ec2e18835135201bc30c863513ee0c0c06b8469074e1bcc3a4870108420f9443582ef00260aec4f083db1306225e07280ac90d70f9431f85310a4e279c1f3898513fe037c01380770716119222dc3650ece149c2d2891f0c7e170c2dd81eb1a1e317c31a842b085e116a41acd1f106a18d237fc6ff0d271d543494841885e009a41ac0e91a2d1d0e3ae87430b6d1d9e4e0891f106a170c2dd876718be18d241dcd230d291d9e3b38835878e346a3b3c4f9136634641d68766900b022c05b47678c7e009c215845a8d6b06bc0ef46679382139427c8907123e149c48b85a510d6170c2dd86350a4e14cc31f89b30a62199c35a81d102aa005400889b9100a1b1e07080be8d6b06bc2e185bb0c6a26cc31f85850c3201e401380c5085603ac22f89cd1386) (ReplayFast.packedGroup 6 0x1a7e34f86d29e570254058489989922262794c0610d0d3c9e346804c8283124c24c8140925f132c266892e9e4b316435d4f238016011a790c0c9016d3c7e00580ae9e3b17142e88495092e103c206837105d927d650089f50c3a274278dc24f0a2e110a78cc9df07b627d278bc0f3087d3c56249849705a91c4638886889e27125424b83f505dd3c464fa89ed08d2269a169c34906220b4a787c0e501653c36188807f06960f4a785c95d021a25f2784c155039d3a3603f8e8c8d4b116c352414182f60502654c095005e32a2783c493092a008c01084fe9e0b0c642ce8f03810a0f4232dc5f50cb53c062af85ff0cc13bfe28d852303a53bf618684369df70aec16a4ef9813a02fa352c6a502393bde0ba81549deb024c06d80c09de704a409e4ef183f2065412f4daf898a36bc25f4ed5895e05f46244eb78bba3ada5d7c60b1da92dfe5298b7f033e2eba485c08312153bbe03a8da29ddb0a446644eeb8b4e0aac31c4ee998be009c27c86389bb30c9c1d68dd88e2b107438a4ee78ae63b52772c5511c470a0c71147578c0e1d5a701ce0319a5370e6e1865e8b53343c2d3c5a90a36169a771c553077e167a39fc4910e7d3b862f786549dbf0bac7168ed90826131436381770022054276ec2db07260e1a370c6e10eb13b6e3b0872f0b193b66175861508113b5e269861e990312546404ed5852219c2769c2891bad3b4627085710b3d3b3e2b98cda9d9b170c3854ecb8dd61c9261fc2d9062a30fa764c17d02893b1e6228cbd0ec6192a762c22f082a18d2761c28518793b0619083369d7f156470e4ce9875633a26d2c76f0eda170c39684a10c4204dc6d24ebd8b92089275dc53d0c953ae6134864a912f07cc626889704491c6e38d87389d6f134c24f4eb58a7a1912759c5e704de191a758c53d0bce1912757c5e50c893ab627c80269cc718ac31385d6817b004400580bd1cc53aae04b8e9e813b027c04e85d69d5300b403980449d4f15f40e74ea5802237921b1c51b0a520d721adc3630a420d6a751c357068e14da750c1f9032a099274fc0e3015931fe16a82d10aae31fa74ec5230a6a0d7a74dc31907a63a662cb85930a6d3a5e2a785009d2b11ec2d2469b8bf212ba1c7c6e30d350e261c4838e9d2711a460f4e91810a0f4a747c01b08713a361a783d29d1701fc1e84007816a001c0a44e898a3614a41af4e8781d610e2742c58b184d0b3e26482ce9d07026c3634e819cb602b421d85f3012d328e29e8ca2868717dc32d425986860d4429b40fd814200bc12c80fc9cff129c16a4e7d8142175a73dc17102a139e604a80ac9cef18bc1224e75805e011a739c03b01ed014601480509ce300b403980589cdf198461ccc390491328e65186449c9b331c7264e6d82f604fa05cc0c91cca023c3478695016d002634380190d2e1b8c05c800905bd39ae301841b07d139a628386609ccf21ac24f4b4380ca018c5a14e658056013a53fc06f00ce29fa0a5c15f029527ae18189ea9cc734b42064e618b921754206474f86121d3a72fc72d0ed9397616a83589ac303cc6b04e5b81ce02ca72cc0eb0866007c09141198082046272bc1fb04c9395664b86489ca701ec0254e5181ba030a727c07500b539362bd85369c9700bc07b4e4980e6012a723c5f7050607cc6188e458a460992661c2950322330c2e482669c87176c3244e4184fa389271fc26104c6172429586709c37151470d43d98322099a161c2c307b138f6190833c8d3b1c1434e4e3b8bfe198a71cc0a307b2003c07b4e378a1e10f271ac7710ec6199433185070b561912719c52b04cd084613481370421371620a8dc49c63029c08b4e2f803602b2716c57b0c2a0bac25f4e2b86361412714c1390bd61282128c6630a2216cc12849e184de2782713cccb11ed38962f286489c4717dc6184df185220a046f78df1186138862f786349c3f02040914e1d8bee0a146184e1b859a128a70cc2590bad385e66385369c0f10947034e15864e37662bd8dd89c27155c708c5f91891130e2f884c29c1f144c21e4e0d81f22cea705c60b0ce520fe2b6883e81f703cc07d4e098c1a38026fdc28f1bf5381e3078e00906f15b441b4e058c163802701c5491b1538062f9823d0c6937fe2958dd68eab15bc3aa4dfd832e098a6fdc1911bad1a2e34587589bf30094010843a9adf176c6b74c418be631026fbc0e10185242e03d835c913737dc44d826d121537de13d827510cd37d60ba81569be7007401081229be3146c291873c9bdf16e42e086710a56097a6f6c0e9024600741224deb80360f4a6f4c1f3044d379e12b80f89bcb037405f4d658bca35926f1cc9119a537862c18536874f07cc2eb42038df21cb43a283e10406188a1d2c3a7074937362ff8dcc993f150c64f4ddf806e01726eec0310089376e0748026898718342614dd985d60e1a6ebc27f190937562eb8dd3857e0b426e8c6110af219ba6e7c28f1b2137362ed87569b8f17b43a24c2d8bca1d5e3ab8c2d087a1dac6e34dcb847a18ca6e4c4fd087a371e287865e9b8b131c3184dbf898e0b6c25f44c389c612fc261851b0afa33046df81509b87325c3234dc1825a04f237dc6fb0ec536fe09484aa9b7b35bc1ca8d559aaa1d8a6ddc5dd0832352a6dcc4451b0936de2bc8611061a0c6c25f4db58e8a1c2421e4d638bc6358a6d9c5431975))) (q (ReplayFast.packedGroup 6 0xf32821c5830719410630684bea07f03441f0464d8a9215bc326503d8ade146281dc0f3203140e608083e08d5b05243568696a02f157480b44b58aba133430084b4a06f360c0e95035899a18043104ecb812e02c23a9c7530e561cfa36acecb1c79093607987410daa09323a3c5df0e8d40ce28b824e9e370b3475b4c598e0a316478d50318b060e1a3a3c6030e8d40be011902d8042141234ed0150d3a045a815c6d70d3140a675b871b8e361632813c41907c1250e2bf8942a0430c848104943864e250a812c32706bd03fe73e80fea0230b3480850238b6a14620d4c0410a9a06a2810cc952029407e5688a51021a2d3280ec1131699406e0728e78a0330c8c2214cd98ac2336280bc4cd0b1d250e1d5838c927b06441314939928624e4265893c87b3134c4a04345868a0d5429b4295852a0f62251c5e9059a128c80ac3210885404e7a48046a02314ec2698eb70e36163a251cecd0945403e03e804aa01b146c294835899d31564674500b8ac6163a804c4e30c1a1302168ce471fe20b42655c00f1955401e00980b0a00b3d2469f500380321bd41d150018be2138c26184ab095a0c2415d855705a13ffe07380ae85d30ba400b4ffd804a10da7fdc07f1a7936a6295852f0a6a36a209ac57d029e04d476484c09ff339f407b4cf1839e33c40eb4ff783f23f941334ff58a0612aa7f9ced50a0631227f8ce47004a0c5409e84aa985f12ac61784ae9c8f12bc76a813c996732cc65348978bee391c7f288969cdb29545958c4d805e012244bc1f3112e02546268e6d044d225e0f98897027e00840bd80ad044d3af62dc8ebc9fdf06446424d7b88aa35ea7f6c5430bc61282635c3c118d53fae7f28ea09fd3154438085b918613f9e30586709fcb003400880f69d67196461e851b1d5b16e43384a3f808209dc51f49b1878a26c24f0ceb319ea2782726c4f71d590be624a8e4c80130be4004421581ca0852649c32119253f662ab8fd89fc7006c73c4fe18bca0f726e1c5ff1b85352e2f48d4a9a83008c6a04d5b80ce356a7efc313086d3f0e1878fc29eaf03ac7ab4e77830639da75bc53b1d6d1cfe2b3873e9da3153c768405180c20142793c179027d2d0e0338b4294ff01c453f4805818e2012359c06503be3c9c3594fc980e63f2277dc3091df53f761898f14802b147c00a4c878612321a7edc60b19b93f662708ed1069231227ebc3cf0cc13f561a785a49fa70c6c21d4d1182fe34427c9c2d11f260b527e8c30300e21a027e7c07f00953f3618b84369f970c2c1b882f09f9300b4738858300ad00261f380089f8f033422d4e11827a384409f4fc58be212aa0e5c193039634d27e1c4bb05d93f0603c83791b053efe2c1838a9f7b3dfc0564fbb80fa34f27dcc0771b451bc637883a29f6f01fc1a78e74807700f401d85369f6b02140c0859d03d93ece04183d29f630fd422e4e7b825239ea7d7c575064e3eb62a985369d8315247604d2b81ba34aa7d5c6130e010e9e32083a69f53154c1938c691f4f06b47d2c0771a6d0c7e18f83369f4717bc6dc47378b7e171c31a44098816183c39b84089f430c2c1764f838c7e160433785c50a6d3a3e732808f1f05075600f8e8e839b075429581cc9f3f115422b87d48cb7155432d473d8b020a4c0c881d305521cf2620c1f304fe31026f7c2911bdd3e7603a8d829a1b07946864f9b80f634f26e1c5db1b853e66022835a9f2f1a1c3818420857b0b447b782bd070d3e567b180b49cfb028c73e4f938aae12aa7c8c2fd0d0d24be49788da8c5318a431680969f1f11cc07c829108bd3ce603f8f389f1b0de403c80589f17081c11b4f8988fa3e1e075843a9f0b0c6c7c04f83988e02d27c0c0eb03893dfe00580449cef03b473b483b907604727bec31505a93dee18782ee9ef30d4c0234f7781da18bc7bac31b086d3dce03d80469ee301ec0224f6f85760c241684f6d862610ca7b5c5811a123bdc0e74f6985ee0b7a7b3c183004d3d96065816f016a08d47b1c6cb0d313d8629083909ebf00a4030804e9ebb13b42a785a099cf339c11a4f5b988e39927acc57f0ce93d5e18b848108713d5604a815c9ea7025c0564f518036007c21d421f8306140210ac0af042a087c2eb4f4f8af613027a6c21b18f13d2e10d8c7a9e9300c401985369cff0c5473f4ef3837201320b8c1711de5356e1b3804e838b01ec01341bf88b2356a0d6c1bf038a14da0d2c1a50a1606b27a3c4730245316e34486cb0461027e200809f0181057607380ac8277007c62d412582ba049409d4f45830605ec2554f438706360a352c06d0d49281e015804c8e4f1c9c5038105141525564aa8111020a252a05cc06301713d064c88469131d259e0318966936b25bc06989a09357031c04580b492331cbc385488d89922462444c493092a222444684cd11151ca64d5872913693cfe06b80cf12f5262e039802d00ad25564c5810312a93cf6343861d0d9208da44cc0e70875036e18982d48127036c04980ac912b226444a4f3b80f200b479cc34f008d26ae0b48163135525d64ba810f020a25b24bac9750202262a79bc06900de256279ac35305ad271610e8955021a25d210ec10f1389050610e81409e673c8c05649c58222251a4ddc9bb138a057c4de49bb82da058c4dd4f13861a3c4a798c97b08d225e2797c99f0202263a796c0e30165) (q (ReplayFast.packedGroup 6 0x134c2b181dd194536b620c82cd1b5a1bec7f051098a8a441e02086d489b31364118486b90d636b2882c575070d136626c81671fd9440e29b8ddd06b937263828dc8a0eb31141e79074a20310743d250ff8a8e1d52771c5711dc520c62b5856d106143f62fb87af1b9a17ca72fc5ff210e397c76b50fb992e199287cc41707c143de85383bf0aa617e42de85bb0aea3ebc61981eb1b523bec8029056a1eb113c241419b8a2e066a67bc6650cc6144467b4d8b898a1402527c18b120d137e6c58c44849709d412543e3859a0f8a19ec2cd149d0cde1908545059a123c70d8cd31a961c2c38485c30dd2146437c8d0b067a0cdc2b283e302d20c1403580d309bd43ce2648802a1e3181c61650ef8abe19922f9c5f30f5943b604283cc922f245c68550a1891e241c3b08c9ea0e707b415a4f698b72318a76fc54b197126ce29e8eae8d2b15ec76f45698ada062c1458275136641ca0a3c5690c02124429e84cd096a1b843228ca30d2a051c20f87610ebe06c4395872f120e146439684b30b1a0c947b490a09feb3fd475750eb8bf21e9a33bc2911bae14ac33b50e984fe09826cfc70507c2040421f4d339b3e36b2370c6010a7a133469944b58a7a12d437086449faf3f5c21f50e783ba1e1249dc4cd099224ea766c30f1b3112a62f884a88e2313b42d3419b83360cf2254c5730c1612a226fc71109bd188631090868e270e7c3894e1b99a63b3470d4f67870e341618682ee8953153c2768f5d19f612a42cf8d050c65324e0d08a6c91470c647b348a1864232ca372c54d0082324a32fc5ff0cbd19fe33f86e48d571aac450475b82e604bc0dd81508d5738b445146958bbe14f43ad8746800f1a543558006a1cb00a402650e3818602fc307809ca1c317bc3294bb797822b241ed8bb696ab2d545b183db1581437e07180aaa1bb07ec13350db801e003416846d59a160b3436a50d9809231340cb8264a103002c00d80ae841709dc1054dbd883636f26f0c1911bc11d162a987449f3f124c84047e59f3e1f9280ec10d20393fde0ca8ff69c3717a470d50578aa6415a685c5e91a1538a62a38e289b4b154470e45dd8bba3692101c5e10405435e26384cb097e24fa86ac01d0a09082e2a38e290272082a869c5530b414346623804c863f151418f50cf88aa336a866c5b919b9432e33986750b72146c6184ead8aa615cc1df8ca51b72169414d8eaca1930efc1af835b1d120ca47be8ee2a18f30cc22e4745877e169228ac7090e1e1d1467e8515049d3ff60768ffd048943160978158a18705e415b50c18bee36e285fc4950ae240142d143438ab20d0a761c5f71d850c7e166831ea17b006c1e54343850a0d0a18fc395063d42ee2b0839b0b1942e62aa8e1c8da31b441274ecf88aa3b3a857c615215d42de2ba838aa16b0e6c2c84e698abe16323a5c74d0e9619e427e8e689c2f15d470b439d873a0da2859c52906c13b5e2ee8ed6a163114c24150a7877e429a857c2eb082542462ba9090a15b154434250aba1520ada40dc26d103542a600e801b0489429e2a9869ea14b121c7e68488a147042c51e50a18b1e16347e8861ea13f0efc2d3509d877e1222527c041149d41ee193907aa1370a142fb8e1d189e30f284cc0a504450836053826d0419425e2ba8fa8a053134c81450278bbe409a84ac01b03d91a2e247868b193d0b1617382c4a12703a40914f698dbe3da2848c3ad19c9423e342908d839a05dc6c94e0f86320f2a67ac75f0eb21d143828e0e84930624139907319ea0922711c283190a148c71150678ad6419c330508b82ee055a844c4cd0965421e2ff8ce0994f10fc1e78ca6a10b157c653508383ca30ca834c65f0eda41a43b5502384e206242a09022a103125427d8a008d5f14ec0ee8e29034f1abc0d3507f9e1e3cb4158507d814e07c435fc1391c521afc107507b8aea0eb48258efb06b13c960f881890272093c792820e8e6b0e4c34fc1e50e69045e34f811695cb04045724e6f851615b40c58e6ea0f300ec07a462189a614ec2ff85df0ede1db483c85c30e5a080625082010c4135261f08d49087941e624785ff0bbe1d143b650778a6a074a81ec5510cb140667d2838a992b325480c4907864640f22dbc6710ce615fc22e4513814e177c0f880f304da16dc22185170a26241c1274e699cd2191283ac56b0cbd357e29e8cb8925b357c324461b89a624b22dbc1f10bbe1c243878cbd0df21af467e83e1041a093c30d85150b6d36fe30184190dfa1cb41f48dbf0e8d41ce1398e249feb324421f4ff1827a3fc47fa507180ea0162837cbf517fa18745e5506d9f9e403c2d24daf85d618542bd8dae995b32b4669465b8892196a270c4e11c5941ae5748c1d07b6302a834c7451962383a825c3ad20964162833c3cf1889370e2af8dc29cab3954330506597ea2f941ed8ad6a0c70c4c21d5061861e102a7d4cfa91865417e2fa84aea0bb2da4574810d14d9416e12d8536a0b3154c1d690248fcb1f5c22c87e4a0af0eb482ac32706b90b6618882d881ff00ec07f4a238226288a829c2e91b5d41463858c44a05b3f4c18d902c9e370c4c16c47178e5e1c5a6b9c5f512331554257453f8a7e24646694cd98bbe0b346b98f1a9233246466c504f8df20f72826c4910ace0c8c28c504b9d520e2a824cf490091411e1838f96a047408c12750458046) (ReplayFast.packedGroup 6 0x40c4b990ff13111b667a0910b0b8a16f431b889513be27e416989eb22421b644bd8f150046250673c810313211b66885806913be18740818111119e0b4c24984971e2a0b5c0118333088a263c26ec493092a006437a86d907520e8c2c4912309ba25042f48cb8a2473b1c49d498f92f239e44c75121821a442a7a0d10b13be27e41698f41021a3cc2888d11113bd3d0688589df13f20b4c78a80231cf2040c7a0511f830631424e5c993020225f24b3c993020a275235fc5eb0d7d225606b80d51395224e037896691131254444889520a2134c449511d86660b5a88dc271108d446623989fc912b125444a8888a22f27d446750298a7640a2359c0290d65445624984950b3a3532889c493092e3cd26cfc9f511c628065008d9f13d9443e2e28525221d44462498efaa21f0a743384f918a4a124c28e849509f63e442d2510ba21627f2886c0eb0245442e4ef89a71e2a007c0118f4713f1440e03d8122a1ff025478a90fd804602b287bc1b70d6543ae0738317087143a628e85bd0ca5435e03f834f009532fe8808420838305cc0e08cbea17f1d3430f50a181a2059c1038230a13300b469f507b83ae41040e950518996132447150438b1e328426b49f38a4a14bc249849513e6073c0f284fb1ac7171424984950b7a358c3195041892a12640b9815493e7125424c817702a9243e13d826d121d27ae4f58307060a27a24f5c9eb13e50b4e249849705a540fe24a84991ded3c6610d8f0e922f17a448b48358306171424984950b7a365441a8f18a0330c6c7c849e793ce3fb6086810312d92f8e0798be29fab060c6724f91830217ca78cc5250a3a169248bc543122d260678c89809ec305dc0a949e793ce25ba771c5c50b7a18d2757c9b7138e067c4b14e6b936e274410389809caf124c24a8dfd803e007427f4d9f8b16271a6c2c49309323c9a6b1c635063635326a9c31b09fd344e7a88cef862e0f42357c1870d5d339618c85f2992b11543394a7795be2b240db8a76987317fc83a4be38922159c64a49b9862e344a498cb69183a11a460b4927924e29b215ec315057924ae8808622924f2da4086810315d239e459c49238a363d82370c5db0dc1241e60c8c1106ce2a7a470ca631662041c570486b8ad6197a422c5ef1b09210e1868317070d208e2729040902305d40a84731835a34da391c3e716191c560f990e88e1b0d3429b46f397c62b441ed8bf089b309cc0c4828b0ada1362345c17f03d919de0868a4c8c4b015c6d18dfc8bef0c9c821411783e2029c08b824e8a130a4c386433f891e150c3988a2486730cfc28483388be71254249850089b326e426c85af1871136633085ab1371135e29e8646893f09cc2a581890da61d8c07986470b5e093a20fc17519bd0fae0c1824487bb05f409f438f83f2065413342c99fca050a0c2c0b11e56395a0a3ce2d0f4502362ec90eb0be6051c3018419030a150c64f868b0ec21d7c3ac85c30df21bf43968705093e0f741f086230c3e3114164808d01a2132c170c3e907d60b841c780b4828f43ac2f981470f4a061464f875f0bb213620c2c5f70f5d051e2fb87af030a1e8c22a8dd10b72354c767841f0be643ac2ec85430f56135c0c58147214222fa26bc5f3083e1e8c0c28ecf0b72115433b8dd10f5617640a388a8883f107c411818521d606fc3128c9f0eb21c1426b4625830a17dc2dc8c63105d135e6228820893f0b2c26b849e89bf15cc67244d9883a1be464f87151b3e1d6225fc2750e45107e7b4818483cf180c6774185a1fa442c8758c9f030a079c3ac87051c6e32dc2f984bf0ebe1cb437c87610e5e170c87581ff0bb2107c2a1858f0b1a01c47f68165093e0b2c421845b0de60e8c20e84d90c49107e20f903f0c4913662a1858f0b1a01c47f68165093e3e4436484d883cf43f44724185a21a21ac26f85350aa612fc87585f70bb2079c2fc83bf030a2044163835912460d720c2d0fd0bee061449348118a86399c64f45f988c216ee2258c2283cf137c29a852b03ce0eb42a985f90b7a16ec47085a51df640620f3c5530bf217dc83d90a70895061687585470aa60efc29585a50a6a061482883bf0aa612fc87e90eb091e17dc2ec85c3120e127c42282c703ce358a26fd0fd0b7a16ec7d787e321d6137c65b8c9e89bf17dc87e85bd0b763ebc4938c450e160c8c2ec90eb0be612fc26f8811091e429c87f88449023204488085431d5e1d843af85c30df21cb47f68625026e08bc84c83e089bf137c88648c584fe03e226fd0eb21fa150c2de85bb1f5e09a42ec84df118924961a0859e924714ac2a980311a7e3f52470c5bd0b763ebc82b8c33006234fa435d0eb0a8612fc87e85d9117609f448b484390d6342a25fd10d097e35943cf47558b3e168404283ca897f43ac88685430be6132c26984c721fa123c2dc8843097e236c4988c9f0ec21d7c3ac86fd0e0a31143aa892521ae38b416d8e6b125512fe87585f3099643f447085f90b72131c2b884bf1df643ac886854321fa16ec75787590e0a311485f88c49087131c4918ee3108532561918c94908743f42f990eb09a623923aac57b0afa249442183230ea9358e2de85bb220524fe7a480449247443487585f3099643f46b1893f188a248a49fd0eb0be6132c87e84d321ee24fa85fc553075a42fc82b510da1fa442e2fb88ea9fc3)))) (q (q (ReplayFast.packedGroup 6 0x32bc1948faf1fb2175c09a801707ae24723adc7711c76331445490ef1996198c30388ab0eab22b4355c4e50d551bb630684e5137e0a946a744bd8afa208c27286ed13be26fc84887550eb612f2288c2510ee238ec7628e3b21de332c33186650b56181c2838ff5066e22bc270c8ab1dc222b219bc56d0a22119c320844b105a06443d58ee10aa223044658c8109c222dc19b88d4905b20ac770882c9d8b1dc466284671d8a19942af88db1dc2112a762c77111bb331446e42518ee21b4c12887710cc91bde37b86bb0bda029c1068ec507c1323e6748efb191d3de61408ca4925b03cc4964f478c7a15c42a885369e8315442d24c47988e3d7a38bc31907a511ae23587170b19319e0798c67049d3cde0ee900a9c5f0124025800b1c5d3cd614889fe9bff0a446ff8bae94c3182c31a4a219442299c1f38a609e63153471e4d9b80fa07b26cbc0971ffd13ce2f884250c1e18c431a84f309ea090c6cd8d9718ed366e30784251a85365e6cb8d9a9a73076469c4c7d819602d47b18c7c9e4b190407c4f1f87ba18e278eca55033e2e0278ac82d051622b2198c03d0661340618b8d00816b032c05a424b81e6092a44bd0b9112d0b7e07582de9daf176c7f0419b8a16066a2f5c6071fad082e2f5820a8d7f151c35f418f8aea063a6d4c5331b513ade2e688929bc319046f041a78312069a740c0dd02451b5606e8f4687c717a41f145458a8a1b5225ac5db096908362f6820c89471514251463785ea18da64ac61319290b161ea82c499d311146744e6f80c243926f4c08d1bd10e9e04683a6844b0234112422b811a08aa113c08d044d17ee04685fa8bbb02342ee4897850a225a6edc03b01ed372e2a990c8831f0c9c8254135831e04d26d4c5231b5131fe78a8c7e8d2b185434a439d8ac20e72106c1f10419002606680089a3f0c6c0c08d1e8d4b05ac3524d8382f20aba6afc27710c924b613a892c8e3b421c38e8eb69a67146c290838a9a4b16e42df840e8c47035c06a8622991f0eac6bf83891f923a2224bd091075a0c9c2ba8497092a08747bd82c707163aa482b4c69a12230cc0c083ad0aea0c9c63483871f5201dc1878c770b7a17442e285f30856323c2064d1181ce2264688860f086534460738e8099d70e141bf8536845302341144cd580ea048a06fd101119e105c3f540c381be02fc06184070139333e3b483851f4932e61b7805b00b20f441e580370aee3eb2408c811056d0b7e6668438800b1a4436d804f000a0b7a646c0610d012e7605a902b05192b2e2a680f303124082333c01f003a140a259c6030ac20b7426684b30cce0da2549c5c70c621cdc0c18dda9127039c44942358c06106c76b40bb846a3d8c05d4a8b836e06d45ce4a8595162a140d98a92956b173c6578cce954f2b5c0868a54816f033405b4a438bde131c26486310c1a22a23b2c6d319fa32f43b28cd5088528fe0138d11030218ca505c57d201205c480049eb8a9e13b47e249df8aa615c41de84e70b3d273e729900f0565271e1fa84328d5f2ec452381a316e919fe26986ae863f19fc18f49bd8a76134c88349bb8aa215cc2d049ad820e2c7a4cac1a1148524960f88e6e8eab24943aa498f814e409a411c571104526362f28e02929f17a44a749898bd2151c83e497f811a372a4bdc55f0b1d25de2a890e092e7153467549718bfe144a4a7c0a7129d25b602080a7142525a60e98c8d039922862af88a092cb0bac28049618a9e12ba4a4c94906c125662478d2492af04e451f4953957628dc0838b148cdf11bc33749518bca357a4a7c27701e63c924a4c32707a125165058ab502062a9a4a0c0d51595069e714826b034d1d1e6998746912b00740108f1f0089224e72d808d1ea51b662e285d1081e0c2c78e44b181c6048a1d1c0e31e8d07061d18d850db201a41d18063128a07044a8894f043a3cdc3568961093a1ca44ab84b1092612543fc46d980c61b644b4472986ea125424b8fa08db342641d146ad8632445231bc2b905bd137635680b4874701b44e3421d93be3f744ef8493092e3df410e42d7892612644dd8f270e510b4e62389aa843b0b4c0ad821d0926126409f903f0e510b4e10e89df13f2442c249849705a60b5c79a80e51282256a16bc2d313be27e4249849712f60b5c1a9912112b50b4e1d189df0926125c26e82d713be27e4169910b08d20d4c086895889bb442c1d18469043a277c4fc82d30926125c7988f3501ca263c08189588747277c2498497223a277c4fc82d3221618dc4fc89df05a627ac10e84dd22220e8c88580d70db2224c4b180190dea040c44a89772036263244ac2d3112a039473c8996912b0d944bc896d07520d9c2c5896512e201dc6c14893a226277a36cc9f913be124c24b91211e6a258a1d1d10b01ae277c1698493092e3c5416b802306a63cdc00c86f507462564081810d131d18de02f88931e6e00b47bc44dd89ba25cc4b044dd93be444c4fc421d93be27e4249849712fe1b6410e8f3512c108764ef89f912fe1b642e285bd0c6e442c44a82d313d6124c24b82d71df60ccc1a9895b12b2254c30e846900de233c22289490126087426e494992ae256c4a483e71f2d25fe249849902b625fc0b78169027e26b24bfc15b092a12644e7816102aa26f236cc6d912e7442c4ef810d020625fc87f89948db3442c4ef86d9021a) (q (ReplayFast.packedGroup 6 0xa7c14780871022130421f8cbd0ee2331442988d30cf622d239ac5ef0cee31841058d5d01e20614107845301f21b3c39a855f0f551cd62f5884d116619ec463420983de0edc520820914290ede0898111157d0ec61db83b1004d1c66307840b10d218c41758d948cef17bc6ae8c4d04160f7463d81850cee1bb652c8adc8cef17bc6ae88bf189a082c1ee8c7b0542122c1c981ef04ee1b94424460d8c1a28cc5a58113156d183633b810f0dd914367498c1887bb083c2f786350c1a17f42e480f1030a03e43678dcf0a1a3f5a105c23d0bde30c428e8c61187a083c31e820b0e6a089c38c8e090c720f740be84ff002243f239ac5c903ea0f746a747198416057444980e70022183c09f8823004a11f4219420b847a3af411188931c0106162f78c310a3a18f44568185047a3af411188930c6907be5298ad3021a2d3a0d1c2cd0e161c2437486f91c7a044c1f14185851217bc6ae89cf187a22fc0c28a5520fe2b5c0868b5108e62fea0c2c289117e17bc61e88ad1aba273c630820f030a068c0f7847d084a11bc1588f7711ce309a0f7c5ef1aba318461885230512083c4e788ad04e206140d188dd04be17240f786350c6208bc263820b221221ca0d1c277111506162f78c311aba318439a88bf187a0a2413888ad139e148c38c8d5f04be06142e48c3f108e18d415588d90346044459f48d994ba299c1ed8a18908f11f42378847147a22c60878a18908f068c5c44719851217bc6ae89cf115a22fc618873504e223cc0ec85390a46211c367826312f603c438c8738908f1cd42f7820f1862146c29c8289115a07647f388b111b2211a479c5ef187a0a24618852318c2357426388e70c62290c2e4825e91cf3c6c2378d0714ba068c5c148df82aa075a46ec86712ae23c246cc1391c522e0439085070e7625ea466c01f004a07b239ac289055e090c39a80ab11860acc2f78c310a46147461e863d21c603e412f81fb117e11cc07b8035153e2f145868aeb036e022c0638b9c8e6b0a242f78c310a46098c2f78c3105120abc12188c3056622b46ae89cf0a363f9c6308c3d119a048c03a8eff0e6a2dd44ca8b80919b11cc5bf82770f15230e12380f904e203cc59548c1963e2cc42c58b3c917f17bc6ae86cc915b0a2463088ad028a09046c148ad98c20a2411e82af056205e409f8011025a3a7c11348698c1e4184318483f91a2229414588248e6b1cd4414c7250f391cd64098139104d1c9614587b08983183426284c1061e317a375c0f3194d1b4613b8b808d9b112461e46bf804a0084219420f8d7e083c355c6ab0da632f478b44119b72442442e4339887a0c843d941c983920dbc29b420f841e1afc14582891dc209a46d28551082218f436686d106723e8c375894f10251bae27b857703ca1a7c84690830786317c4f98cb88673131c19c898910910ce62638d0b0e4a1bac16680410cf60ce439a88128da313b43d346cd9dc209a46d2855108221a1441488130312124430281f10da11afe77084ab85021e72107c28913fe3b8414088b1051227fc77082691b4a15442f7885b0312029c0f885ed0d7e253c46c84ab026e083c35dc6cd0d751afe26384ed0d7e2362368c0f31b8e1b4224bcc69092e425a41cc26d124920de5748e5b183919de33b8ace906307d409f482d8242047c4168e4d085a12042d4482d8242047c7748e4d078a3baa411c13f0472430a3adc2810eab112481e46ff8bbe24aa376cab702222832367cdf10f611b0613b80a700821a72332cc3d0cb2170472246638502156432c456b99e200d40eb4565804637aa287c17d030608a2286c5650abe20fa271c21902790afe18a82bf05a9138611281f502a1137603a8f428843033421086ff016d12f607981f104da33fc367903288d715841cd846a866f143c2868db48507124c2f885d6826b319409a4007826a199465e8e36800744246e28d4a8003057c003868f009a000400184dc84a3183427185f10c6504d63b890ef1c6a1eac3b8866505060cdc09a87710ad6198c3038250850704d41414337826a1dc471d8336826b154409a8653011a176432c82691b5625dc3b88e3b0d821c9414084e110d2241425e80a7027219ec263820f11e642b42d9909110621982270c0f309c11aae0798c428a23313c618450784ee219a270c7710da630da208cee10aa21bb219bc7630cc619942d585070c8a239a141c771198a237a09ac467026a112a128c8cd173e230a09ac7710cc616ac332860719960a0c09a825121de38ec77083371c76237219bc33701e61382141c77121de1eaa09ac41106ca1d8c1348e250ee238ec66286d319ee198c3328607026a0a0c3aa88a8826b15b48778cc511b622ac09a882a88231d8c1348e250ee243bc3698511082233dc7134411998a43bc46d8135082114463b182691c4a1dc471d8cc50da633dc66586630cca181c2b685110d5622fc3288e3b026a1bb441c46ab91521aac47c451188ce112a25ec9051c5221a2128c46704a2112a208cccb106e1992128c51104a20a043ad428388ce104209ac4670892190441181350aa612f209ac82321de119c2be860d092a06443208ccb0cc6181c225864f0ca20a0c29b8a0b08920cac65783291902175c09a801707ae246a411d0ef1c76238c71d8467092a06443208ccb0cc617f430388e70c9e0a0c7a384490656) (ReplayFast.packedGroup 6 0x3d9a15dc35b1d3a0c9c1898c7f05760e1a50cca6b02162fda509c0cb000128367ee89f2931317147a44977821e2ca249ac977126a29440818b26926b04144c4413198e604c41144059926a0162505c1dd0ee92826080810d144d27ce28e852d06b120c611388310445279e297907a8faf06e45c647c991a61f241cb87d6935700944d541f583ea08a24efc01f003610da4d6c31b0a0626ae0108436934b175411447b999de0d72393ccf9155a040c50941b58e4e06d43dc8a23154926560878111141d252e136827b115d251e4f3894d1fda251c080894a931304445154977969a28e40858b1692af25544d1494f95162a124a4cf130a2d25160b780d5191125064a2894115791d0e2f08743217d251680f8111021e284a4a0d01d1471244e26984cd12250bc618682f09277041c51a40398072017249ac00d006e3c22499c53d1db624ca1ecc93b07b224d2499c5e709ad24966c3831b12311f2646987c885df0e2418682ee8ff324943fe84cd0ff113561868d56899f0fd426244c989aa136c2678932834f1e243d4879d0f4e13240d3492b8fbe1ed43ec878f09a6069a492c4d321e5246628184fb02fa2462177c57f071a0e2419682ee918f01b4463491d8b02364a455c8c700e222aa48dc6cd028612642eb468d82ce05bc5b94051991a1a34028490582e6009a479c06b00c22a62442c16f1109239e06989408c37186c46748dd8ce2117a17dc8dd18360bec60648dd860a0bdc60948d982f205fc11148d3873e0e6c3e248c99a5e0e2a039c073004d231e5a18a7f1511186e266861a917f14f42ed90428b0f161c33048b592920f4a456ca250bc6399a0e8c1931a6a0742455c0651501228e18480269117126428e85d31c2208a2442c3071e7921f603f83d290ef023c63e487381d63db2437c63f08bd219e28e852d06b9218651b810b1629216e2c1829690ab21545d3816516f121560b3816b16e1058e42a816302da057c5ca416390aa2e2c0b18ba890ab05840b7816b171d214e5cb815f1755214604a90789097059c7c5484988e20d342b2484782e60542118c0c713563d8c1184727836a044439348238c2a103a408c0411c791ee6084810b141106d64d28944800306d400047679a5a103a19acc1714da0cd46054735951a0d9c5dc46af82ce05ac5ba419d8d5e067478e4719935a291a19bc33720d11c4e27d830f190e3fca37bc44d17f11a2e03e868a8dd7115c7ac46e7884a1d9a369c0e90106228a35dc5d315691aae21f8c911c49181604a8e4a825704ac09e4421811e0c0c880842081a7034c06b80d91565145e29685250715128e2538c8287bf03ac219433d804242520d5c1ab05121aac251420f8022002c0cc420b826614da0d5c20b0356182c6d085ef0c6a31b419e820f1fce19cc28d90e108de04ec219802101d641ca0d5c1ab094508361cb86e48357000c13486e70bde06ac6dc8003050a21240018285067a2134001826905020a1410688a10c0906ae106800304d20a04142833d0c0a06ac375886110c6105c38990848357157c2f786eb10c2217443185410ab2105c842876f0eda1dc46598ca70d621be433e851708da0404081903907be06ac2f482c7026e12bc432460590da06243028c66897b06240f880f3049e1b4c65e84bc841b000c142820f10aa08340f8800304d20624633420d80060a0410788aa8417000c1428269041e128c10586e710a9082e251800305320a141348541031208347f38d090afe082c4298be31095082e305820a841b128c0c48003045e0cf414282690dee08340f886ba8def216c375c84d0abe1baa373c18903e2319a368c0a702722b0a098c13102a91a960808aea8cef03cc3de460d81e61f0a302c1f110b517ae00880ae8b0f181430388c88a7311a459844f395822ac40818a18898303cc3dc44ab96922f442348bcc83fb0c9c2bd838a826704cc0cc800b03f9128e25580028677114c27941a9808215040c483210e8203cc385870f0dd21ac467e833b0352161c811420b8bde082a208c177004d0f76575810116d50cf619e8003050a1e2219ec60f00060a0413485ef0f3a082e0f880f318b21bda0c2cbe505b22fba09ac0d50d49000e09a8185049a082c6308ea10286000c09c86d0849b31843d342098e32345a0c2c60d000619ec0c28c61114d0616001860d0bde3574135804101e639b2001c60d026a082c2f78c310a4631840c282650b9217bc0018850830b18341058185041e08241268866841318340c28677041209360c4827104990826190820b0bde318443188650bd20b34208897314861b9c20a904e8347051476482410c7104d610581850bde30c429c851b187a31846ae820f01e231341ee84151e36082409a842508de35f40d1833d10e617ac437433d859221f42f5888a859317a462590148347224443b901503460cf209ac20901e2082c2f78c310a7231846ae820f026a21c444288810982123c2af9015059a128c810870b0dd2066a09ac0f1030a04d426042098bde30f41ee8f551aba313416488bf08fa11bc10445eb8abe17aa164c20b18c20b22366c12d028519de2f78d5d08ce1b321eec3dd117d18362f78d5d0f3d0f761ee84c18d9e03e21eec0f90e6a17bc61e867718c2082c1ee8d5d030a30c428e851b0c7a1974239847118f631347f284650c1e39f467680f10c1a))) (q (ReplayFast.packedGroup 6 0x10e609d900f05dd06f66bb81bd1f050bbe3dc813b000637442c281d509123aa4177834f087112260ea87b9091204ec0018dd10b0a250c4d689df132b34f451b41d5800604ec3dc848903aa34f42448a38920f17bc61847b9800628c409d85850f72241c4a1c34f1571241e0018dd1146204ec73882f1120e1e82463c7b501e62cea3dcc0031c162654244c48900060a8c33a85290a36382c7ab813b01d60b7c23e87b91fbe0d623dcc2a90546273a244c5850912000c6e889ad1eae1afe50482de89131ee40018d7d0a52146c2c2813b14621afc03d80eb024611f4216835909120114013800f09ea036a244c7b901d604ec03d81230006161451886bf1c160a846e8833305e235e44c584888f73394c09d448988ce2a7c17d8ae1183212240ad88408d7f0c5c2408e8a8913241c801832f80ce01c454641d583aa01fc244413b865e04ec0018dd11af210c44ef86bf00b6015c2bf8a811afd1afe35f832f027610c4222847b0006374420a894305e21ee235fc32f027641740758f5716510cbe2c2813b118e000c35f84391ba235e41978f59132b0a4449dc0f91471231e0018dd1027635e435f896b0b8a15fc31f82ef13be288a197c57f1eae0bbc03a8057001e0cbc7b346bf82761afc2c280030fb735e44d589df03d91ee66e884ff920e13fa35fc0031ba204ec2c2843113be26b43dc87db08721afa3edd0a5208a12223dcc003027610c42c28dd1135a3d5c50441c9839234da27fc7e10fbe1b843ed4223844619ca253caa716a110e618b847b0871088e33a85c91c6504ee463823d000635f4463808d0f72182c5188dd10b0a088c3198de902fa0c6c27f84a7027624ec15b90ed167e2fb44ca8b5e967f07bc58a839704e21ed258ac2710f6524ee30588c7011a18cc3dc8223063605f41ef812110811ee60018d7d118e28c42c2893b0f7237fc5074b1381f21c9a507c0f909e524ee4638dff01f2000c705829d0356283a463c0031462231c705829b052216146be893b0f7203e40da48c78b0a000c5188d7d127604ec18987b9118e0adc07684330c5e2c4c1e086bf8d7e28ca589c31318bd231e0018e0b052221ce0d58286827714a428d88c706ba11ec09d8cee8f7314a428d8b13027621cc3dc4b1388fa120474448b1822222c255cc47b07912aa60d5844e9277000c7058d3b12752a8e06780c91545283e2278726941311f4552493b8356113c141cb3915d2041c53640fd81fa2aa45048b1281fb03f45048103141d03f649d8ab8800703f47aa800281fb000c07e828313be34f2493c12b0a6d1afe2c5810d153d0a0e141847708de4172141c43101fb000c07c8003124e00bc35f846f08ea182c31f80fd0c5a0a0c5068ff8850703f43178b1481fb000c35f847508de249c59f802f0c16283431f80fd0c563fe207ec0030d7e11d42378927167e03f43058def0c6503f6017860b0c7e095c07e8cab01ee3f9c051900d0506036a59fc927189a000a58ac0030d7e11d423789271cea01f455249278d7e11dc237842f124d2a260868a4680032d145418af500022d020fcc1f9002d222e7dd82b48d7f000c3058d3b0b6d000e00186bf08ea11bc4458a890cd618fc506889295131afc445846f00062a2458a4b299fbe0d6a58ac5851a1226b4073843701660c4c7098ab2951318fc3058fe70a4a224a48ecd091239222e54486be86530d6c2ac8dab06be0ca416a46bf800618fc2c284310d7e04ec58a831719de10cc1ef857f01da039c594834f1e1a0d448708c6d175e07b415b8045050e3d24783888a966f04bc0a84b29962a0c5c21980e708620f7c0d5844b0e4d2c5e080810f16552c562188c6d02761afc2c281ed1cb210c435f81ab0c1618fc52e8b0d91262be62258a3895c3031c0688af895bb1e6456ac2730f152b4e1938fbe959f094c7314a5388962a9251bca33118228dc0808a529587112c7444abf850e0ada4e1c33d056d13ce2798abf13852abe083810914a928b6557811314592afe2798101021a28ba55bc0c901aa2be2463c51b216522ae46388aa95332ef45d08bcd160a284c54c4ab5840e08c2509c065142529fe11e8224842b18cc04b8214895b0a4c0f64003800611bc55a4003895a10c453f800308a129fe22e84ad0862182c2c2813b14fe2adc31f89351c92252455ec89314712ade23b8e58956b11dc2568aac8387070c3b44aad96d22fe40828b38950b01f451f4a81801e3412535c10502022b52256ca81150a039c5568431086e11dc2378db706360c4c80780b3011a088425687f916ce2cdc0818a6a95671fe46124aad950a039c2c28a81155a2acc2378f751549162e5238a710b16298a559ca8108612a165428a8108de10c254fca9f15911cc61bf8730950b2a045428430955b0c5c23a84398aca10e254fcaed0b162b82540ca810c162a7c073846f1e3210cc6d08450953f2a04305863f153d2a9660b8bc30b16309254fc9f911252a2e807872695032a04544c46f150b11dc51c4a818892396451c4a7f862e0f4a52ec585092a124c6a98a0094b301dc51f4a539592162c57649799e5e25e2521cb6115c204045984a41946a2d12393c72716d128e65748b6902022ce251bc8c114660404570494f89d6009a3ebc94f150a1f5c5d94a359592040458f4a3398ea2d12515c2171b81289e6ee8ea2944734dc02b8521001e) (q (ReplayFast.packedGroup 6 0x10ec07084390d1a1ca4518841281fb03f40de81bb01da161415481ab050a0a0421c8f511cb6160c0d680f9151618f42ac893f0d2506b62c181ab1ea218f432881ad07ea1cc45698448835b112419381ad0bed03f60de80fd07ee0fec07685850356318c21c43fb88c203f607e8c22874316445b540fd889206f4328864f050a396c076828103560aa40dd81d90b0a03e41d083fb124a0d4c07e43fb98321e941cd892a874306f41428e5b0b0a03b40d58439055218f42be90050bf103f63d288c7073603f21adc44d0d7d02e654e8b0b167202e45b442cf8c360e7c17842bb8ff20b8a0dec0ed055206f4807845113f632641fb82ce837b03b40de82a903760aec2258b6913f63aa45618e9d06b629b41898c7f195613fa15dc1bd064e0d9407682a903760f942258a9d16d20aec1fc83f516160e2c05c83a116710aee4fd838905760fec7dd8abc8873233419e843a837b10e40dd8451037917e635289cc8b232bac0868a6e887303b414d82a9037616ec1fb85f90c7e19c458683a18a52146c7dd844b06bd0d46225905c85c72c3c5b683a1167906ee0dd82e306870a0407c42e381da06ec7dd82a90896308c1fb8f25059f224c82e41bb8b0a03b418b8f0305523a4404281bb05c618f46d588450d460d0c2ac8e2d0876396c19e8583127e0b3a171c1bb01da0aa455180ed062e021448280ed04d20b8a0ddc58501da0c5c78182a91d220c9c746834d0692112c31e864f03560a14688843b00420cf42c18537037604ac5ee84af11320b3a171c585062e3c0c0df839303b22f743d7853d0c961d8439785910abe157440340ed81da0b8c2c2843914020c5c1a88e8d0926126414281431d5d10e62c2835101da3f742de851d092a1ee421c49e5840e2dd20d9ca95036606dc543445b97562bdc1188ac881db116c07680eb13ca3f4a4efcadf14b6041c59747198e322b2236fc64f0895147e28f853106b903b636f845b13ca3f4c0768de70569265617581fc8dbf1b7c4f28f510096161422d83510dbe27948168f5106a60d5c171864f050a01140068e46913313ec2ab84388dbf116c4f2831b113213ca352c6a516751b760b588528d072a245644681998e40c222dc58508b60c5c1a88e8d13ca3e2444c8f511a260f4c1a48e2d0896361c167c7f9059e2db222dc45b150227947a88ab91329173e08388c088b7277c1a8858b07ee0fbc4f28f51221a173c225864f16810b8e2258350857320140028696845b1a0c00c86dd0dc60ae20b1c16902de058c1168b6e809f116c63786810d1e1b7c0278637152d0b3e538810d15d90ae615c82cf05c527961a887b98356112a2e7c7b91465082e2e7820a86a327e41a8491387ea27921a8c35113ce244c18d8f869547039c51c491393ce0d444898fd2950301ec8864a539712081c5754a3186f228c24f3caa506a20c5c21d80eb122703b415a80e71bce28e2473c09b1c951a8e6d5902c8d27244c1ad43a181722a821a8c60f07420d4431782b50856048c03d89fb11260a0c3158b4107de308a1a8c3510356294a1d0c29d053206ac1a8842b0c1e0f94529862b16d227ec5e98b29182e2f0c4498ef9154605ac5748b0b100a1a5c34986870d460e8408e40cf819e239a456c5431159212e068884a92ef150479b494981ba335243ec53d21750df601b837c8db701ec4bb438d92920e32346c52513cd18b60b5868c89c7038c881432d82f6138a162c32d05890dd630a905286a327e41a883f918450dce517819f16350d46316860f085635641a8837906ea104c75b8ea920b90d46316860f08520f941b2858513f62c2c4498ae914d6201403f8f0d10fa0d4434b8c0b127e1b6c1b98637181d18b62c28a8108523a2c3078b4d0c7e18b459f86728c5b18fc30783ef169e18bc316821520b92d3e31f860f056a2cfe1488893167d2d362308c229687040c4ae4b41944603e259fc0f905052cd68548d3c965301b40378bba9573039c7de4ab38a4e14c41c844f58be213d43194aa79ba63dbc2094a81862e0f4604183d094d729b45748a9d1616311c4024a3180f233ba1c6c52d0a4a0e32511c6411c3100065a28a8300ca000215dd0251d12147c15d4a098636189c21b49df98323a145e249139b560c4c1948f1a8e37160c83b8fbe89431c6c250437d838e0df2474cf1511d10bc648982f0939f146c29181ce935b2cd4573810116c925ae29e8dc2928737741334915864e34cc1ac488d9f7625023b9c79b0f321e2c2b487728fb720c40a241d5801a011209dcddd04c5000e0ea80030afe28c409d80e7086e210c29084311dfa35fc7e685851ba226b44ef89ab12d617147ac863f0fb63d5423e9013095a23042c5810314651f6e00181d5146204ec0738437062616146e889ad12d616e42bf88430a42312455946bf96d229b427fc10316710bc6446891483ab000c178858503aa1f6a178c1d500063744178813b01ce10542188fcd139e250c35f90a5088a39c427f49cf83aa277c09d80e71e66250a4bbcf231d3d250e0ea813b01ce3f342c280031ba226b42c586bf14663d543dcc10311811afe0ea813b01ce16140018dd1135a3f3435f443986363fcc27d42ef847a0ada0eac13b000635f4292860b0c7e224a0dec7c9182d04ee6fb843903aa1ee42c2800302760bbc1ab8347037a01f44d581ec89132db453589771561) (ReplayFast.packedGroup 6 0x9a43ec4e9129d1b364aa899c825b1b340968394884311a4210487b97322f6c0dc8a8e90f302cc0588e5b017921d65f983e715f921ce03e8a2690e3041c5684867959a2c8c0838a4a90b3216459548639d9205f42ab892690b32abc56b484b899a3ad4650887c8ea7131c3a981e6908b176c6de44bd84ee12f240ac56d086915a62b4827b04ea20523a1ce530c1228e22bec27d0af914ee4f28baa894314ec250468f924221ec33d89108c3f01240258fcf201e41b4007800d003e00742d3857105a21402304c0492102012a303c01f008916c679589408b5b1cbc4bb43ed8c0e0fb21afc3bf0aa60d7a2c4cfb50c7115f613b887e8acf15f40e9451581ce2822268c321159609c416e42118bea31841088960888709b40f885ed0a2906a613881a887db17fc46542dd8b5a0b721f4cb5114aa040c59543d994da2fe40898ae8873b0f6449c43998bb6187a1b5c8410c610da611e828685bb16c42da8442831b21ac64b8e42809b0b742b3860909220c8c81d870b0e121bbc39586fd06d60da41ce873f07d20fb42c4839909a23f1c527904d0d1e063402645e183e21d0a262c57d029e1312100c72d0bc214ec269820112b1210e2e486348887145422146f180ce1bc4732483d83e2178428a4837899a22fa419ce911f660ad240dc04b008a096475183450aa600cc1ac44d581ce135240cd0051865201e4e589a28fff268c5a189928fa325d44ce47cd95ae2d440808b2a87bb346c5a2414d829a3a9a1dbc3dd167507be1db81ee8d271a4c5fc43b7876e28ec0878a148e2f15d429488430b5114a629085290b3d0f7e18d83de8c5b1c5c5d641638c5a058c5bd81651751186e467861b125d173e513804a8b172a7c2e7858a8f971ee4218478796162f4c5e1887716711cc60308e8e855b2d8c1568b3282db05840b58b9082c705b40b14729843a0b1c433417b82f604f2116c8d3045914e629c8b188e4b28f42348a628a1b14345b5471796fa067c52644f189e213bc013436f86de166c2ca8fa6805700ac87b46dd8aea139446446d192962b72364cbf919262f0a362c3851f4d1b0e0f28fb8810b02142ce8716855b040c53341a194522c940d08b1c84f30cf4156426b8d8609e413546c3910e09cc431426b84d6240235bc0cd0d6d096603f82588d6f036457842599f9e377412c46b5983a2c2c1f38c0e8d67117c61146a780460912352cbf90d472da40888a6c8d272da40878ae88a0f09c4283468d921e21b413a889c8d13007c86a4685873e1e7a0d6c1ad101519863c387250f8517de06c88848bd301fc73a441d883a105c41e45cba0a2236a1dcc191051e34321d9c3b90766317c31c859d056d164668187c08ad3206c419451f9c9a18c21dec3c3077a009a27fc0232179132629085290b4906ee2ba83ad037630ca07fc51f06c603fa043c3c3010d070e0e187070b49104e59d8a6f020e2baa208c5751e810e562ab8e46863f149428e8f910b3d0bd603c8cb8859715dc84742bf85ee0bf4601420781ce418a0efc31b062e169a027c2f506ce013a07ec1ab01fa06f622589f883773e9c1c540fd872a03f421584291a1d06b63de828b0f01052e2a985a4824b32d465b864881fb09a40d580fd037e04941ca85731eba052c4c687c50f96150c763414b8fea1e843e8831f0ffd049607e842b072a15cc2a990d30b22169207ec14b03be10a4307839501fa06b413f8269082a179409285a7072613fc72087610ebe1ba437c8c53110206f443841258296077c214860f072a03f40d681ab08a209fc215861901da09a420a84f909ca18bc76484c7106e2f0c5e98b8702d60344103884b024a1b2420881570d6e017c35a414b83be10a4307839501fa06b40d58451002a224c0a585a703563f3c13f8415037625b445c4237836e1aca0efc3950aa626fc61980fd04fe183c00a889304d210540ef82370b4e1a141c987b909fe1184720876115ce029c44188791032152c209423781fa0e5421584290f7218bc27684f90aa600540d585910b4a2b0c806802700f60afc56782b4824b2f4c5e18ba50dba08dc36286cb0d4e04940cf88ad14da0b2c754802700fe01ec455868883bf0e5461980fd04fe183c00a889303561ee42308ae7014e21620a5c39501fa09fc307801511261ee42768ec909da06ac0a586d111ad052e0d5885881fb03f4307839510e6023411e863309ca06ac22887b1002a03b413482490c1e023411e863303fe224c21584290c3238945e18ae917a61d640b580d1046e13f436186c90d521adc67988a90ad2052c0ef8ba500be1042124c1ab0f5d03f626483950c1e21cc046823d0c66154c61987b1085609a42c885a50ab6092407e88bc8493154c4df84151c4a1d643b184fd0cfa35446628661115216cc12445918786393227fcd551c4913261ca860f03560a1c046823d0c6613b421c88d70aa60f0c2d285290d3e183c31984c7082a151c2f48297056a242c1638d74887310ac72641ad802a17c42a781ad1e8a13d2209c18720990fee7298a6c872b03b43d5422d8f9a0e543ee41bd859a3b020ddc8751a96223a0d6c9eb0be2172c5158dd481fb152c76340ed81da03f46c28493092a161415282a90536358c7cf84c9035a087424984950b0a0f944db89d1134e3e7c4f6816901aa070430d839f045a244c4fe41ad8b0a358c18b85c50ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x10446198379030e0a7410785bf1ae1083e0b1855101f226dc165820b82ae066629d8774830f112432c416381f20a1c45e412f818a000450740c5800203e425886bf01f2000425882b7050e0ad4062866b025e112431e84b1186a156405880b31cb6004c01181631d9617d432782d5116a0ca20b1c7290db2037c0b1412f89620ad406282930cda0adc143863d000203e44dd8f41025e383c1b6844921d23a6c10780b082c726844c8810312b504be15b8c351866396c22e83cb0d7d0316258800101f21afc00084b1056e0314224845f186a232423082871cb626dc1f2836501f2156419380b10166004c00880230042140c09e8c9b05aa0d741bc812d85761eaa062c45f186a232423084b1056e0a1c72d8551082230cc1b8840f0b7235c2027c58b0f55000600090a9068a000414c8287113a04b431f80451bba012c00685591ed6013c4c48670809f34240068153054e03e42bf804f1471027e49887a4809f0a1c07c90d70c9e0d4c1ca84fb146e1e043de88010ff61f742a3818717c500061a282871d522274096863f000237cc666807b221e0a748868e810246394c7b8891d1a12054c0628559001e00340ab85031e9204f464d81630cd215fc16a85b707a20bb41f280d1013e2a7c54c832f009d027e41581b308b500061a28287113a04b431f80f9056a19b4000804b00923f3c7a0809f1e92194451c409f9cae28dc3d54001913a03e451c8345050e04b42ac82b50cd60a4c336889d0c7e435c32783471e82172c0218f510002395c49340019ea2033c00d8ea90a6e082c0cc812f0bae027c00045cb808a173c0068493028624821a2c89d025a03e41a2832d0c7e0acc556866d215237740258ea30b7a1f446ae86d0868b18fc15b82af1ca63dc433683450ab2357428bc5bd1e910d1603d8ddd1ca64434368844b13aa0d14379433f8f7a20243c087dd0ff6062c191833e88031694490432d80f6424a0a9cfab218d04b607c8461025a37cc66684e300f6424c7408ea91ca63dc46ee8c33064e003409e81450c7a156464085031936058c196829d1242116c29b858302a60e960d98774865b156431e8327055e35742de885b0a6d051614386d111a627744ed89ef06ae3d242c18772825b117c23080f9028a0a1c754889d0d4e04b41d2804b00923f3c006800b00620cb400e863d07ca0d9451c864f0ca226a417c8667185e28dc2e582e2874b117c23080f9050e18f444e8ea907ca0d9451c864f21ae26a4455899514861e9420083a50bd5100658c8a831eb62012096c461028a0a1c353889d01f204b42248a38825b227422f846101f228e4143889d1d52193c86b8353132a0a1c09683a587ea03b456988e311b6180441c412d948224e40b58a43132a22ac2ac83330c7a0d94067812d20be13ec1d2412d82e204b40008401080e101428b85d6800300043d246a7882230cc7e743a5946e03441d242bb89f60aea05cc3e506ca112c05c414588be118407c82b7028a318444e8aad21ae104444a86a71c59225627d8a370a0e1f320a2c2b701f21b443e680e5112a0912095c12b193a0512086c85501be04324e6c44b100d272e22589bf8fae1dd232dce2d0cb61412316c1ad0a0e18b2182c44d0da20c124dbc2eb1045172e2e587fa9353101428b80c290d30ddc12c482990521dd2342c6850f4920e640587810f2a20e43de440d8c1e0c1c206886915250ae65ab8ac115062bd46d882b916b5260e63d84a68d4f060c353850492ef183c2128e2092db183c2f7890701fa18d24accf2b094d254e4a990a31631254e0828111145d252e5a4894b1645253e36c8f109297040c5254941a1be0f6249ccd19169124be7db84a69257102463b8638924f3c4488b49219f3e39ac44448b1962e042458c44a79162129a48fc6d10f9922c64588a3d02262b02489c44b0d25244619e80aa921f1c9408185389217041455849019472227435f480595ea201456048d79ca6104a469cae9167204245fc404f8d0e013c34b880491a3032c6c440d381a6254a2f5c46915ca2cca255c15702b200842f541019306266408089a8800312ac0008a9908d22a6c5e08b0914262e8a464c5bf0b9a171c2e88eca846f2f0c54e8a6d046e2ffa463c1b3176a2e440dc8a8c917f183c39b840e809f2c0c5808a7b009e2c1245ec6d110b1221613b911a91071a7c44140bb94ee06dc5708a7b153602ec550453b83661c620cfc523123d00fe29d803f033e43dc53c453b940600ac50d445b88b614ec56448838b4a169c2b8908a89ff2c2c5d28bd31786284c54e43cb8c9e0f2c1a4844887970c6436c85510c7a220c27f83cb110a02bc00e86150022391c28048838632164c31e834101663b2c43180210c2a220a456c07d115922e651681090216285a456c8732025229625d8f60913b02cc058801b1efd2266573811314d102ee30e80ba911f2f24590810b1491221e30e8f64910b13fc36c8d8c910725842804881832e0dd20afc15f02d62e4a438c64120b503fe3948a2301fd1ae60db86b8860f16e42df840c860b29444388b268603233c42788d112e22292086cae3179e2e1455a8b0681a303441838c1506023012069c0d31422040c55540d3821a040451440d186060c12067c0cf01a6034235bc0d70d6d03465a380d101aa2aea182c2fd060a3022183c2ff060e301a43fc42b0852) (q (ReplayFast.packedGroup 6 0x1d9c22f42378b0a0d4415382a91be6000412b8fe5027a215411b43519e560d421e4c8cf0efa1fd476b87f0872b1de43f087dd0fbe3b5c3ec435180020a041a843818fe61fd44b587f686fb14e459942b98bd6369c15c436d8f9a22c44858ac0868b008c012824485171ecc1458776865306cc3be41c38d1a070c2b44305869e0f22180c0b309e50b962d38e970b490b3e7a8910c841f162c471861d14e22cf40838aec84170ddc1e8416584f62b52015c20b041e0b3c015816b02ca2dda015d0f7005600a451442cf965a295c0838ad8841f29f4502810714e5070e145859104f61e2a068c4071df1021e3e487f2805b0f94231400181f2000401682ab054a054c000802d053e0a94155807d010e012c0688fe91aba3da434541459f5e0aea068c0f908962ab2043c00100fa00b415282ab01f211840228ddd009600340058c79155a0d5c043863d1aba16f44568e170b061a2a043c0f9123d0216172840e805b000407c8085010e070c0168df3199a0aa404080d1028a342464581ed18c616e445e8c611aba3ecc42c87ab11c20b3c45c414581a200b40008081221a3a041548ccd1be6070c04280f908c2117c45e8c61041e14147d9865b117a318442c88e10a0e22e4178839f0c350346000802d010237cc043808501a2342475480451bba07b4006858111bd04b607987be81a300b40008081055237cc0e1808501f211840228ddd009607b400680330b06338c0a2863d1aba15642de8536819f0e04692403181da000a016c1c301f213cc04382b1038602140008d3f201e003c01982870c7a156401680311b5643a480285810afe23347818e5c8063000404280870562070c01680f900fa033c01887a4819f37e42188d6d03d900c6807835321ae290c2f58b54805b03e4230845f1472403c143863d0ab234fc0188c8106ca0034199802d00fa193c86b83531c8e04b41fc840515a607b40ad84fb01a2033c5218b5500de17ac801412d87ca04b20e1c00103860b8e04084b08387396c0e18001113a021407c82ad033235b406f41c3913a03e435f845f08c2021c15882870002021407c864f0ca2070c0f08449119230d472d89b707ca0d9431e8327016200447f887a5129e1b1409641c3800202140ccc33d0165061e5388b6d02062cf2043c085000203e4151829b010e061c556807d00963aa486b8357038618fc33688ad0b7a06643e841c381f2118422f8995123e318427d87cd09121fe4283408780020a6c1518086833330c436840c590c204440828a28817302e422f4085800203e40f58085018a061c0e182a91d0244340cc8553057641641d6872905c6117c4378d0903750b8e107844a857711747d58460838703e404280c509e5061e151829b0369031604280bb000207ac07c80450096154c06281870552070c31e85170ca9070e15486d113ba0aa40f580450096154c4ed8f48830f07ac02585531d52011405d82b1050e18f47a485c521d21c0486b84610f4a0e3478840c583d6377405d82a305362ab4062881b02c718f422540c58b7a19544e640858002031414385510c7a0a6c0f5889d096230d40f281871a121c047d585c508ba333c1b28e5b0376058c042837101f2252c15682bb0c3a070c2608b3c857704bc51087ea8387187420d82e28377415c193874f0375058e07c82ad0f4a1adc487872502c614e20c3c001018a0a1c2a8863d053607ac44e84b1186a079407c846108be0d941f28e5b0f4a253c66781870b3a0eb44a582e3055a1874474812f14b5061e61a82870aa218f472d846106ca117c07c8301055a253c48786b70e4a14e4667816395061cc457a40c5800207ac2588087913a058a000c0c5010e000407c8ded09e5058e07c815392a60fa2062cf0f010d02ee2b9857508c1021e00080f90176054c04380c502c613cc041829d1a12199c07c804e82c7000405d8153010e03140b1808300ea0a7422f846101f223844ef804f0cce0bac4ca871b0d0a06b20b1c00102a6283a062c0f9056e020c062868918c222f2062c58b0a0e2162043c1530176000407c80c5050e1544588845d08c235b47d5857303860a743938087089103160a980bb00020adc157819901060314336814a82a702ec00d80b2825f01043e740c58106169c2648075003a007c230845f162242dc2a789648177000407c80c5017604bc6f98ccd02a6061c1e98163053a3424194416381f2058a105cac7163a041c52241998eaa03e41824187817615cc0a9812f1be6031400080f9030e0a1c14e89bb1e8234247078379211a082a0c3c44907b1054e0a9812f199a37cc05d863f018a000407c8163050e443c14e85591a12140c3d5858b07a20ddc1bc8327123a14dc862819882c721643688c610fb606720a9c12f199a37cc05d863f018a00042b990d30aa6054c2f985a5053a0f641a08863033902ee0628001025e3a048868187017603e422482828177000423081630c7a33346f9845f01f21564193820f053a0aec1bb837906e21b640958d250ca61c6443389df0d5e15641f2864f069212bc2828e2d0176364c3ba42bb82c6156431e872908be118407c82bb19d60df4197cbdd06531eac281858a857703e44ca85030b16236c471880b0f2a1ef430084bc841f15646188c610b7216fc20783711df641520c3c001018a1184097910d02c63a046f9845f0aa2) (ReplayFast.packedGroup 6 0x14cc291827f10a106f651c8043918a0002015c285089500261bc82f48003002401585d30a5e000402182651ff6149428e8fbb092a124c69e801d003e14042d190d90b7a3574249849513b63e7c444827b073902e610e82c7189a3fec4f9404380020a04015821d058e14bc2e980090002010c1488267189a3fec22589f2808700ac0048ea90a5e174c28e80010086099c14e829905360a3c05c860908c2112c0de40b98932124c0a185250a3a201c86b84008087095c7dd8f9b017234f2015c001001200ac11b80430cca09542e08d5d0415095632090d904ca14ac0cb8ddd10e63dc4855423780860a04000416d82da214a105ce530096403c85541bb84ee1e62021c44b0056010c00488d309c62ab2021c00100860a4401580090c82330c067813d037634fc154833d001602bc51c41bb8002002402182910056330c1c78d0902b23aa40dd832d00f63a0427f41bb856a42a4022800b1e9a28e209ec5730aa6096480285a4819f394c025900f017342a415a40438056010c154890080870004320800900563aa43a1846110d2033c29183551a6602e41c78eff04ce117c0fd8995058a10141fa8159002e010c04f909309fd02e60048ea90056118414e8a39186a02e2067c0010c8200240158ea90e86118443481bb064e37841ac81bd071e117c4ca81cf199a37cc03d8f711f02140c09e8e81127e003c0678f92839f227451c41bd8c820a7412a82991472320461a84ab09fd06ee2a985751031033e23080cf08bd06662d28553189900ae0048f9b0055057e1e487f281ef1814349405d8702233a015c00900562cd4445402b8002002412b8fbb215634f2004c02b0ba60024000852f04ca099c14e805192c6269c0818996805700ac004800100ba03dc6f9815f19a237b4028415f81ee3cb40158001050203dc154826900121c643d58a0b198605c43d887af0abe10d207bc00900020174015864101ee33440da82610b8217240fd8d8d18f209e207bc02b0002002402e84f301ee0a943d2819909e630d435f8e5b055a252c3208247035e064413385c10b92363401181bb1e060ddc0af41bb81b2243c57a837d16a6023c5ce415f804620cc42486ba81ef002402e84f31e1e0ad202ec009000201746f9829d05463a8409e819c80bb00040048153052205c4147826905020512028c231055d00e629b8ceb007100ae0288585001200043208ee7052217243098e3f19860e3c1338523032e017407b8ccd1be60aa41538e87027a057c06f802a81ef00040288ee70c2603dc0048e5b01be0ab205dc7ad08361e8a02ec05d199e2c4402b40518176002400081bb00a20b8c07180af1ab207ec0cf826480a3117c000800901763a840dd81bd04c2098c02885c90baa07ec0cb81eb1d024434207801705ce11820dec00100123a846f98cd102a2333415181cf037a11820e7c2a3001204ac46941bd8aea35ac20886550aa20dc42dc8d8b0b4106ee00480bb02a505c63d685ff0f6105163ba87b1102a1eba05dc0090002051405d8ccd1be60aa40b8815f0e3206ec03a910d08c2002400083790706067c13385c90baa103c22f41bb871e0ee40a883a482bf038c0578d5903f6057a0b8cd2b01ba067c86e80be82bf067c13340bb80020a0422580ba828b0004140829d053602ec095c4611866113207bc00909e502ee00486be807b27144a6899d022625ba016c03d01ed002601680090ba614bc000825f050206f201dcf0b134500b6004821d058e17142e884930b7a00043208291123600b4230803b0176437c150892081770004004821d058e00b414884610076095c14781cf017500ee82b812a805b000412b89410b6100260008009005a3f9401d8ccd1be605140af81bb041635ac6f8850508c2117c71681551bda05c411881910b06075a118c08103d9082e225802c837706ec777417180120514157415f999a32ac320812b02be118482b81710895051601d8ccd005a32ac0008641052209742308145089635ac16a84490ab20c9c1ae820b0e1905160a2812a807700244c1803a837733b40fd8d90807700241588001001200b401d828f0376073e48884a68377002405dc983056d00ee7f28cab0c8202ec09585530076005c0fd814504be14d415986c302be11841d69057216e112c18481719ad60b520afc5531a123eac0dd82ba828b1904148825d1f5e1182095c75b089901466f98cdf055d00b600489410d4a0026000828108960d44154800104ae00b47ce83851dde096c0e7817106ca01d4886894909ba3f041538bd3183a1abc5368b0b182e303c0358008805b05141a882a7055237cc666800104ae00b46848503059e0144086caa511c62f4c60e861d1849014600082a9054e0b3c6f98ccd21be19047d9820b1a560f44193812b08b20432016c14506a20a9c1548df3199a437c00082570c822ffc5e982cf183a057c06c8a6d17862a7460b88f302d606dc181868700a21ae43818365073600b465f415f9f66082c69583d1064e04ac3578b0b15d22ad45c341458002095c12d82810c82057c0a2844c82bf0d4415382a91be6333486f800104ae08dc77385731a12184c72882e51d0e3f0439e81570fae1e9420e8bcf160e2b8c5df815f014e08c211bc351055237cc666800104ae096c11b8fc100ea13744a48eef1f3a00d41c282e50b4e44340e784b9098a))) (q (ReplayFast.packedGroup 6 0x3f42d280ff844a05f46a940ed9cb602aa02ec0ab005e1714292805d007a251c07e80d19bce237202ec0ab1e2618bc01785d10a3a03441fc896d0e3e01742258a0c81a302ac017845d1d520e3202ec0ab063600bc2e285250a3a16f47248a85071a169472b8e7500ba25e2055c0ab1dc502e64b389a2815702ac11e8f0e815717142de8635007602ac00f8083106a34a2055c02f0b8a16f48498634807702ac01d80b9100d02ae0d5802f0895016e14c8670805f27f402d802f015611bc06887fe815717142de863501fe03940768e01015503fe2e285bd005e016c10e82c70ba2147401e803b128e11c407f8aa8805f00bc23789f8805f00bc076c52f01da174c13285bd0b8a18d414c8266805f016c098802f1e7216f42e286310a4a14747dd85a51cae34f2076c5bd13f21714237863501da16f44fc85c508de18d407c805b02960a9407c805b029617142de89f908de18c423881010a4a14742d2813f1cae05120a5c7d112ea261c084896e828b3e8c025413f93f217142378e01050d04c62e28525092612542de8631091a18d418c86ad0bd21d146ca410180b603e43ff846f020104364aa86cd129a042c4c34101928e16f42e2863501db380478740d18076030e2e285bd1eaa406c31a405b843a0b1c239847708f227cc02d86db13e20f6c4be405b88ee16f42e28635018611cc07c805b047a3cb2061c52f0ba60a9c150825e80b7264c4ae810712f900ae015805b0ae618fc061807d0096154c80240c380b600ac0618001011a00242b980d1029619542288aac81a3016c01580090186435c55640c38ae63eec7fd8198810b01f4439804a80b70024000808d0caa112c0048aad005603e430286411d5200040f9808d00b63edc22f846108920ffc1a390b680b70024349404381f239cc642402b801200040468655089600aa01fc27104fa1f0201bc0e50472009a015c6a5001300ac01b80e3001201ec7de4009801200ac000803704420aa475740378012124c01585d30932000415382291be604fa015c02b0012124c24a8f9f0ff21eaa015c0090b8a00ac3808461000209fc142800901f200dc04989cc806f000413f803f01f200242e282850a4a174428e80370086167c18f90190109010e292851d075a41b41ad403f8012000429285d30a3a00dc1528d85045200fc2cf90191e221e9201fc6ad21d627d43d64037801200ac292851d0b420ad47ea85a48057000400485d30a3a149414d85a10b4a33942878319004200ac049843b0db100ae22e80090a3a149414d8c331bce41b40284009800207fc01580090a4e14c431f82a9054e3c944cc89c913a621dc4c28e8110de118403a8083080a0e2a004c02b000209fc14e82a9054e010c01f80751d5233346f98e81221a12c400480d1006e11646b68e4e806f03e403a84b1221a3a046f98ccd000207fc07680c300b600dc28140c38186040201bcbdd1d4e00dc838405b9b460cbc02d40ed80ea12c48868e811be600040768131029e11844db80551a590346068810d1c9e273c34f410d870a2f7417240d18b4e03b444181310976053c2a78823027e269201fc00100560a7402182a9050a00fc6848d6d1be6055c4e5403f800200ac021808d01a200ac6f98001053a010c154810d007e05146c9858308c105160e6808d0c2a159c0a781931a5a208c2eb81f705d10436000828504d205c40a240ed9cf607d40a8403f800200ac14e82a700860aa413f808d03fe44345ac80ed07ee224c03d821701f200fa068c0dd01a1010e01582a705520a74000828508be34240218ccd1be60b7c00481bd0a06112c086413d9dfe0b2a021c02b053a117c68482a70552000414281ff199a37cc16f891d008639440af80e31ab204f40dec57305c904f60ab8503020202ec09e415f9be6247468480010262272a09ec8cf065234c2095c6af18b504065998b0917a221dc5e0403f90ce277c38c86af06e621dc01f40c3841e219a043cef509e500e62b98553010e377c01c408786fe15d41bc8fa70b4901761168086805700ac00082851a3900ae000802b0002030c10d813d0202010c105827f050a09a4049805d1a1204ac35f8ea916d22ce45858a9d156e130403187af0f521eac3d68e8f0bb6212a02ec4611f5e017435f413d80020a14225813d025604040218001018609fc142826900ba19ac336889304b224c42608b3880bb3aa4230886900ba24c410384d5122904f602186be82570404021820b1f5e1afc09e84608203010c00080c3050a113471786be818708dc000827f050a0234061863f037a435c07c8101201e01f4439813d06ae0d4c2c0857f03da3b540af839514860e6c3d54101800209fc0de80f9046e435c061863f04160a141348101025604f4751835706a6156c2bc85810afe0ad410c869b09f628dc19f412b800206f4142844c820300040de8237018618fc10582850cda3a8c22640c3846e000414280c31f762be2061c2371d52000413f8285011a095410c8239042608ec49d90d701f222ac226835706a61a6c09581010f4a1eac0618257146e07f4231425794860ffc5ac82b884ab0ad411b820b000209fc14281bd01f211340808ea310b611820fec4fb0d12141463b831903f908de11b905c84170004142844b0a5614cc10582591bba3d4404f420b841608de015800084171afc000905d0a56) (q (ReplayFast.packedGroup 6 0xa1432790d709e60ab412e80b30162252c00980110c3a0b44817818681db3f3c0a940e5818a225c0728281125e0db2072c2811e563c3c0598cd11385031622280ed01ca03143d581ab0f9e421c1e78130818b039424587ab0abe03140cc81ab041a23e422988a111f9039645d88e50916084c306832108821c2437c81a9029623fc22980e50dc9084e0d588e3035224320a5cdbb131e242485c886c81db11140d587ad0f3e1b3c3d580c59a4e421a043c87517d1012e1488222806f1ebc17181d708e200dc1c98d7905ca084c1e38ecf19923bb41df804b051203e43d685db010e0b9c06283230f8e1edc3bd827501e60b7432640c58f5a176c1738323188a1c2c3cf814b1c0603b4377856f18ae0312173c7c50f6a1de42a48d6085cb075c23880371ba238147058fdb0522113c1e083bb18be298431c85f11a9a2afa171c1d70756113a170c2b7056a09a41448e5484bb13cc78c81528047164c2cb859d1e4a32ac07c833100460b5c12e82b2806f00dc3d742df81e61f02011c0231d31021601180848073008c01c402b804600aa16bc02310e10b2e011836e84b3008c12c42bb804641e215cc0231681072601181c88533008c8244215804608520e8c02303a109e60118d9684d7008c17a42578046344212ac023112508ee01190048473008c87141cb8046072a11bc0231f5d08b601183a68457008c73e422980463d4a10ec0230c510276011809c841f008c75540978046025a0fac0231bb506560118536817b008c2eb403783ae0e4c22783ab07820eec1df834f032a02f407c84f3006e07d44a982ad1296389409287610fbe1f74397861d0a7a39a20fac639098e03e40fa87ab0a7a157c65d895312661e3a0fac639098e38042fe81f50f5502f60ca81d7089e0d341a08471077e0eec1e083ab041e02f43d5853d197643c43ea419583ae113c2388217069e087205ec0230c82317c30786391a2e102411484b710fa14dc05e8191032a2202114cd411a8d08765b583a114de040c0888b3b17f609fc79542178c1a3832104c0f30f69075e3d781d70412122a109c5e50f42311465e87631d6a1eaa104c209188a082e65e87631c81082622b87a083af1ebc0eb82090416084c24584530eba33cc6e687df100636cc76887fc8427075c104820b0916114c107c75d041e14f48438cbb0fbd083e471886b0fb9082e0eb86e71c821d643828c450f41082647581d70916114c2f282079dbe1f8a0fec3ed1859075e0eb87ae83eb14f42af8ce10ede1dac39786790b1e34e475d41d78f4643c43d841c19b5209920ddc5230a56167a0a5c14b0eed066607984d082bf09f40dd415780823cc20a8c27f1bd1052e6b3878281a7106481380a501a505162c38cc50ada1dfa0a1c91712521cfc49b41418abe43ec75d413f8f3a13643ba41319e2e0ce2097c55d2111043624884cd0bc104063cb812f1c6103fe51b900f09e503f6717815281db2bbc50f810315e5039647d839711e903462e08842806f00dc78740b992ee25b2055c5b305c1016e183820880a31114647403d911a2ab201dc5f51249008e01189f8805f195427d402393fa00ec011851d0b7a00bc618403b8046112a017c02f0011008e011847113f9008e055851d0b7a008c01e803b186100f6011803d0a3a016c0288e1d1e55016e011851d0b7a30c401e8343128d00f6222900f007a14742de8c31005e0a1414c80ce80474464011403b854e0aa401e40238076016c65480230ba6124c24c80b91e4e0344112889c81a3008c02d8ca9017201f40728fbc817314bc2e98265005e1494249851d092a169401e84fb028228040178495092613ec3fd803f01a1016e10e82c71301008e011803b8e52113a011c02f0a4a14bc01d8f19007a426403e8fbd2082008c010831f1b360a6c0eb403d805e1494249851d092a169427d8d9e807700bc29284930a3a1254227803b1f76169427d8a010f5500ee29785d3007636141528229017100ee199803b007a119c01785250926147424a85a509f6280447189f5207e0b5c01784950926149428e85a509f6280402d80190dea0ea44f640d1843a26bc24e89d88187109407e40b9850e0a6c13340ab88de27f202ec23d04d5016e0e0899f00e2266a01ec21d05fa0bfc4f4403b9e7e26d2017c02f015600ec0758d59007600bc02e82e30a3a14942d2805b047a00f405585c50ba6124c24a85bd01fe18ca02dc05d007600bc271805a80bb02ac01d80eb005e387c2e9802f015600ec01e8a81043a0b1c28e849900b6089c115862f047e384202dc03d0a4a14742d2803b015600bc2e2852f0ba6124c24a84990b7a050c6f9910d1aa6297403a86330542364c12f8fe70c5900f601d80ab005e03f42e285bd054e0f7c319403b815600ec02e805b00ba00ec01e80ab21ae3d5405c405d807602ac073803d062e00bc07e843280b73d54086403d807a17142de805d0c6608f4076403d93fa02ac017851d007a03f44838912807b00bc2e2852500b600f4068894680b717142de805d0c6602ac017805b015600bc07c845d08be27dc4c5838c80b7052c754838d0b8a149402d846280bb27f402e80ab0c5e00bc10e82c70a5a1474080835d026225b407e84510186255a098c0ab00ba039c18d802f0865040605580e7063618bc01785c50a4a174c249851d092a16f40768433150a) (ReplayFast.packedGroup 6 0x1f41df8015034e183c31381ef036a119424541ef8aa615d411d8c32834f069c1df8fa3105a075a0dac0c700fa047c03d8e4c834f031c03e84f909ee10bc3158425022e3e8c7c08a851866119484e817982861eba08cc60b00721c02063cfa3018e20b41df81d6822f182c2b9870100721d12063c07d09da372c00a84250c4e18ac23e825508de07bc08b85f880fb20b484f83bf018e1234216852906be154c1ac807d108205e47e282d5001e34fa063c119077e031a08cc3bf0231031e84f80c71f46075a063c2ab1b0101ce31c82ab091900661f983f107aa0f5c1f785cd0852183c2158a59018610941f28365070e148429a8327186231fc2238c171786303c6058b0b057e01c431b86e300e6056c00c80c701962ba45e9823f1ffd01ce21580c3085201cc364413385a63bca098c455033d03160008b3a807309dc1498289036a00e43d685db0eea062c496409d813a1b1a01cc1b504ee0a7c14d829305220a8c1448039018a1eac3d2825302620972062c1eb03d2087c10c854b109e278441240398c1606d43218277053e0a6c14982910546119c0d380c50f5607ac0f48cdd043e1174139803909ee424437b403984e6119c3058cdd08ba18fc68782351a46039c1199091046e0c9c01c862b02661b72119c643046508d632183b3075a039c119c4470079031630581d90006381431a86390bb2131c0628248834f119c0da8277053e0a6c14982a3046a1eac13781a700fa054a0d3c2a305260a6c14f8277036a182c23381bf052208d43d5826d085210ac0ec84ad120a28fc27a8233011a069a11ac1eb03d221fc062823484df03c40da853d1fe909b60ec8e050c6a18e42ec84c71e0a1e94124cd2304de328c2b18812846b1e941398d22836b08d414d82a304921ebc2b981b484930a8c14d8235049209c43d7423584921eac14d82a303b208d413687af194a1e8429f879e84db06fc22b826c846b1e943d58293053609dc2a08235049a1eba11ac7ad0f561dd4269848f03b2062c2b1858f0e761ce43968733046a1e8c0df83230f4109de148879c84e319542dc802b19b9087e254860b043d09b6001819e836b195481e85b903690976062848c84a7109400142339ba215e4267421f811a3814418863301ce393210cc8410162031468a419f8162121a0b9c173033d00de239846f006d084e15c860b0c1e117a108c281207908360018e04840f157441b41fd816212120f1cc65093d077e26985ff1c4607cc14485dd1e0106d633780b0836733cc46d41a99b7211141df87450bea372c80685a70ae23df418a800f0a020074022410d8c0204320d2c0cb1f2a08ca0cfce7b09c106360d98bb4831303cc59c4187811a183c11e8e01087218ca002c06706ce00120b2c423084e343a0a7c0b108f6050c21384231a1e16a4080817108f6067c321844f214e1d142ad8571029e1eb426384150bb61ec41cc82e10e963b4c73b414f81f20a5c15a82b31e3239dc10f821909e602341a98960829711bc058414581f20eda0a1c143016204040fe81370f61050e058810102860514237864108f6190c22784970296053c13e8bfa829f09a413f82a50536396c3d68ff7031a338c5ea8a530f1d052e1f685a70e8a3ddc2ad85e505c105162378eed0c8217942378643089e125c1034143820202c4237847b028626ac32187b10ae633746e8867502820a6c2b9863f089e03e404284df0a2a06d20a1c0b108de19740a18829052e30020a1c643214e113a0a0c1df037904060a081010162109400187b0828302c4212813fa1e21e8a080c1010f5504c608080b1084a04dc08080b1085e10b409881e30f560504330853d027d050608087ab04fa0502098c10101621094098813780061eaa098c1010c8604c409b82890f5605060a0860d0d5504de1598369056904c613482ef02c9040608084e5016211ec08cc42d085e16a208bce3905710406058846f1fb610bc216842508f6005468785a909921c44263862b0c5e189c15a82b7051209a4080828f04fe094c2a585e51a5e191c88287590e0a13f408b87450ab6161c62287e2822f152c2f286470eb213f43b0872b028a22ec0a1868e820302c4237847b085a10bc68785a90c5e0ad47ed8101214e0a5a080c643089d03b61eb814f0d01034e6a1830b1f42351431d40c58b120ada058c037016211143cf40b1806e02c4076879d018a03e43a087090df203cc2a885731d9e111431e8da503560a6408b80d30202213208bc857020309b40208189022d0316222879f088a0314020879d01e609c40c481a9022e1e52062c79f008206ac85c80c503521eaa062c7bd0f7e03143dd40ed806e37c4058c037016204dc222814b1b4a06ac07687b30f1a2c543e780f3087e17fc41e40ed9b4a06ac08c80f30e821c2c38786e90d4203b413684430bfe0402076c3210082055c4b980ed0f250466233878b0cf61eec2f680a704ee01041908cd30dca352438587090e1e0c0c37486b10d7a1a840ab8119058e04c20a5c60d0fa61b040d58da5202a1c2c3748321008215344b9881101da224209bc0370162111477282810caa170486c895902a504c66b98211026e04d40d240ed8aa231842fa80e504d2187c51483db0d3903966558fe505a103162698544816300dc22280c501ca03e40d580ed01621f3a076c3930dc902c60d580ed0ca2)))) (q (q (ReplayFast.packedGroup 6 0x44320cdc08506ee0c120cac8410162345209cc4d3027212820b6c47f016105760008e0c82a3396c79681d6829b1b3c3e14149888a2ce2099c45300323b62097c17f022240f2087c1ab1ad604bc46a812f021e1e9406f848f0a821b3c2af8133059a334c70d870b0dd2066c3a44133850232940d588b6825f037c367810f0f4a0a04652855f025e04cc808879e82670a0436780df021e1e946528541025e077c0ec813309a617fc2af90870c4232b43b785ad102d04ce14081ab051e06446fd8c55055e0acc20f89ce825f35ac3d3410f81be1b3c0878d6b0226119c88085df0bfe157c32f83371cbe1db42da82030f25043e087811383561eb2087c6cf01be421c3b685ff08ce44042ef86f90e5a1bfc1178151014a0f8206fc12f0f563de414081ab0caa36942dc8001021e000406f410f90f22fec5758109021e044c59d8b6b1f3629ba097c2810f56084477286550eb604ac08885c121b22fec575811314dd04ae72d8f2d016104a614781910299049e3098cdd1b4a0002086c0a71561037e21880df183d01e603c81c8820b050c24640d9905a169c24681eb03d2210200cc45305d60062055c22b0085024604887af035602443d781bf0f46000c6f8879d0f5a106405587ad0f5213342c2810d18421e2485c84fa815702443d781bf0f4637c43ce857f0c2236fc3848f168123190c04887a308b20362048c64301b204143d685db0a7a19143b1867d0eb21c143af872d0dfa180c1b284570f4a079c20d8cf5087a10fc26684db08da024419286230155041663687750a7a15fc5d78fe7037e1e74144800313c238143c440d98f5e15fc6e887a901b235f43d640d98bb614f4322875f0e5a1d84397872b0922157426684b50dc2180480b9035025204142c680d9063a3f4428c86a90362049c0a441298aba13340978edd0b19048e07981e2822f11dc23e8c2281eb15cc0ca40e1a10a06ca05ccc1f0e463042050c1dd003501fe2b090b480ef02840fc80f480a7439c40440198af62f7471681770636006421380530762009c4f1838700ee132200cc019215e03847168fd30af638b45ee8177003242bc070862b00fe26e4559809c80ff0e1c2988238803338b418d8bdd02ee18542bd81171fa6009c091862f01860fcc2ea85cd0b7e0d941f28019075e26e403f89230172320c223822504f229aa08bc3f30b7e15ec08b83871c2a1484094411798ba16fc71681171bb2165c094cd711931045e2e685bf1c5a2f742bd902f0aca0c9c2ab8391032a071c08b40198b7e00641c440539c5a0c6c5ee81770af610946bf84271c560ec4013838707120af429080530d2a39ec2df84ae82470bac261411188e6052a082c16b02de163a075c2d70575027604e83fd1bed02d62b98baf1dda09fc00040a384fe07cc53f4099861a11bc4e3406b83ee089a00dc099168a08a457b80a31782033410c801b1592038c27184b11ab2291c02f8075177a2a34181806b17620a9c5d580eb21be02bc58f801301121cc405a888706ca1cd434b8bc71f8605b479440eb83fe0884095406b843202645a2801b1592138c52384b102163f8c58f401b80362ec40358113148d01ae00d8bb101322d1410c80a3178208a457b832d1756081404591010349006e04c8b4504522bdc04580a501462f041538bab110e02d45e386990d2e1b2c8508b7501d6006c0358045176e003c73f406b81322d1410c82a7053a08a457b808b175602d434c86cb21422dd466689c9148e01ac5de8105151a08fc135410581322d141148af701162eac5da80b50d2e1a440148061026639bc5c881af1cf501ae04c8b45054e08a414e8bab15ee022c5da80b50d321b2c8508b750d2e1a4436b80a31782221c5e380cd060601ac343816d025204145468107163e3bbc0d7828d048e03e2082c0291ab639bc5dc81af114903ae3488099168a08646668df304522bdc0518bc1019a356409181c5177a017c03a8a4706062a3434380291ab639bc0b68bb9035e04a445240a381322d141148af7043227240758105175635640918ccd177a01d403d8a8d148e095c564808b016a1a5c3488f5f01462f12082c9c9043202645a2810515920cb41538a4702262ec2082ce9f043a0b3a051c21906ca3ec439a4099820a2c7c04c8bc11eaa1a0c0518bc4820b02645e0811b0432272407883dd146a0574005860704ad02665e28415023608645e18099148e0f7411b81111762002439b821281332f0c5e2821901462c7c51a810501262ec457b800921ae2ef421083e507ce2ee41168099058508b60498af71d522a345e2821908d20c0c21084c107ca117c22e860b06ca08b437883330c11028e5e182191c9618140518ac9021e2ec400482138dbe084a124c0f3173908fe1bc8bc4846f291c5a2868307ba04447a58bb0846b0de413542338c1e18d46148408845308647408093043e01ec38c421f8136379210ccbc304322f042378bc4843308645e18415016108665e28473178506d60468228834f060c63b417fa19a195208bc57b17ba06546608b36818f048408f802680e716742464023884a008c31c80730b4e0f141e38c5e80e720b421280230c7205fc12180b1136201ca011c1ab00fa113c212811709ee139427c882d1c0e075c0118fcf078e26c462f80c701261c9a08bc3b52161031e45f80ef200e0bb203ec117018e) (q (ReplayFast.packedGroup 6 0x210405880730c7100560f481eb0022017c0ca81eb18be13dc02f81bb053e0a9400a81ab002200d412f85c10b92175410a844b007900d611e82a50069017e121805d03d206ac4d883bd08a21aca02ec1e903d606ac0c3860f10fe017c152829f18be090c28f85c100ba0c2c69280290da23674130405d8c1e07ac0f4887f00be090c28f85c103ca317c27b829f054a33ec0c381a300460f940d580110376097c02e86d11a45017630c883f00ba2f5c5a58bd916fa2f7c06b806f02d2411a02fc01103d207ac43f86390b3a008c0d5844b013d00d60d580688027154c1ac4011855200d4009803f0556020400884b1055237a4009815f0069004e08782ab0552020400884b10026221401a401391b23184418401185460204154811f0022004c032805f0c4a044432b8ef1108e00a4059878904f620bc0538adb14ea06e4562405f8026004415482a300be01e403b86d080f3019408882a317fd01de030882880cb0044032882d04620a8c03281ab023e004c05982a901020aac0c08639034a01a403b83d880cb308c032847d05561d443d6406588fa047c15480810546060463b80790baa171c6a180651c720982032c01100f20a8c2e3867300c901e60c080c70102004403c84e703d901e60408181023e31dc23e801105520a8c03c80851ca2087c5ae826100c900be630802e810b0aa4014807908fa02040c0811f18ee102c30b801103da047c00980b300220aa4151808510521b44652900f0dd902160c080c709de1614040811f036611fc15482a300ee037c32085990bf602f42278caf06b901e6008808103020a8c66481ec80ef3e6c09d406b81f2234a034c6d10051018686581111d65004e08f82a90556018400982a30e2a01a4008806590523002009c2a300d20aac1548065002205cc08f86eb192a19cc68490cb0ed2172411380ad00260bcc035847d00eb1ebc3d1827d010d01ae03b877480d30aac154801102e602341518111187a01a4035807500ef1ebc13e887a80eb0444013406b80221dd2034c2a90222047c73c8fbb07b10196049806b1bc9018673c8de901f1004603082a900220a8c7f7803f00bd004603081e1023e0aa41558c610021018608f82a900c2329472980650222043c07c80b30825019608f82a900c202cc6528e5307b1018602f808103c2047c0308c771a3e0aa43688dcf19a2087c2e485d51f36437c207857d07b2044405c406183c20aa404082ab0546017c3688ef11b9e334467185c10b923e6c86f836b00c20f640888bd50ea2294c42b40618102069423b889880bf0aa40144011906202b40088f27038d015e32180438da20a1c01440279d522ce435f8283004e41c40058e9e804f01d402182a10506038c14e888f0126017c2588077004e0184032847908a6115c1c1806907ce3cb41128057051e070202bc057052e05f402a8c511f320cd44594065808601d414180e3053a0194150888f0962120c1d8837b00f2148c132805702fa0894796405780c218e450c861d0259009e03b807501c60a8c14e84b1054211dc2408f2d1d3e08940058057051e009c38b8aa50ced009e18d817d004d01de14e80650b821724107406997ce042c52f406592be042c4eb404397fe0a0c35f8a6d0216010c03281ff0436024c154878680cb042c02180e300ea30d40578b0b00160224153805717a606bc065824880c329940858bf080bf28740858afa805300a401a806916a100d601489dd006a2a44033806100ca2fbc52a8bb117f611e45fc80850b2a066a014c09900be041c691814b1796119c155801b17ea105c03b8a9102ce2bfc0218ad701160cb41508a5517c200a40db90d1016d052e021805f20ca02645fa8417020e2fbc181816715fe2b5c045822f02c22342083c09908ce0e4c02f8bf500862b5c83283db17f20d240e4818480ef2fec04c805f0296348c01ac107006a3bbc07c8cab00ee373a083cb2b1d522954021810715ad052e02f84670086277411a831120c902660218bfb01321e9408888d31f360f6204cc0430d26052c3d2405f80be0264021869302222fea04cc1d700bf017c5fc400585ee001202fcbfb03ba112c04685ef0001010e04c804317de020c0ef40438132059c57f80431656078c02f808100ea01ec00d8a9114aa05bc5fa80cd0606054c34b86911e52076c503415380862cac0b78bf502ce2bfc04780b7013205bc5fa8bfb02a6105c3d2416f82de02645fc847d0f95077e0ef8bf883c72fe404c81df87462fea021cbf90132025486f816f17f63e3c02141b588fe35620b7cbfb0132054c0b78beb0806026407189dd036a02ca0b7c16702de0b6c69281de82a711cc5fc41358666112204cc09917ea2fec5a8815320362f2c0f184670296123435285e906962f9417f8fbb026a006a0f1c1531e5602340efcbf903bb144422541538132054c5fc90d717f202c469187a481332fec5a889dd01ce02cc0568f5504aa2fe40ff800b02a60fdc504846f01323ce42188bfd05f6186410e8069128a2f2a0b7cbfb13ba0fdc12a406980d205bc52a416782ce2fea0ebc47d17f1059e0b3821f03ad059e0eb809315ae2cac4698aaf00f61b520b0cbcb02ce05845c041d781260db447384a683933184228416f80de018c5fc8bef1e762a420b0cbcb02c205bc5cd84a317f9071e0fb82248367060462841a588fa) (ReplayFast.packedGroup 6 0x2c4211809d154e00ec48c807111820664481407d807215442b9812f1d2a0a74058402b804201dc04081111ba204ac36780f9005604dc058402b8042020419986cf022606ac08f847d00260a747298c61005613ec8374077804206ac64a8081022235e4664807d013e02c47fe82b4809f01dc64a8021066606ac03080810686044409580cf1af23324027807d8022233419e84370161013e24d8d090222332427d806f009d01de03e8021066602040888dd102561b3c07c849b035601dc66d806f09f6025407f87aa812b146c0d584fb0042020408883330d9e044c08f847d00260a748378c31060e37940058f73005501f60108081022237440d580390936044c03e80b100260a7409784fb0ea101f66e8847b000626ac0a087aa80f304d404040218d9e008403e879f0f3a06ac3d385f51b7201e203ec28521723afc46188ee80f303cc0ae40218d9e01e40a6889f0936044c0d58ebf004201f40008dd11ad222a203ecebf093600840898ca51b72111413485b901f2318c40e8b390cee19fc3c540798d9e1ec403c879f00fa1114043c0f9031101f675f849b022606ac0008dd109f603e43d584d301e62cf203cc49b0f3e008600785731e8215442d083191b4a06ac31e8ead000237440bf8cc90a02379c14e802104b20c0203ac6cf042d00f62bb803c80e303cc3dd405d884a067a00cc45305d600646d7840b1d4a07f202bc0931471011e02b85ff021e11146528dab04d2014402380f920ea08240a4404781f211140138dab0c7a19741d5832719d2021c02382c71df63efc38e81ad0f7a03ec3f4405780ae017407c812d10ae2ce4095810c80bb043c406865d02e230b202bc8570cba000402b880d18761d640b88dc880af043c07c812d167501463dd879312e21ff2009c0e90025011e2298050808b0d7423f8360807b064c0e881cb03a500b646387748027004c7cd801301f20a9c1508ef102f600440ce4013805a3aa4016807b008e069c88f803d1f0a1b4c02b81c5054e0a841968013192a01e40228e5300164034060847300e9004e00882a100e20734016807b00ae0a9c09d805d002501c6016807b008e00f40e281d5048a13a477b405d838606342b4404780ae00b402e803d054e0cb40088047054e01ec150813b00523c3c03840799fce0d12038c89b153e0424460404780f606d46358047001602bc469405d805a0cb4008805d213e394a02ec02d065a20b41f54057805a0174196402d802600b40af403d80ae37cc01e805d854e00b46528e5280af0a9c01480f9021e057a01ec2a702be00a2016c2a7002206ac1a28245215237cc0ba8183194a02cc014802d007a162c0878506807b31840da83cd0cca30f401585b91e9d00b681e81b50b5100ae008811b0a0e13ec2c588b9036a015c1784013854e00a2007c015002201740168013053601c40158475001e039c03e8e791cb61c543d781230f39003e007805d00224172007c1eb00ba00b455c8fbb002226b40f58ddd201e01141958553007a0174008802d001e0054015847502ca0d6406d8ed10582063c232403d8c7e03d2009c02d00ba07a4008803d01ce343c6808313063614a403c8013201d01e6016801100ba00f47aa8934805b01740f48015002201c4015848d0b360efc7e78595136200b404a80a9015a07a4008801500e200ac02e848d1362166c1df8fcf0b2a00b404a80a904fe01e435f402d802200f439382a51e4a03bc04d802d01d502b649a8f2503e90256008801500e200ac02e848d077e3f3c79586be80e3308c02ec09500e2004400a805d07410256008801500ba3eec1db8071812a004472d80b10f4a005402e850d0022005402e807121ae29bc59d810316d502566d2844b002202c40b2817880e300447aa80b102c600447aa80b10f4a004400a805d1eaa14342cd8595012a07d202ec111005500ce0d5800102223cb40198f9b00b900ce0d5800102223cb46d5847708f2004400d88d3182e0a0415380710506394c7b885590352003c01983591efa2a9433b8b33167a17dc591409f9846043c095844501f2235a04cc099022204ac08781448133026433180f912010266040878c811720b401182430482022c4d88f770111022e12189b101b10226058848c810f07bc82c4085823e048400884f10b4d020e3f08da5021e1e3c28987b481030ccc76180570236020402b811b0d7e0ccc02b811b06863b0c04185b11269020e6268aac810331340e7407d9d86396c24640578082015a02ec0f905020f6202bc33307f62da201ac1ab0f5e015c01a8333095206ac13a805c80af3cd43ce403580ae20b42b98f350c1600540d5807d115e1ecc2a985a501064434700803480fb01f40c58057105a27fc14485730952182c00a81ab0f5e1e7c3d385e30aa6150c2d28083221a380425f81f10f1101f64ff8289095231b400a81ab103e20bc4138c330a862084191824a80bb1ebc3cf87a71bc6289202bc05d00ae06ac3d7898d0f3d017679a8015035609a417786d080af00542b985530b4a0f0c86984f718be0adc305807d19ba30cc79a81ab08ba061c14340359e6a015a00ac119002207ac0f48015006a1ee402e402f835600ba03ccf25057501de767812680e70784094406f88f605b2034c2af00220ac2032c7210401017e43f892a80bb004400a81eb03d200d402e86b2806b))) (q (q (ReplayFast.packedGroup 6 0xe646d8d21101500c601187ad00660a9412880310a7a150c3fd4031805e00cc3d281d904d21eac32587610eb21cbc27e807f12f642143d084c7028d00be00a87b08047008c031401580c60054011c61900110056031801518da002200ac023002a1eb2011c06300120a6c68482a5004600c43d5402394c218e42f881811bfa07b200bc055002d0066011801b00820062011c01b1b9a01046b387d280371864233800f105a006c0808b6900da022c5e9816b01aa339c08e4019901e006487888ca8033008c407806700de053c04287fd0a86327c65d87590f4213f400c8cf3100500ae1488002804f192432585ab185500960798f17003f324401d4011807e00a2006c0390005002e658867919ad000e001800b1aee3424375863f03ca007c09e802708f200f47c68509139e003477b4003801635dc08885811fce342464a86eb00be1ea43d08323008200443d580030f5a12341c984b2803f002c2c08d090dd6007c01280591239009e00585811fce34242d281bd0b4e05dc4e7400b801627fc02080270ee9002e00587aa804f34246388cc902221bac3b4802a801732540018027033e3254001800b0112009e0088026801732540018479001632546848fcb08f2044402b86b500bd002e64a80030162002c0178032804f1bac64a8d09004e028440e877b0efe01343bc4027992a000c68486eb003a19cc0888ff702b2009c4df402d808e04c200ec291003900ae00787d6803b00b402986eb0c22010c2c08191003a3fdc015404380a61bac6c78611008601c47fb81588087014c3758d8f0c261724308860b0086375c12f826900a20ad401987ad0f52076400782070f5501466fa82a51e9642a44638d3d00a2050c82e404380a614ac12d867500520444005402d80a61bac30885c90c7e0a5413382230086148c29590c5022201c435f823b005901c6008802c80a71e9403886110c1601dc05a87ab0f5a014c0194077806601d613e802880e3182c30980ba8087010c6c78266805705542b5401d803a078481b401980560062035c38f127a098c130852b032e07ec1ba4067800a308a032c0930505010e0c88dde804300840214063804216ea030c02102bd00fe010803e80a300843c240498042113a023c049219e146c22a8dd1037e3b3c309863f00220a4408f829d0542350c069804700a2018c1838e610e26089c3c480610051018e0108455037e37440248613023e350c64390cf01a643d41b181211efe3792030c02101f2226c13d82df1181014668b86391d9a3792024c29d08fa1204309863f0522011c03540418f5a006c02080490f461eac02f8d7b037e37442ef80510f521e843ba853d1d6a12d43b081b12099017e010846708aa1f943f489510fd9012620c801b008201246e880510f56014e37087a880a300846bc805280930104088841907ca1eac0018c1c808300843d780410ae61d1476787a30f3e1d1c6d684c70b42153c3d340418ae61d146b287ce806f0014212860f00ba381c08f81210026350c206805f0c720c3c05f84eb1b31009e3838e4f0919002e13480f70d45001600280f10066082c21f40058042002c01b83e5004e2a745858041000a00841f2803700162c2c59c808f004e2a742338b6900c63c84064883a800b2ce404789fb07ca11e423b807b182e30740338303016e033434b8d89000a056c6078403008e41ac08f88a2808f00840a88e9f011a025a020c021006e2ce404780270d7e0a0c536847908ee042c4798c17183a00440148303019a006c6c4816b1e322f4a005c021006e015c23c80dd080a114c05f8c17001641c46078a9d06ce1e82019c0210f5d00ae0998bdd05d6114c0764021805601440238041021e044c010804900c20264019809e80c317fc28983390e1232f437c8771210e240c053851307c623c2028c0470082008408985ff021e01840d580490c86154434f800f0b4e2704263808300a244241459066808f010401081ab008d0186087802102260184038806507560efc61c88f680cb044c030807100ca23c41da8c3911d90196037808080c301c402080490a82044c030855f07262194032902907560b3442e406180920e4c03085d900e2157c0898139114d01c6037808680cb17fc2698e690e761ce40328cb1188a217a030c06f00820184795889d1e5a1afa030c061090201bc6dc810f1f9e2c4a030c0491b720b64037906a8083430476180610162394c08d8049021e00446d2828501f2043c03b811300ea010403889bd0ced010680a870b0e1e1ba4350804102ae0f6c08a407580f201d403b407980e2068203bcb15005101d61648cd90ced0186761847d21820a1403080fd06d901866268f55094d00f61658707007a3e32024cc61050a36ac0958111088a17d42aa80e521b601242094017858a005a027c21f1d06067a01dc6490c9616bc2858765049d00be29e80911d8e1e82015c1130042043c84d87890bfe12f43ce4021805601d401780210f4a0444040402f8d9e00bc6d281ab08ce03e4015860d018900be010808100561b3c020802f073e183407c8b3121ae28ba017c80b005700ac03c802080571b3c015808d050a3694761806f022201846e8803901f200bc3d588c101e61e72015c04f049a008419980770102044403e802b19b6156c309806f1ba21b3c07c8039009e06ac31e864f053a) (ReplayFast.packedGroup 4 0x3c422879f0ea600f200ac00b006600543d685db1d6a1d643828c4501221e8200ac015041a001c01380250f85009e00a8c41014a083400387ef0f4a00cc2f289b30df643e200ac60f0f4a00cc29e800b1c0a06fc4bf84150f42131c235400b8f62001e3d28025009a0054019800b004e1dac3ac80070e0a0a2421f80f10e2a1e72012c04d004a00ca026c27d0065009e005876b004d00563c48015002e00cc012879c802f09ec01940158f1200cc00a804d0f41005601987890f4a30ec3ac84fd0e0a1d842e185e70eae10fc0038cf301e20a241c786410f461ea46d78e2d00d6064403984c7002a099c4b48e2903f6005c3d384a505f1013613d8124809717940194047a10a1e8a00cc0190f55006e00d87aa807300e43d54035806a1eaa007c00f0f55010e2c2805a807b434c3d5403b98661eaa015c5730f55008e2a787aa803b16843d5400180460a44015801d0e2a0004025401d80460a44015801d0ce619040048001011a02aa016c02d000500e62b987448063001402e401f864609d4079801f19fd00be01782b680470a44011402f80d20a6c03b402393fe1eac30586710afe00cc4a887a0802b003c01780230f5a00cc1348015006200e429e82a503b200ec3b087590e5e13f44bd80e119e6131c3f380c30c7100ee019853d1d71)) (q (ReplayFast.packedGroup 3 0x1c00d804b002a135a002c007000a0cec01b4005800e00cc00d8009002200742128005006e00c403080430242004c014804f01a208cc14e894304ce01942918535008a012200ec0070066006c004801100161ec475880158eb213f40234011847a09fc0518feb005e045c78f40098f620024007c13f0065002e019879b21e21e42004c0071c0e0082003c00b000e00040104007800e1ec400a800f1ba200d400080090021003e00a802b006a003c3d280330f521eb42ed801d003e1e8c01281e70f421d3401d86791ade1e7a00fc0010f3a00cc0df801f0f41007626384cb003a008c3d34025806600d43d685db0056) (ReplayFast.packedGroup 2 0x7000a18fc00080030012002c037803f00520a7407c819f0d7e19b412c400b800e00140018009005a00cc082829d00e900260048007000a003412980408013001c002800d007200640194005800a1eb43d88dcd006500163d88007000a381c0074005800a002c00b87b10066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23156 : (runProg 6 (evenMask 217) (s23156,get4 s23156 0) p23156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u2 := (R (R (R (R Z4061 u15 15) u27 27) u79 79) u91 91)
  have u66 := (R (R (R (R Z4062 u15 15) u27 27) u79 79) u91 91)
  have u3 := (R (R (R (R Z4063 u15 15) u27 27) u79 79) u91 91)
  have u67 := (R (R (R (R Z4064 u15 15) u27 27) u79 79) u91 91)
  have u14 := (R (R (R (R (R Z4736 u15 15) u27 27) u78 78) u79 79) u91 91)
  have u22 := (R (R (R (R (R Z4906 u15 15) u27 27) u79 79) u86 86) u91 91)
  have u42 := (R (R (R (R (R Z4956 u15 15) u27 27) u79 79) u91 91) u106 106)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s23156 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5047 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1290,(R (R Z6710 u64 64) u128 128),Z1290,Z1290⟩,⟨Z2228,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2228,Z2228⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z377 68),Z5397,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1530 96),Z6940,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2498,Z3351⟩,⟨⟨(R u14 Z653 14),Z5570,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1834 4),(R (R Z7271 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2716,Z3727⟩,⟨⟨(R u68 Z1015 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2020,(R (R Z7530 u64 64) u128 128),Z2020,Z2020⟩,(R u117 Z2847 117),(R (R Z4933 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5211 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1331,(R (R Z6763 u64 64) u128 128),Z1331,Z1331⟩,⟨Z2267,(R (R Z7848 u64 64) u128 128),Z2267,Z2267⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5420 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1638 96),(R (R Z7036 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2582,Z3458⟩,⟨⟨(R u96 Z804 96),Z5742,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z7349 u46 46),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u117 Z2740 117),Z3778⟩,⟨⟨(R u22 Z1090 22),Z6330,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2047,(R (R Z7622 u64 64) u128 128),Z2047,Z2047⟩,(R Z2907 u128 128),(R (R (R (R Z4955 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u22 (R u14 Z248 14) 22),Z5305,(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨(R u96 Z1438 96),(R Z6803 u47 47),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z5461 u27 27) u91 91),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u65 Z1698 65),(R (R Z7081 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,Z3569⟩,⟨⟨(R Z914 u66 66),Z5866,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1952,(R (R Z7422 u64 64) u128 128),Z1952,Z1952⟩,(R u53 (R u22 Z2757 22) 53),Z3833⟩,⟨⟨Z1161,Z6456,Z1161,Z1161⟩,⟨Z2071,(R (R Z7681 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2934 121),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5331,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1496,(R (R Z6868 u64 64) u128 128),Z1496,Z1496⟩,(R (R Z2451 u79 79) u109 109),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5502 u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1788 u3 3),(R (R Z7162 u64 64) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2693,Z3647⟩,⟨⟨(R u4 Z978 4),Z6022,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R (R Z7478 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2809 53),Z3877⟩,⟨⟨(R u96 Z1213 96),(R (R Z6628 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u42 (R Z2159 u41 41) 42) u46 46),(R (R Z7740 u64 64) u128 128),(R (R u42 (R Z2159 u41 41) 42) u46 46),(R (R u42 (R Z2159 u41 41) 42) u46 46)⟩,(R u57 Z2950 57),(R (R Z5010 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5052 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1305,Z6733,Z1305,Z1305⟩,⟨Z2236,Z7810,Z2236,Z2236⟩,(R u57 Z3013 57)⟩,⟨⟨Z387,Z5403,Z387,Z387⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,(R Z2504 u128 128),Z3357⟩,⟨⟨(R u14 Z658 14),Z5576,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u68 Z1848 68),(R (R Z7286 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2724 53),Z3737⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6250,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2025,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2025,Z2025⟩,Z2871,(R (R (R (R Z4937 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5217 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1338,Z6774,Z1338,Z1338⟩,Z2276,Z3088⟩,⟨⟨Z469,(R (R Z5426 u27 27) u91 91),Z469,Z469⟩,⟨(R u96 Z1646 96),Z7062,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2607,Z3498⟩,⟨⟨(R u65 Z840 65),Z5806,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z7360,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2744 117),Z3787⟩,⟨⟨(R u22 Z1100 22),(R (R Z6348 u64 64) u128 128),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2056,Z7641,Z2056,Z2056⟩,(R Z2911 u128 128),(R (R (R (R Z4961 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R (R Z5315 u27 27) u91 91),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨(R Z1469 u61 61),(R Z6835 u46 46),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z5476 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u42 Z1720 42),(R (R Z7117 u64 64) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2667,Z3585⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z5962,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1961,(R (R Z7443 u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2761 53),Z3854⟩,⟨⟨Z1169,(R (R Z6492 u64 64) u128 128),Z1169,Z1169⟩,⟨Z2077,(R Z7693 u46 46),Z2077,Z2077⟩,(R u121 Z2938 121),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5337,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1500,(R (R Z6878 u46 46) u47 47),Z1500,Z1500⟩,Z2472,Z3254⟩,⟨⟨(R u68 Z589 68),(R (R Z5507 u27 27) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1805,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1805,Z1805⟩,Z2700,Z3675⟩,⟨⟨(R u4 Z986 4),(R (R Z6098 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2819 53),Z3881⟩,⟨⟨(R u96 Z1226 96),Z6654,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2210 u41 41) u47 47),(R Z7751 u47 47),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,(R u57 (R u42 Z2954 42) 57),(R (R Z5025 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5056 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1314,Z6743,Z1314,Z1314⟩,⟨Z2240,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2240,Z2240⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z404 1),Z5407,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1583 96),(R (R Z7000 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3386⟩,⟨⟨(R u14 Z666 14),Z5662,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1857 68),Z7297,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2729 53),Z3756⟩,⟨⟨(R u117 Z1064 117),Z6274,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2029,(R (R Z7577 u64 64) u128 128),Z2029,Z2029⟩,(R Z2883 u64 64),(R (R Z4943 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5224,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6783,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R Z2289 u106 106),(R Z3099 u128 128)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5430 u27 27) u91 91),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z7067 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2623,Z3531⟩,⟨⟨(R u65 Z851 65),Z5849,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),(R (R Z7387 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2749 117),Z3801⟩,⟨⟨Z1130,Z6364,Z1130,Z1130⟩,⟨Z2061,(R (R Z7651 u64 64) u128 128),Z2061,Z2061⟩,(R u57 Z2920 57),(R (R (R (R Z4965 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5321 u27 27) u91 91),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R Z1473 u61 61),(R Z6844 u46 46),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2400 u78 78) u106 106),Z3204⟩,⟨⟨(R u4 Z560 4),(R (R Z5493 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7133 u46 46),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2673,Z3593⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z5978,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1966,(R (R Z7452 u64 64) u128 128),Z1966,Z1966⟩,(R u117 Z2781 117),Z3861⟩,⟨⟨Z1178,(R (R Z6530 u64 64) u128 128),Z1178,Z1178⟩,⟨Z2081,(R (R Z7726 u64 64) u128 128),Z2081,Z2081⟩,(R u121 Z2942 121),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5356,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R (R Z6883 u64 64) u128 128),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,Z2482,(R Z3259 u128 128)⟩,⟨⟨Z599,Z5528,Z599,Z599⟩,⟨(R Z1816 u67 67),Z7191,(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2705,Z3689⟩,⟨⟨(R u68 Z999 68),Z6122,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2008,(R Z7508 u46 46),Z2008,Z2008⟩,(R u117 Z2833 117),Z3885⟩,⟨⟨(R u57 Z1242 57),(R Z6674 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z7759 u46 46),Z2217,Z2217⟩,(R u121 Z2974 121),(R (R Z5036 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5201,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1325,(R (R Z6747 u64 64) u128 128),Z1325,Z1325⟩,⟨(R u42 Z2245 42),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3052⟩,⟨⟨(R u65 Z422 65),Z5412,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1633 96),(R (R Z7026 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3428⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z5699,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u68 Z1863 68),(R (R Z7306 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u53 Z2736 53) u61 61),Z3762⟩,⟨⟨(R Z1070 u86 86),(R (R Z6292 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2036,(R Z7593 u46 46),Z2036,Z2036⟩,Z2898,(R (R Z4950 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5265,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1431 96),(R Z6789 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2293,(R Z3103 u128 128)⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z5452 u27 27) u91 91),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u1 Z1663 1),Z7076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2648,Z3550⟩,⟨⟨(R u22 Z882 22),Z5858,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1946 u46 46),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2753,Z3827⟩,⟨⟨Z1146,(R (R Z6400 u64 64) u128 128),Z1146,Z1146⟩,⟨Z2066,(R (R Z7672 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2930 121),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z5325 u27 27) u91 91),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1479,(R Z6853 u47 47),Z1479,Z1479⟩,Z2444,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z5498 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7140,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2681,Z3613⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6006,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1971,Z7469,Z1971,Z1971⟩,(R u117 Z2787 117),Z3873⟩,⟨⟨Z1182,Z6562,Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u109 109),Z7736,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z2946,(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z367 68),Z5366,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u22 Z1518 22),Z6903,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2489,Z3331⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z5539,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1827 4),(R (R Z7247 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2710,Z3710⟩,⟨⟨(R u68 Z1008 68),Z6146,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,(R Z7518 u46 46),Z2012,Z2012⟩,(R u117 Z2843 117),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z2981 121),(R (R Z5042 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5048 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1291,Z6714,Z1291,Z1291⟩,⟨Z2232,(R Z7799 u46 46),Z2232,Z2232⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z378 68),Z5398,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1533,(R (R Z6945 u64 64) u128 128),Z1533,Z1533⟩,(R Z2501 u128 128),Z3352⟩,⟨⟨(R u14 Z654 14),Z5573,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1836 4),(R (R Z7277 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2717,Z3729⟩,⟨⟨(R u68 Z1016 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2021,(R (R Z7545 u64 64) u128 128),Z2021,Z2021⟩,(R u117 Z2848 117),(R (R Z4934 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5213 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1335,Z6764,Z1335,Z1335⟩,⟨Z2273,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2273,Z2273⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5422 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1640 96),(R (R Z7052 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2585,Z3469⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5746,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7352 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u117 Z2741 117),Z3780⟩,⟨⟨(R u22 Z1093 22),(R Z6334 u46 46),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2052,(R (R Z7626 u64 64) u128 128),Z2052,Z2052⟩,Z2908,(R (R (R (R Z4957 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨Z258,Z5309,Z258,Z258⟩,⟨(R u96 Z1439 96),(R (R Z6805 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3158⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R (R Z5462 u27 27) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R u65 Z1700 65),(R Z7091 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2663,Z3581⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z5869,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨Z1954,Z7428,Z1954,Z1954⟩,(R u53 Z2758 53),Z3835⟩,⟨⟨Z1163,(R Z6484 u47 47),Z1163,Z1163⟩,⟨Z2072,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2072,Z2072⟩,(R u121 Z2935 121),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5333,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1497,(R (R Z6873 u64 64) u128 128),Z1497,Z1497⟩,(R Z2452 u79 79),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z5503 u27 27) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1789 u3 3),(R Z7163 u46 46),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2694,Z3651⟩,⟨⟨(R u4 Z980 4),(R (R Z6026 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R (R Z7482 u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2810 53),Z3878⟩,⟨⟨(R u96 Z1216 96),(R Z6644 u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u42 (R Z2161 u41 41) 42) u46 46),(R Z7744 u46 46),(R (R u42 (R Z2161 u41 41) 42) u46 46),(R (R u42 (R Z2161 u41 41) 42) u46 46)⟩,(R u57 Z2951 57),(R (R Z5011 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5053 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1310,Z6738,Z1310,Z1310⟩,⟨Z2237,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z389 1),Z5404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1568,(R Z6978 u46 46),Z1568,Z1568⟩,(R Z2505 u128 128),Z3359⟩,⟨⟨(R u14 Z660 14),Z5582,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u68 Z1851 68),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2725 53),Z3738⟩,⟨⟨(R u53 Z1038 53),Z6254,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2026,Z7567,Z2026,Z2026⟩,Z2878,(R (R Z4938 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5218 u27 27) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1339,(R Z6775 u46 46),Z1339,Z1339⟩,Z2278,Z3092⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z5427 u27 27) u91 91),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u96 Z1649 96),Z7063,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2608,Z3501⟩,⟨⟨(R u65 Z843 65),Z5813,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R (R Z7361 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2745 117),Z3789⟩,⟨⟨(R u22 Z1101 22),Z6350,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2058,(R (R Z7642 u64 64) u128 128),Z2058,Z2058⟩,(R u57 Z2914 57),(R (R (R (R Z4962 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R (R Z5316 u27 27) u91 91),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨(R Z1470 u61 61),(R (R Z6838 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5478 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u42 Z1726 42),Z7123,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2668,Z3586⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z5966,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1963,Z7444,Z1963,Z1963⟩,(R u53 (R u22 Z2762 22) 53),Z3858⟩,⟨⟨Z1174,Z6514,Z1174,Z1174⟩,⟨Z2078,(R (R Z7696 u64 64) u128 128),Z2078,Z2078⟩,(R u121 Z2939 121),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5338,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u22 Z1505 22),(R Z6879 u46 46),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3256⟩,⟨⟨(R u68 Z590 68),(R (R Z5508 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1808,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1808,Z1808⟩,Z2701,Z3677⟩,⟨⟨(R u4 Z987 4),(R (R Z6100 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2820 53),Z3882⟩,⟨⟨(R u96 Z1228 96),Z6666,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2212 u41 41) u47 47),(R (R Z7753 u64 64) u128 128),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R u57 Z2955 57),(R (R Z5026 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5193 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1315,(R Z6744 u46 46),Z1315,Z1315⟩,⟨Z2241,(R (R Z7832 u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z415 65),Z5408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1588 96),(R Z7005 u46 46),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3422⟩,⟨⟨(R u14 Z669 14),Z5693,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1859 68),Z7301,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2731 53),Z3758⟩,⟨⟨(R u117 Z1065 117),(R Z6278 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,Z7583,Z2030,Z2030⟩,Z2891,(R (R Z4946 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5233,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1417 u27 27) u32 32),Z6784,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,(R Z2290 u106 106),(R Z3100 u128 128)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5445 u27 27) u91 91),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7071,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2634,Z3545⟩,⟨⟨(R u65 Z854 65),Z5854,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z7391 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2750 117),Z3803⟩,⟨⟨Z1134,Z6368,Z1134,Z1134⟩,⟨Z2062,(R Z7656 u46 46),Z2062,Z2062⟩,(R u57 Z2922 57),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨Z317,(R (R Z5322 u27 27) u91 91),Z317,Z317⟩,⟨Z1474,(R Z6845 u47 47),Z1474,Z1474⟩,Z2432,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z5494 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1761 u66 66),(R Z7134 u47 47),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2677,Z3595⟩,⟨⟨(R Z966 u67 67),Z5986,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1968,(R (R Z7460 u64 64) u128 128),Z1968,Z1968⟩,(R u117 Z2782 117),Z3862⟩,⟨⟨Z1179,(R (R Z6532 u64 64) u128 128),Z1179,Z1179⟩,⟨Z2082,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2082,Z2082⟩,(R u121 Z2943 121),(R (R Z5001 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z361 68),Z5359,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u22 Z1509 22),Z6896,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2484,(R Z3260 u128 128)⟩,⟨⟨(R u45 (R u14 Z609 14) 45),Z5529,(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,⟨(R Z1817 u67 67),(R Z7199 u47 47),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2706,Z3691⟩,⟨⟨(R u68 Z1002 68),Z6126,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2009,Z7510,Z2009,Z2009⟩,(R u117 Z2834 117),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u121 Z1268 121),Z6682,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z7760 u47 47),Z2219,Z2219⟩,(R u121 Z2976 121),(R (R Z5038 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5206,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,Z6748,Z1326,Z1326⟩,⟨Z2248,(R (R Z7842 u64 64) u128 128),Z2248,Z2248⟩,Z3062⟩,⟨⟨(R u65 Z424 65),Z5413,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1634 96),(R (R Z7030 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2560,Z3430⟩,⟨⟨Z758,Z5721,Z758,Z758⟩,⟨(R u68 Z1864 68),(R (R Z7319 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2737 117),Z3763⟩,⟨⟨(R u22 Z1082 22),Z6302,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2038,(R (R Z7596 u64 64) u128 128),Z2038,Z2038⟩,Z2901,(R (R Z4951 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1432 96),(R Z6790 u47 47),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2294 u106 106),(R Z3104 u128 128)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R Z5453 u27 27) u91 91),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u65 Z1689 65),Z7077,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3563⟩,⟨⟨(R Z888 u2 2),Z5860,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1948 u46 46),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2754 53),Z3828⟩,⟨⟨Z1156,Z6402,Z1156,Z1156⟩,⟨Z2067,(R Z7674 u46 46),Z2067,Z2067⟩,(R u121 Z2931 121),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z5326 u27 27) u91 91),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1481,(R (R Z6855 u64 64) u128 128),Z1481,Z1481⟩,(R Z2448 u109 109),Z3209⟩,⟨⟨(R u68 Z574 68),(R (R Z5499 u27 27) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,(R Z7141 u46 46),Z1765,Z1765⟩,Z2683,Z3620⟩,⟨⟨Z970,Z6010,Z970,Z970⟩,⟨Z1972,(R (R Z7473 u64 64) u128 128),Z1972,Z1972⟩,Z2806,Z3874⟩,⟨⟨(R u22 Z1183 22),(R (R Z6566 u64 64) u128 128),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u42 Z2151 42),(R Z7737 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z2947 57),(R (R Z5007 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z371 68),Z5372,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u14 Z1519 14),(R (R Z6916 u64 64) u128 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2491,Z3333⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5541,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1828 4),(R Z7253 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2713,Z3713⟩,⟨⟨(R u68 Z1010 68),Z6150,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,Z7520,Z2013,Z2013⟩,(R u117 Z2844 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R u121 Z1280 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2223,Z2223⟩,(R Z2998 u106 106),(R (R Z5043 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5049 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1300,Z6726,Z1300,Z1300⟩,⟨Z2233,Z7803,Z2233,Z2233⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z379 68),Z5399,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1539 96),(R Z6967 u46 46),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2502,Z3353⟩,⟨⟨(R u14 Z655 14),Z5574,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1837 4),(R (R Z7282 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2718,Z3733⟩,⟨⟨Z1023,(R (R Z6232 u64 64) u128 128),Z1023,Z1023⟩,⟨Z2023,(R Z7557 u46 46),Z2023,Z2023⟩,Z2859,(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5215 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1336,Z6769,Z1336,Z1336⟩,⟨Z2274,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2274,Z2274⟩,(R Z3078 u64 64)⟩,⟨⟨Z440,(R (R Z5424 u27 27) u91 91),Z440,Z440⟩,⟨(R u96 Z1643 96),Z7053,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2598,Z3471⟩,⟨⟨(R u1 Z814 1),Z5749,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z7357,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u117 Z2742 117),Z3782⟩,⟨⟨(R u22 Z1097 22),(R Z6340 u47 47),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2053,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2053,Z2053⟩,(R Z2909 u128 128),(R (R (R (R Z4959 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),Z5312,(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨(R Z1444 u91 91),Z6824,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2388,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨Z546,(R (R Z5463 u27 27) u91 91),Z546,Z546⟩,⟨Z1706,(R Z7103 u46 46),Z1706,Z1706⟩,Z2665,Z3582⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z5954,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,⟨Z1957,(R (R Z7433 u64 64) u128 128),Z1957,Z1957⟩,(R u53 Z2759 53),Z3837⟩,⟨⟨Z1165,Z6486,Z1165,Z1165⟩,⟨Z2073,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2936 121),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5334,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1498,(R Z6874 u46 46),Z1498,Z1498⟩,(R (R Z2453 u79 79) u109 109),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z5505 u27 27) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1796,(R (R Z7166 u64 64) u128 128),Z1796,Z1796⟩,Z2697,Z3671⟩,⟨⟨(R u4 Z982 4),Z6030,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,(R (R Z7483 u46 46) u47 47),Z1977,Z1977⟩,(R u53 Z2817 53),Z3879⟩,⟨⟨(R u96 Z1217 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,(R (R Z7747 u64 64) u128 128),Z2189,Z2189⟩,(R u57 (R u42 Z2952 42) 57),(R (R Z5022 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5054 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1311,Z6739,Z1311,Z1311⟩,⟨Z2238,(R (R Z7822 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z395 1),Z5405,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z6981 u64 64) u128 128),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,(R Z2506 u128 128),Z3382⟩,⟨⟨(R u14 Z663 14),Z5585,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1853 68),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2726 53),Z3739⟩,⟨⟨(R u53 Z1043 53),Z6266,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2027,(R Z7574 u46 46),Z2027,Z2027⟩,(R Z2880 u64 64),(R (R Z4940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5219 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1340,Z6777,Z1340,Z1340⟩,Z2285,Z3094⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5428 u27 27) u91 91),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1653 96),(R Z7064 u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2610,Z3503⟩,⟨⟨(R u65 Z845 65),Z5838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z7365,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2747 117),Z3799⟩,⟨⟨(R u22 Z1102 22),Z6358,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2059,Z7643,Z2059,Z2059⟩,(R u57 Z2916 57),(R (R (R (R Z4963 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z5318 u27 27) u91 91),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R Z1471 u61 61),Z6839,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R Z2398 u78 78) u109 109),(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u4 Z555 4),(R (R Z5479 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u42 Z1729 42),(R (R Z7127 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2671,Z3589⟩,⟨⟨Z950,Z5970,Z950,Z950⟩,⟨Z1964,(R Z7449 u46 46),Z1964,Z1964⟩,(R u53 (R u22 Z2763 22) 53),Z3859⟩,⟨⟨Z1176,(R Z6524 u47 47),Z1176,Z1176⟩,⟨Z2079,(R (R Z7722 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2940 121),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5339,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u14 Z1506 14),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3257⟩,⟨⟨(R u68 Z592 68),Z5521,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1814 u67 67),(R (R Z7172 u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2703,Z3683⟩,⟨⟨(R u4 Z989 4),Z6106,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2005,(R (R Z7488 u64 64) u128 128),Z2005,Z2005⟩,(R u53 Z2821 53),Z3883⟩,⟨⟨(R Z1231 u86 86),(R (R Z6670 u64 64) u128 128),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2215 u41 41) u47 47),(R Z7756 u47 47),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,(R u57 (R u42 Z2956 42) 57),(R (R Z5027 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5194,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1317,(R Z6745 u47 47),Z1317,Z1317⟩,⟨Z2242,Z7835,Z2242,Z2242⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z418 65),Z5409,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1594,(R (R Z7008 u64 64) u128 128),Z1594,Z1594⟩,(R u121 (R u117 Z2544 117) 121),Z3425⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z5695,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u68 Z1860 68),Z7302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2732 53),Z3759⟩,⟨⟨(R u117 Z1067 117),Z6286,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z7586,Z2032,Z2032⟩,Z2895,(R (R Z4948 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5256,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6787,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R Z2291 u106 106),(R Z3101 u128 128)⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z5449 u27 27) u91 91),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7072,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2635,Z3547⟩,⟨⟨Z859,Z5855,Z859,Z859⟩,⟨Z1937,(R (R Z7392 u46 46) u47 47),Z1937,Z1937⟩,(R u117 Z2751 117),Z3806⟩,⟨⟨Z1135,Z6394,Z1135,Z1135⟩,⟨Z2064,(R (R Z7659 u64 64) u128 128),Z2064,Z2064⟩,(R u57 Z2927 57),(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨Z323,(R (R Z5323 u27 27) u91 91),Z323,Z323⟩,⟨Z1475,(R (R Z6847 u64 64) u128 128),Z1475,Z1475⟩,Z2433,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z5496 u27 27) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7135,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2678,Z3596⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5990,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1969,(R (R Z7467 u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2784 117),Z3866⟩,⟨⟨Z1180,(R Z6554 u46 46),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2944 121),(R (R Z5003 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z365 68),Z5361,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u14 Z1510 14),(R Z6897 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2485,(R Z3261 u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5531,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),(R (R Z7201 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2707,Z3696⟩,⟨⟨(R u68 Z1004 68),Z6130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,(R (R Z7511 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2835 117),(R (R (R (R Z4922 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨(R u121 Z1270 121),(R (R Z6686 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R Z7762 u64 64) u128 128),Z2220,Z2220⟩,(R u121 Z2977 121),(R (R Z5040 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z5208 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,(R Z6760 u46 46),Z1328,Z1328⟩,⟨(R u42 Z2254 42),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3072⟩,⟨⟨(R u65 Z427 65),Z5417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1635 96),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2576,Z3451⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5722,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1871,Z7338,Z1871,Z1871⟩,(R u117 Z2738 117),Z3775⟩,⟨⟨(R u22 Z1087 22),Z6310,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2040,(R Z7601 u46 46),Z2040,Z2040⟩,Z2904,(R (R (R (R Z4952 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5282,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1433 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z523,(R (R Z5457 u27 27) u91 91),Z523,Z523⟩,⟨(R u65 Z1692 65),(R Z7078 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z3566⟩,⟨⟨(R (R Z911 u66 66) u86 86),Z5864,(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,⟨(R Z1949 u46 46),(R (R Z7397 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2755 53),Z3829⟩,⟨⟨Z1157,Z6442,Z1157,Z1157⟩,⟨Z2068,(R (R Z7677 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2932 121),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z5328,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1487,(R (R Z6862 u64 64) u128 128),Z1487,Z1487⟩,(R (R Z2449 u79 79) u109 109),Z3211⟩,⟨⟨(R u68 Z577 68),(R (R Z5500 u27 27) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1782,(R Z7142 u47 47),Z1782,Z1782⟩,Z2690,Z3633⟩,⟨⟨(R u4 Z973 4),(R Z6014 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,Z7474,Z1973,Z1973⟩,(R u53 Z2807 53),Z3875⟩,⟨⟨(R u22 Z1186 22),(R (R Z6568 u64 64) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R u42 (R Z2157 u41 41) 42) u46 46),(R Z7738 u47 47),(R (R u42 (R Z2157 u41 41) 42) u46 46),(R (R u42 (R Z2157 u41 41) 42) u46 46)⟩,(R u57 Z2948 57),(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z372 68),Z5384,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u22 (R u14 Z1520 14) 22),Z6927,(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,Z2493,Z3337⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5556,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1831 4),(R Z7254 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2714,Z3719⟩,⟨⟨(R u68 Z1012 68),(R Z6154 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,Z7522,Z2014,Z2014⟩,(R u117 Z2845 117),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R Z1282 u91 91),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,(R (R Z7768 u64 64) u128 128),Z2225,Z2225⟩,Z2999,(R (R Z5044 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5050 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1302,Z6732,Z1302,Z1302⟩,⟨Z2234,Z7806,Z2234,Z2234⟩,(R u57 Z3011 57)⟩,⟨⟨Z384,Z5401,Z384,Z384⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6970 u64 64) u128 128),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,(R Z2503 u128 128),Z3355⟩,⟨⟨(R u14 Z657 14),Z5575,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1838 4),(R Z7283 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2721 53),Z3735⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z6234,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2024,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2024,Z2024⟩,Z2869,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5216 u27 27) u91 91),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1337,Z6773,Z1337,Z1337⟩,⟨Z2275,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2275,Z2275⟩,Z3086⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R (R Z5425 u27 27) u91 91),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨(R u96 Z1644 96),Z7058,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2602,Z3489⟩,⟨⟨(R u1 Z823 1),Z5752,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1900 117),(R Z7358 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2743 117),Z3784⟩,⟨⟨(R u22 Z1098 22),(R (R Z6346 u64 64) u128 128),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2055,(R Z7639 u46 46),Z2055,Z2055⟩,(R Z2910 u128 128),(R (R (R (R Z4960 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z5313 u27 27) u91 91),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1447,(R (R Z6828 u64 64) u128 128),Z1447,Z1447⟩,(R (R Z2395 u106 106) u109 109),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z5475 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,Z7113,Z1712,Z1712⟩,Z2666,Z3583⟩,⟨⟨Z924,Z5958,Z924,Z924⟩,⟨Z1959,Z7439,Z1959,Z1959⟩,(R u53 (R u22 Z2760 22) 53),Z3840⟩,⟨⟨Z1167,(R (R Z6490 u64 64) u128 128),Z1167,Z1167⟩,⟨Z2076,(R (R Z7687 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2937 121),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5336,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1499,(R (R Z6877 u64 64) u128 128),Z1499,Z1499⟩,Z2454,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u68 Z587 68),(R (R Z5506 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,(R (R Z7167 u46 46) u47 47),Z1802,Z1802⟩,Z2698,Z3674⟩,⟨⟨(R u4 Z984 4),Z6078,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z7484 u46 46),Z1984,Z1984⟩,(R u53 Z2818 53),Z3880⟩,⟨⟨Z1218,(R (R Z6652 u64 64) u128 128),Z1218,Z1218⟩,⟨Z2198,(R Z7750 u46 46),Z2198,Z2198⟩,(R u57 Z2953 57),(R (R Z5024 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5055 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1313,Z6742,Z1313,Z1313⟩,⟨Z2239,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z398 1),Z5406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1581 96),(R Z6997 u46 46),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3385⟩,⟨⟨(R u14 Z664 14),Z5586,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u68 Z1854 68),(R (R Z7292 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2728 53),Z3741⟩,⟨⟨(R u117 Z1062 117),Z6270,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2028,Z7576,Z2028,Z2028⟩,(R Z2881 u64 64),(R (R Z4941 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5220 u27 27) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1394,(R (R Z6778 u64 64) u128 128),Z1394,Z1394⟩,Z2287,Z3098⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5429 u27 27) u91 91),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7066,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2611,Z3530⟩,⟨⟨(R u65 Z849 65),Z5839,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),(R (R Z7369 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2748 117),Z3800⟩,⟨⟨Z1129,Z6362,Z1129,Z1129⟩,⟨Z2060,(R Z7649 u47 47),Z2060,Z2060⟩,(R u57 Z2918 57),(R (R (R (R Z4964 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z5320 u27 27) u91 91),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R Z1472 u61 61),Z6840,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3203⟩,⟨⟨(R u4 Z557 4),(R (R Z5491 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1735 u2 2),Z7128,(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2672,Z3591⟩,⟨⟨Z956,Z5974,Z956,Z956⟩,⟨Z1965,(R Z7450 u47 47),Z1965,Z1965⟩,(R u117 Z2780 117),Z3860⟩,⟨⟨Z1177,Z6526,Z1177,Z1177⟩,⟨Z2080,(R Z7723 u46 46),Z2080,Z2080⟩,(R u121 Z2941 121),(R (R Z4999 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5354,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1507,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1507,Z1507⟩,Z2481,(R Z3258 u128 128)⟩,⟨⟨Z595,Z5526,Z595,Z595⟩,⟨(R Z1815 u67 67),(R Z7185 u47 47),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2704,Z3684⟩,⟨⟨(R u4 Z990 4),Z6110,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2007,Z7501,Z2007,Z2007⟩,(R u53 Z2822 53),Z3884⟩,⟨⟨Z1235,(R (R Z6672 u64 64) u128 128),Z1235,Z1235⟩,⟨Z2216,(R (R Z7758 u64 64) u128 128),Z2216,Z2216⟩,(R u121 Z2973 121),(R (R Z5028 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5196,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1319,Z6746,Z1319,Z1319⟩,⟨(R u42 Z2243 42),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u65 Z421 65),Z5410,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z7015 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3427⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5696,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u68 Z1862 68),(R Z7303 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2735 53),Z3761⟩,⟨⟨(R u117 Z1069 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R (R Z7587 u64 64) u128 128),Z2033,Z2033⟩,Z2897,(R (R Z4949 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5264,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1420 u32 32),Z6788,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2292 u106 106),Z3102⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5451 u27 27) u91 91),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7073,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2645,Z3548⟩,⟨⟨Z864,Z5856,Z864,Z864⟩,⟨(R Z1945 u46 46),(R Z7393 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2752 117),Z3823⟩,⟨⟨Z1137,(R (R Z6398 u64 64) u128 128),Z1137,Z1137⟩,⟨Z2065,(R (R Z7666 u64 64) u128 128),Z2065,Z2065⟩,(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5324 u27 27) u91 91),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1476,Z6851,Z1476,Z1476⟩,Z2435,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5497 u27 27) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7136 u64 64) u128 128),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2680,Z3611⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6002,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z1970,Z7468,Z1970,Z1970⟩,(R u117 Z2785 117),Z3868⟩,⟨⟨Z1181,(R Z6556 u46 46),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z7735,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2945 121),(R (R Z5005 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z5362,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u22 (R u14 Z1517 14) 22),(R (R Z6900 u64 64) u128 128),(R u22 (R u14 Z1517 14) 22),(R u22 (R u14 Z1517 14) 22)⟩,Z2487,Z3263⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z5538,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1825 4),(R (R Z7237 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2709,Z3707⟩,⟨⟨(R u68 Z1006 68),Z6142,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2011,Z7517,Z2011,Z2011⟩,(R u117 Z2836 117),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u121 Z1271 121),(R (R Z6688 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z7764 u46 46),Z2221,Z2221⟩,(R u121 Z2979 121),(R (R Z5041 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z5210 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1330,(R Z6761 u47 47),Z1330,Z1330⟩,⟨(R u42 Z2258 42),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5419 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1637 96),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2581,Z3456⟩,⟨⟨(R u96 Z803 96),Z5741,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1874 53),(R (R Z7342 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2739 117),Z3776⟩,⟨⟨(R u22 Z1088 22),Z6326,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2044,(R (R Z7604 u64 64) u128 128),Z2044,Z2044⟩,(R Z2906 u128 128),(R (R (R (R Z4954 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u22 (R u14 Z236 14) 22),Z5303,(R u22 (R u14 Z236 14) 22),(R u22 (R u14 Z236 14) 22)⟩,⟨Z1435,Z6796,Z1435,Z1435⟩,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z5459 u27 27) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u65 Z1694 65),(R Z7079 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,Z3568⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z5865,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R Z1950 u46 46),(R (R Z7410 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2756 53),Z3830⟩,⟨⟨Z1158,(R (R Z6448 u64 64) u128 128),Z1158,Z1158⟩,⟨Z2070,(R Z7678 u46 46),Z2070,Z2070⟩,(R u121 Z2933 121),(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨Z334,Z5329,Z334,Z334⟩,⟨Z1495,(R Z6865 u46 46),Z1495,Z1495⟩,(R (R Z2450 u79 79) u109 109),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z5501 u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1787 u3 3),(R (R Z7144 u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2691,Z3642⟩,⟨⟨(R u4 Z976 4),(R Z6016 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R Z7476 u47 47),Z1974,Z1974⟩,(R u53 Z2808 53),Z3876⟩,⟨⟨(R Z1207 u32 32),(R (R Z6626 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u42 (R Z2158 u41 41) 42) u46 46),Z7739,(R (R u42 (R Z2158 u41 41) 42) u46 46),(R (R u42 (R Z2158 u41 41) 42) u46 46)⟩,(R u57 (R u42 Z2949 42) 57),(R (R Z5009 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z373 68),Z5388,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1527 96),Z6934,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2495,Z3341⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5558,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1833 4),(R (R Z7256 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2715,Z3725⟩,⟨⟨(R u68 Z1013 68),Z6162,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,(R Z7528 u47 47),Z2018,Z2018⟩,(R u117 Z2846 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1288,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1288,Z1288⟩,⟨Z2226,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2226,Z2226⟩,(R u57 Z3000 57),(R (R Z5045 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23156 ok23156)
