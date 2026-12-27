import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40256 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 7674566195271317061658) (lf 90117)) (node (lf 10847144904496058220550) (lf 138546787237895) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 9150666023434607001652) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 12751495230) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384593) (lf 3359055) (lf 7010591500505180471332) (lf 1384593)) (node (lf 34637904994347) (lf 1144037459580928096) (lf 34637904994347) (lf 34637904994347)) (node (lf 7584096337) (lf 9298276023513268551766) (lf 7584096337) (lf 7584096337)) (node (lf 1859755) (lf 7231952416195958210572) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3252619) (lf 104465953177656) (lf 10134659219)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022408384273760268) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 90169483231246) (lf 974899) (lf 974899))) (node (node (lf 120957017735316) (lf 1080959575597105157) (lf 999917878491414608) (lf 120957017735316)) (node (lf 4094058539) (lf 8855401021365870575662) (lf 4094058539) (lf 4094058539)) (node (lf 139653010940118) (lf 1022408385615937568) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905775456473) (lf 122055723286548) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1204359) (lf 3309861) (lf 114359544709146) (lf 1204359)) (node (lf 7046766629) (lf 1080981567373705302) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 1035947767908483150) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 13959454800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3473751) (lf 107763145932836) (lf 13624270987)) (node (lf 131403519221903) (lf 1135032459483644004) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151171) (lf 9298194960918998990938) (lf 5839151171) (lf 5839151171)) (node (lf 16980517101) (lf 999920072951300108) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 3359103) (lf 12751192124) (lf 1237015)) (node (lf 1098977826827436180) (lf 9371909854331165917228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454570696) (lf 1022405085873045518) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056371) (lf 8117423154432903200782) (lf 2056371) (lf 2056371))) (node (node (lf 1288063580436086798) (lf 963869285229969460) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8523341871) (lf 8486529190285791756334) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 1022413883442593828) (lf 123710025179345) (lf 123710025179345)) (node (lf 2072701) (lf 127553281785876) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3260721) (lf 828750296393383968) (lf 1220741)) (node (lf 368683) (lf 1080983764853276677) (lf 368683) (lf 368683)) (node (lf 5436432397) (lf 1080990361923141710) (lf 5436432397) (lf 5436432397)) (node (lf 132506789388457) (lf 2056414) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 783705509597364358) (lf 3514795) (lf 8560118003799113007142) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 1135039055815114757) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262711205908) (lf 9371981940512506298464) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7449731119) (lf 7305586271203111387150) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972959257) (lf 94566926106668) (lf 1818684) (lf 5972959257)) (node (lf 855785096216887446) (lf 9150611975841031946284) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245066955) (lf 1022407285298987028) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980582645) (lf 120955809267726) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476967587) (lf 1080962875676033076) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1008905279020580916) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 15235072038) (lf 1892579) (lf 1892579)) (node (lf 1720444884563640382) (lf 8117288050842128351254) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 204817) (lf 3506491) (lf 8117459193125526880288) (lf 204817)) (node (lf 33538124849165) (lf 1026943869269082208) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 9371927891819419615318) (lf 44535523106831) (lf 44535523106831)) (node (lf 909387) (lf 82472767504396) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3457387) (lf 7969876242132420296752) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 1144052852273938439) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 9372081021903331885156) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 6125039686479826386958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 745499) (lf 1144008871808172037) (lf 108864805060676) (lf 745499)) (node (lf 12416622761) (lf 8855247898978539700270) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 1022435872735952918) (lf 8389402717) (lf 8389402717)) (node (lf 16712130775) (lf 7231862348601457147924) (lf 16712130775) (lf 16712130775))) (node (node (lf 125905692565667) (lf 123151745400837) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9371927873127721943092) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1022435875017654328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 7969849206241004863510) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3293463) (lf 87971265249306) (lf 286727)) (node (lf 15503532199) (lf 139647037456462) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 9372062981116543303732) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 15235317828) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3490127) (lf 855774093315112996) (lf 1646761)) (node (lf 34637904994319) (lf 1035953267681312868) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353737) (lf 8486511200076538052698) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 122055186415628) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3449251) (lf 7674737348549831868472) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 981879282807193644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901705) (lf 1022421578413490188) (lf 8120901705) (lf 8120901705)) (node (lf 13651122103079349665842) (lf 96766553096206) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214813719) (lf 1116988374025961518) (lf 14899871824) (lf 2214813719)) (node (lf 1414164371881672730) (lf 8265123225404600696878) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 53332555800609) (lf 855771896774901792) (lf 53332555800609) (lf 53332555800609)) (node (lf 136905641238713) (lf 104463537258516) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 3375405) (lf 127553684439066) (lf 1335435)) (node (lf 11342766245) (lf 1135024762768031830) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1144034160575987790) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 122060287008856) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3359067) (lf 999913477492047908) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1080990361923141637) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 5534689832924518449166) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429659287) (lf 3473791) (lf 122058944577596) (lf 14429659287)) (node (lf 12819308711) (lf 8855419034664868462636) (lf 12819308711) (lf 12819308711)) (node (lf 9150593986187843141784) (lf 1022425976594284558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9224480056518695862450) (lf 999906878945787918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830161) (lf 1008905279020367877) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 9371972905825460846638) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 1022424878559035428) (lf 123709890961569) (lf 123709890961569)) (node (lf 1711436585126035516) (lf 7231817313704694988822) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 122887) (lf 3424565) (lf 855771894291857440) (lf 122887)) (node (lf 11611234443) (lf 1117012563281772634) (lf 11611234443) (lf 11611234443)) (node (lf 5436383245) (lf 1117024657037197390) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803241) (lf 7674485122781442850828) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3457381) (lf 8560145025396877279270) (lf 1187857)) (node (lf 97318524526737) (lf 1144046255204073477) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761367) (lf 9298276029010826690656) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 999881590177972238) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393367) (lf 1008900883457245228) (lf 7969930293024530235454) (lf 12416393367)) (node (lf 1107989974287171734) (lf 9150620983040286703660) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029675162) (lf 1022421578950361108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 5903633724897170210836) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1116991672695062580) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1144013269854961716) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 855780692867924016) (lf 59930430971941) (lf 59930430971941)) (node (lf 1148555360443547838) (lf 6789149499130388987926) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598057) (lf 3350935) (lf 999917875270189088) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1035951068523839584) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364581849158054887438) (lf 9150593984532266614870) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 614443) (lf 7674566187574735667212) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3375473) (lf 118759067680816) (lf 11879456909)) (node (lf 417811) (lf 8043564137036567134252) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 9298276032309361573990) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 7231844330904412749838) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805797013) (lf 95662746484741) (lf 118760409858116) (lf 10805797013)) (node (lf 1515673) (lf 963865983540903982) (lf 1515673) (lf 1515673)) (node (lf 15101305051) (lf 15234940950) (lf 15101305051) (lf 15101305051)) (node (lf 2089207) (lf 8560027921910960783380) (lf 2089207) (lf 2089207))) (node (node (lf 125906229469349) (lf 125353386082382) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9150593965840568942644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 104460248924220) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 107762206408726) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 96767358402586) (lf 548883)) (node (lf 8486285992611741450374) (lf 1026938369496236037) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 1026938369496236110) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 124809469542470) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3375445) (lf 11006345252) (lf 1812045835)) (node (lf 91277957880799342247591950) (lf 1080989263955099748) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131955422724240) (lf 9371954915616207143002) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194605) (lf 999906878811570188) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 3219847) (lf 999920075904090168) (lf 14161240211)) (node (lf 101716973625493) (lf 1116987273641574444) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 1022435872064864268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 936826793187835918) (lf 2007251) (lf 2007251))) (node (node (lf 4228128791) (lf 1135002772535476270) (lf 14899937368) (lf 4228128791)) (node (lf 8389107765) (lf 9298140893534214635566) (lf 8389107765) (lf 8389107765)) (node (lf 12986944727638820388896) (lf 972865487086747680) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1121531563521933496) (lf 107762072190996) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597603) (lf 3359023) (lf 999889287967440928) (lf 1597603)) (node (lf 11879653541) (lf 1144031962157006934) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1117015860944044110) (lf 6107553867) (lf 6107553867)) (node (lf 128108608659657) (lf 15235481688) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11611021453) (lf 3490139) (lf 8560262117887677497380) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 1117019160351539302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973368853) (lf 8486529217773582450784) (lf 5973368853) (lf 5973368853)) (node (lf 8523751535) (lf 7674512145478718750734) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 126452897726469) (lf 990906273405468732) (lf 1677910037)) (node (lf 16577405079) (lf 8412724198492798189612) (lf 16577405079) (lf 16577405079)) (node (lf 1558296054712647754) (lf 1022438071222370318) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 991349) (lf 7969930266636251168782) (lf 991349) (lf 991349))) (node (node (lf 1319057) (lf 1026919677798285317) (lf 1319057) (lf 1319057)) (node (lf 12416589985) (lf 9371981913024715604014) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714698912) (lf 15235055652) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105000128748) (lf 999883789738131478) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1171591) (lf 3211577) (lf 7674701306558673305632) (lf 1171591)) (node (lf 26941055131661) (lf 1135026961791287386) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285802479684) (lf 1144050653250650190) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957263) (lf 3408231) (lf 118758396592166) (lf 5435957263)) (node (lf 16174686383) (lf 1135043454465704056) (lf 16174686383) (lf 16174686383)) (node (lf 12617969311018801217558) (lf 9150621013826612281444) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1974385) (lf 7010456380421731205134) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 1035922481221517356) (lf 999917877283455038) (lf 14563877013)) (node (lf 66524279119897) (lf 9298239971626505338924) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 124809469132820) (lf 1810525) (lf 1810525)) (node (lf 8523817079) (lf 84672327663636) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894308389) (lf 1135006071204577332) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778593349) (lf 9298122882434240004148) (lf 6778593349) (lf 6778593349)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227907) (lf 7674674279463350894614) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3260743) (lf 14899478560) (lf 1253511)) (node (lf 792728653582860428) (lf 1080987064931844192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 9150611998930776129622) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 7231862344203410636812) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3482023) (lf 855785088431390776) (lf 14027202705)) (node (lf 1466531) (lf 9150368781461153497132) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 9372063014101892137072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367650955440) (lf 999887087736193038) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14832328853) (lf 963865986829303854) (lf 127556503011396) (lf 14832328853)) (node (lf 12416622761) (lf 1035923578652573742) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 1022431474957811738) (lf 123710025195735) (lf 123710025195735)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 8412526037914533249156) (lf 131948912164869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8855464075059188760628) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 127558583386172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 118757322850326) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 10335256602) (lf 1204357)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1135024762163740750) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 1022435876628267088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3490133) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 105015240155303) (lf 1117018060974129252) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 9298185953719744233562) (lf 1728595) (lf 1728595)) (node (lf 1024109) (lf 999913475881435148) (lf 1024109) (lf 1024109))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 882809985133166652) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 8412679162496524402732) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043081) (lf 16845471756) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023635) (lf 7231979438893234110478) (lf 2023635) (lf 2023635))) (node (node (lf 4228079631) (lf 1144009971790233646) (lf 4228079631) (lf 4228079631)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 1044959918857977888) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1121530463204868280) (lf 118757188632596) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 172037) (lf 3506479) (lf 91270202834976) (lf 172037)) (node (lf 15637815465) (lf 1026940570868416602) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1080989262411497550) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915977) (lf 14764761180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301739535) (lf 3408225) (lf 127554355527716) (lf 5301739535)) (node (lf 62125695688721) (lf 1135033558256893959) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973254165) (lf 9371972933313251541088) (lf 5973254165) (lf 5973254165)) (node (lf 7449927759) (lf 6124994650483552600078) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 783720902222528556) (lf 122060286918716) (lf 2214797333)) (node (lf 12819161239) (lf 9298167914032467279916) (lf 12819161239) (lf 12819161239)) (node (lf 1558295504352788506) (lf 15234875406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8389566517) (lf 8117540248023215046670) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813457) (lf 1035926877187244037) (lf 15100813457) (lf 15100813457)) (node (lf 12752126112) (lf 9298276001523035996206) (lf 12752126112) (lf 12752126112)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 210015244697710) (lf 7010483406417541988374) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 139269) (lf 3359035) (lf 104464342564896) (lf 139269)) (node (lf 26941055082509) (lf 1144034161046044762) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285399777292) (lf 8486484176279750525014) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 893027) (lf 7969660049559096819724) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3309929) (lf 101166881374256) (lf 3288604689)) (node (lf 16174686381) (lf 1144050653720461432) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 9298240002412830916708) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992464) (lf 8117261024846317568014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822190145161576596) (lf 1116987273641295877) (lf 14899724350) (lf 7969822190145161576596)) (node (lf 11511308765289616048152) (lf 9372080991117006307372) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 761947) (lf 1022401787874983958) (lf 761947) (lf 761947)) (node (lf 8523800663) (lf 7969714097152671875092) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414894044026257412) (lf 117656804573262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 8486484157588052852788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 124806918275128) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 990874387568099350) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3391821) (lf 8560036937906308562980) (lf 1253509)) (node (lf 1062944631225090188) (lf 1135030259721961477) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465169) (lf 9298194958719975735382) (lf 5436465169) (lf 5436465169)) (node (lf 2056431) (lf 999889286625263628) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3391859) (lf 122058139205688) (lf 1812111379)) (node (lf 29140480991253) (lf 8043591158634331406380) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1022399588180606988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958547) (lf 738668408241160206) (lf 958547) (lf 958547))) (node (node (lf 14832377997) (lf 1026916381612605486) (lf 999920076843614278) (lf 14832377997)) (node (lf 16711622809) (lf 1144009971320078382) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 1044959918455324698) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 13872496543863466164280) (lf 855765297222090772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628003282983) (lf 136348368306254) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575462789254) (lf 8855473082258443518004) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 1022424880303865918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 127553416003606) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 7969714100451206758426) (lf 286725)) (node (lf 10847144907794660253702) (lf 138547525812302) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 9298239976024551850036) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 16845881406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646737) (lf 3408207) (lf 7674674287159932289060) (lf 1646737)) (node (lf 26941189349391) (lf 1144037459715145824) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965201) (lf 9372062999808240975958) (lf 7583965201) (lf 7583965201)) (node (lf 2056363) (lf 7305739392490930634764) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 3375481) (lf 7305793459875714990136) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 9150395803058917769260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288969) (lf 1022413881831981068) (lf 6510288969) (lf 6510288969)) (node (lf 811091) (lf 6789149494732342476814) (lf 811091) (lf 811091))) (node (node (lf 120957017735308) (lf 1080959577006932014) (lf 118761215164496) (lf 120957017735308)) (node (lf 4094058523) (lf 9150548926545760272430) (lf 4094058523) (lf 4094058523)) (node (lf 139652943790294) (lf 1022413883174158368) (lf 139652943790294) (lf 139652943790294)) (node (lf 136905775456441) (lf 1044916484390223892) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335431) (lf 3162407) (lf 118757591285786) (lf 1335431)) (node (lf 3825606697) (lf 1117010363385823237) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1080983764853276750) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 15235416144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3490135) (lf 108862657576996) (lf 11476885643)) (node (lf 105015105904807) (lf 1144039658134208517) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 120955675049996) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838675991) (lf 3383707) (lf 936856480001851452) (lf 5838675991)) (node (lf 1098979476296204436) (lf 8265123224305089069100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627905540248) (lf 1022408384407977998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859795) (lf 999903580410855438) (lf 1859795) (lf 1859795))) (node (node (lf 1288063580033433614) (lf 963869285364187188) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1564847) (lf 8855464071760653877294) (lf 1564847) (lf 1564847)) (node (lf 123710025179297) (lf 1022418281489170468) (lf 123710025179297) (lf 123710025179297)) (node (lf 1711436585663037532) (lf 5903651740395191353366) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1351813) (lf 3309873) (lf 7674674284960909033504) (lf 1351813)) (node (lf 385067) (lf 1080983766262743130) (lf 385067) (lf 385067)) (node (lf 6241738821) (lf 1117019159478976590) (lf 6241738821) (lf 6241738821)) (node (lf 136904835899593) (lf 15571116136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79174434898054) (lf 3375461) (lf 101166210285606) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 1135039056419192944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063285182484) (lf 9150666047623862812768) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16175194343) (lf 7674521152677973508110) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 94567060324396) (lf 15570108476) (lf 5973155865)) (node (lf 1107989974287270054) (lf 9298185928430976794668) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245066907) (lf 1022413882368851988) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114405) (lf 14899331086) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013838499) (lf 1116991671687872517) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1080962874132250676) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 16845684774) (lf 1859779) (lf 1859779)) (node (lf 140203773386943) (lf 999887088273063958) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335889) (lf 3522875) (lf 108862389141536) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1026943867054456839) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 8412724221582542372950) (lf 43435743043599) (lf 43435743043599)) (node (lf 909355) (lf 84671790792716) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3506539) (lf 107763951239216) (lf 11879456911)) (node (lf 1466419) (lf 1144052852877934716) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 6493974567954688507918) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111123) (lf 1144008872278605868) (lf 8117504248913009967172) (lf 14698111123)) (node (lf 12416622745) (lf 9150395804158429397038) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 1022438071759241238) (lf 8389402717) (lf 8389402717)) (node (lf 2040055) (lf 7674584206371291693076) (lf 2040055) (lf 2040055))) (node (node (lf 125906229436579) (lf 123154362794062) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 8412724202890844700724) (lf 56630687899719) (lf 56630687899719)) (node (lf 8707908163813707907236) (lf 1044959920468590648) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 8117423158830949711894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 90170288537626) (lf 155659)) (node (lf 11745419427) (lf 981902372551442437) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 16845930564) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3539279) (lf 882795691481989156) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 1080989262411497477) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353681) (lf 8855446081551400173658) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194661) (lf 9395732492) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 3473785) (lf 108863999754296) (lf 12013723795)) (node (lf 101716973740197) (lf 1008900880974069804) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 1130511268005314572) (lf 8120901657) (lf 8120901657)) (node (lf 2023669) (lf 7674674275065304383502) (lf 2023669) (lf 2023669))) (node (node (lf 2214813711) (lf 1116988373152940039) (lf 127557308317776) (lf 2214813711)) (node (lf 1414163271698956314) (lf 8412697177994545545262) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 53332555735073) (lf 1022424878290599968) (lf 53332555735073) (lf 53332555735073)) (node (lf 136905641107641) (lf 7674728321559367811092) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597579) (lf 3440941) (lf 6789140497428692369440) (lf 1597579)) (node (lf 11879653543) (lf 1135024762163740679) (lf 11879653543) (lf 11879653543)) (node (lf 647243) (lf 1026943867054456910) (lf 647243) (lf 647243)) (node (lf 108807751488355205353373736) (lf 124809469689944) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3020038157) (lf 3391835) (lf 114360215797796) (lf 3020038157)) (node (lf 8781442908838841073806) (lf 1080990363332509798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 9298276025712291807322) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399366828) (lf 5682263785514463297550) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14429642899) (lf 3506559) (lf 13153894460) (lf 14429642899)) (node (lf 12819308695) (lf 9150566939844758159404) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454455960) (lf 936826794463068174) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 1297089471455625232) (lf 1008905281503756340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819308721) (lf 8855473078959908634670) (lf 12819308721) (lf 12819308721)) (node (lf 123709890896033) (lf 1130511269615927332) (lf 123709890896033) (lf 123709890896033)) (node (lf 14020088509751603462204) (lf 7674539171474529533974) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 188423) (lf 3473717) (lf 990879885126238240) (lf 188423)) (node (lf 11745452195) (lf 1117012562409111559) (lf 11745452195) (lf 11745452195)) (node (lf 7315628113) (lf 1135039055815114830) (lf 7315628113) (lf 7315628113)) (node (lf 9150666052579048063176) (lf 8117206980551277395980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 3506533) (lf 104464745218086) (lf 1140973581)) (node (lf 132503030849709) (lf 1144046255673950320) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587207) (lf 9372063005305799114848) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 1026915281966759980) (lf 8560226103384309628990) (lf 14563877015)) (node (lf 1107989973884518550) (lf 9298194935630231552044) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956933029609626) (lf 1130511268542185492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443547829) (lf 7969669061156398088212) (lf 16443547829) (lf 16443547829))) (node (node (lf 29140078338083) (lf 1135006070465789957) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 8265105214304626065460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 91269531746326) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 118757993938976) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1035951068658057312) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551566) (lf 9298167937122211463254) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13355938164704931299370) (lf 8117288045344570212364) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14026940557) (lf 3408241) (lf 120958090969136) (lf 14026940557)) (node (lf 1482931) (lf 8264925065921484406828) (lf 1482931) (lf 1482931)) (node (lf 135804653068439) (lf 9372063008604333998182) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587504) (lf 7674566188674247294990) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805797005) (lf 95666437734446) (lf 999920076709396548) (lf 10805797005)) (node (lf 2039993) (lf 981880382318821422) (lf 2039993) (lf 2039993)) (node (lf 16980353243) (lf 16845553686) (lf 16980353243) (lf 16980353243)) (node (lf 16577781975) (lf 90169885884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229502117) (lf 126450682937349) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298167918430513791028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 124807723647036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 108861718052886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 7674674281662374150170) (lf 548899)) (node (lf 1384489) (lf 1026938371845161046) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1035945568885194830) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 1044959921408114758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3391829) (lf 8560145024297365651492) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 1117018059967332357) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430928) (lf 8486529214475047567450) (lf 131956429430928) (lf 131956429430928)) (node (lf 8389501029) (lf 107761535320076) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 120958627840056) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 1135001672419491884) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 1022438071088152588) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007219) (lf 990869989521588238) (lf 2007219) (lf 2007219))) (node (node (lf 4228128783) (lf 1135002771930857479) (lf 14899970140) (lf 4228128783)) (node (lf 8389107757) (lf 9371927869829187059758) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098144) (lf 1022435873407041568) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1121531563521802424) (lf 108861583835156) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 90170691190816) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1008926172224684122) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 1135030259721961550) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803303) (lf 16846094424) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 3539291) (lf 118758262374436) (lf 774698310208405636)) (node (lf 1450033) (lf 1117019160485757030) (lf 1450033) (lf 1450033)) (node (lf 5570600981) (lf 8855464099248444571744) (lf 5570600981) (lf 5570600981)) (node (lf 7584211023) (lf 81373390077966) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 138547391594503) (lf 122059749982268) (lf 2214797335)) (node (lf 12819259559) (lf 8486511174787770613804) (lf 12819259559) (lf 12819259559)) (node (lf 1558296054712647706) (lf 138003608616974) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 8121131061) (lf 8117504219226196017166) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813457) (lf 1026919680013271092) (lf 15100813457) (lf 15100813457)) (node (lf 104465954111648) (lf 9150666020136072118318) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976446263456) (lf 1022413883576811558) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105000128732) (lf 84672461881366) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1237127) (lf 3227961) (lf 7969849211738563002400) (lf 1237127)) (node (lf 33538124898341) (lf 1135026961187028999) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094292082700) (lf 1144052852273938510) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9150666052579047833768) (lf 6493920523659648335884) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731789) (lf 3424615) (lf 14899527718) (lf 2214731789)) (node (lf 11879686313) (lf 1135043453861691399) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713788950) (lf 9298194966416557129828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 62129856913489) (lf 7231817309306648477710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416458905) (lf 1035922481355735084) (lf 118760007204926) (lf 12416458905)) (node (lf 1405154423310975000) (lf 9372026947921477763116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510321755) (lf 1044959918052671508) (lf 6510321755) (lf 6510321755)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894341157) (lf 1144013269854748677) (lf 55528894341157) (lf 55528894341157)) (node (lf 827461) (lf 9371909858729212428340) (lf 827461) (lf 827461)) (node (lf 130307766132933) (lf 11811971120) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293443) (lf 8117396137233185439766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384583) (lf 3293511) (lf 127554087092256) (lf 1384583)) (node (lf 1062946280693907620) (lf 1117015860944044037) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465225) (lf 9298185951520720978006) (lf 5436465225) (lf 5436465225)) (node (lf 1941707) (lf 7674584201973245181964) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 882806686598266936) (lf 7674638256168252850316)) (node (lf 1466515) (lf 9297942734051098345516) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 9372081028500401651824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 87970459942926) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14832328845) (lf 981880382318559237) (lf 114362497499206) (lf 14832328845)) (node (lf 12416622745) (lf 1080959575597367342) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 1022435873004388378) (lf 140202833862875) (lf 140202833862875)) (node (lf 66528440295481) (lf 7010591491709087449108) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526040113556504708) (lf 131950321729614) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 9150611980239078457396) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563297027211302) (lf 811068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 999920073622388758) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 7969849208440028119066) (lf 1335429)) (node (lf 7046766631) (lf 1080981565829988357) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 1144031961552699470) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 1022438075651555408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3359063) (lf 8117450188125295378468) (lf 13624254603)) (node (lf 97318524477583) (lf 1135032458745249797) (lf 97318524477583) (lf 97318524477583)) (node (lf 712787) (lf 9371972930014716657754) (lf 712787) (lf 712787)) (node (lf 8389500973) (lf 114358605185036) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147925139) (lf 3473789) (lf 936853181466918972) (lf 12147925139)) (node (lf 1098979476296319140) (lf 8855401020266358947884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043033) (lf 1022398488803180558) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023603) (lf 7305766415188206534670) (lf 2023603) (lf 2023603))) (node (node (lf 4228046863) (lf 1144009971924451374) (lf 4228046863) (lf 4228046863)) (node (lf 516143) (lf 9150593962542034059310) (lf 516143) (lf 516143)) (node (lf 123710025212121) (lf 15235022880) (lf 123710025212121) (lf 123710025212121)) (node (lf 2072827) (lf 999920073488171028) (lf 2072827) (lf 2072827)))) (node (node (node (lf 303109) (lf 3522863) (lf 7231916398394055458848) (lf 303109)) (node (lf 15637881001) (lf 1035947767908483077) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 1117018059967332430) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915945) (lf 15235514460) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723147) (lf 3440993) (lf 6789194543922755797030) (lf 5301723147)) (node (lf 62125695672361) (lf 1135033558995271782) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241689621) (lf 8855473106447699329120) (lf 6241689621) (lf 6241689621)) (node (lf 7449927727) (lf 675618013457858574) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 810742499852582956) (lf 14496235580) (lf 3825410069)) (node (lf 16577454247) (lf 9371954890327439704108) (lf 16577454247) (lf 16577454247)) (node (lf 122610379350171) (lf 16845488142) (lf 122610379350171) (lf 122610379350171)) (node (lf 958565) (lf 999917874062229518) (lf 958565) (lf 958565))) (node (node (lf 2617548835) (lf 1035926879268028468) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 9372062977818008420398) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075)) (node (lf 1720444884563640382) (lf 7231844335302459260950) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 204805) (lf 3391803) (lf 7674728328156437577760) (lf 204805)) (node (lf 33538393350157) (lf 1144034160575987719) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285802430476) (lf 8855419057754612645974) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 893003) (lf 999880490532110348) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3359083) (lf 11811651632) (lf 5436088337)) (node (lf 132503030833297) (lf 1144050653250650119) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 9372026978707803340900) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992432) (lf 999883789201260558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 1116987274514333740) (lf 127556100358206) (lf 1269787)) (node (lf 1405189058262794264) (lf 810743595673223214) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389369947) (lf 1022405086409916438) (lf 8389369947) (lf 8389369947)) (node (lf 7986798679) (lf 999887088138846228) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274414894044227608580) (lf 119852807864325) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 8855419039062914973748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022424879901212728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 122055857504278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3440973) (lf 91270471270436) (lf 1384581)) (node (lf 1062946280693858444) (lf 1135030260326170720) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958091) (lf 90169349013516) (lf 1958091) (lf 1958091))) (node (node (lf 3422724115) (lf 3424627) (lf 12348522552) (lf 3422724115)) (node (lf 33538930286629) (lf 8264952087519248678956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 1022401787203895308) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 7305649321597894688782) (lf 958515) (lf 958515))) (node (node (lf 14832279693) (lf 1035923578652311557) (lf 120959567364166) (lf 14832279693)) (node (lf 4228358195) (lf 8043744282121173909550) (lf 4228358195) (lf 4228358195)) (node (lf 123160269373654) (lf 15234973722) (lf 123160269373654) (lf 123160269373654)) (node (lf 13872496543863466033208) (lf 882786895388966932) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 56628003266595) (lf 136348502523982) (lf 56628003266595) (lf 56628003266595)) (node (lf 1035945575395639430) (lf 9150620987438333214772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 936853182742134846) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 6125039693076896153626) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 8117288053041151606810) (lf 548869)) (node (lf 11342766243) (lf 139646433083397) (lf 11342766243) (lf 11342766243)) (node (lf 7047028807) (lf 9372026952319524274228) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 1022431477776384068) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1384601) (lf 3440975) (lf 8560118002699601379364) (lf 1384601)) (node (lf 34637904994343) (lf 1035953265466703877) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 9372081014206750490710) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 7674674273965792755724) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 3408249) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967257) (lf 1022418279878557708) (lf 8120967257) (lf 8120967257)) (node (lf 811059) (lf 91268994875406) (lf 811059) (lf 811059))) (node (node (lf 120956615032972) (lf 1080959575597105159) (lf 999920077514702928) (lf 120956615032972)) (node (lf 1414164371881738282) (lf 9298122879135705120814) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (node (lf 136905775325369) (lf 9932603412) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597575) (lf 3211559) (lf 999920073890824218) (lf 1597575)) (node (lf 7046832169) (lf 1117010364258517078) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1117012562409111630) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 16846028880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3277145) (lf 7969930278730879074340) (lf 13624369291)) (node (lf 105015105872015) (lf 1144039658604183652) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 9150666044325327929434) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 14899314700) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838659603) (lf 3408255) (lf 972885277557686332) (lf 5838659603)) (node (lf 12416606375) (lf 8412697176895033917484) (lf 12416606375) (lf 12416606375)) (node (lf 1117015867454570648) (lf 1022413881966198798) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859763) (lf 104463134605326) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 981883683739484212) (lf 1318945) (lf 1318945)) (node (lf 2089151) (lf 9150611976940543574062) (lf 2089151) (lf 2089151)) (node (lf 123710025113761) (lf 124805576097828) (lf 123710025113761) (lf 123710025113761)) (node (lf 1711436585663037500) (lf 6125012669280108625942) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1613957) (lf 3375413) (lf 999900283083882528) (lf 1613957)) (node (lf 11745468587) (lf 1080983766396960858) (lf 11745468587) (lf 11745468587)) (node (lf 5033730061) (lf 1135033558256894030) (lf 5033730061) (lf 5033730061)) (node (lf 136904835899561) (lf 5903597691702104670220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95667176464518) (lf 3391845) (lf 122056931246118) (lf 95667176464518)) (node (lf 11216124826914660876304) (lf 1135039055815114759) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308438262308438036) (lf 9298240000213807661152) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17114734831) (lf 7969669057857863204878) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893333) (lf 981879285692973100) (lf 107764890763326) (lf 10268893333)) (node (lf 1107989974287270038) (lf 9371972904725949218860) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 1022418280415428628) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712114357) (lf 127552879132686) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476983971) (lf 1116991672560844852) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1116991671688085556) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 124806381404208) (lf 1859747) (lf 1859747)) (node (lf 1148555360443678942) (lf 87970996813846) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598033) (lf 3178813) (lf 8117504229121800667168) (lf 598033)) (node (lf 90673421184014633310388236) (lf 1026943869403299936) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61028197523471) (lf 8486511197877514797142) (lf 61028197523471) (lf 61028197523471)) (node (lf 811083) (lf 6051252709085342334988) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 3539307) (lf 108863462883376) (lf 14026940559)) (node (lf 434227) (lf 6641611587432091074604) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057660081) (lf 720654009731645454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 1144008871808172039) (lf 999913479639531588) (lf 14698111115)) (node (lf 16711622837) (lf 9297969756748374245422) (lf 16711622837) (lf 16711622837)) (node (lf 1024093) (lf 124809469149206) (lf 1024093) (lf 1024093)) (node (lf 17114783975) (lf 8117306064141126238228) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 125351037091845) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990211) (lf 8486511179185817124916) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003056068993060733092) (lf 15235219512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 999903580947726358) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3408159) (lf 91269800181786) (lf 286731)) (node (lf 15503515811) (lf 981902375437156438) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 981902372551442510) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 1022435875957178438) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3244369) (lf 936838887815741476) (lf 1138699)) (node (lf 34637770711055) (lf 1080989263820882020) (lf 34637770711055) (lf 34637770711055)) (node (lf 131956429430984) (lf 9150593986731289870426) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389533805) (lf 104463000387596) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3506553) (lf 114361557975096) (lf 14161207443)) (node (lf 101716973740181) (lf 1026915279751987244) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 1022425976460066828) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056437) (lf 101164599672846) (lf 2056437) (lf 2056437))) (node (node (lf 4228128795) (lf 1116988374160179246) (lf 999920078051573848) (lf 4228128795)) (node (lf 1414164371210584090) (lf 8855419035764380090414) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (node (lf 136904835801273) (lf 999906879348441108) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3457325) (lf 738678303845810208) (lf 1335443)) (node (lf 12416524455) (lf 1135024762902249558) (lf 12416524455) (lf 12416524455)) (node (lf 745547) (lf 1035951066443415630) (lf 745547) (lf 745547)) (node (lf 132506789404901) (lf 1044959922616074328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 8117540260117842952228) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 1080990363466727526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380672499858) (lf 9372063002007264231514) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1957999) (lf 5903624714399380570126) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 3539327) (lf 13288128572) (lf 963853893275631750)) (node (lf 16577454265) (lf 9298140892434703007788) (lf 16577454265) (lf 16577454265)) (node (lf 1794139) (lf 1022431474152505358) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 999907978457432078) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319065) (lf 1008905279020367879) (lf 1319065) (lf 1319065)) (node (lf 12819308705) (lf 9150620984139798331438) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 1022431475628900388) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088509751603462204) (lf 7969687076654419230742) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 319495) (lf 3522869) (lf 122056528592928) (lf 319495)) (node (lf 783720904639398026) (lf 1117012563415990362) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6241787917) (lf 1144046255204073550) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579048063144) (lf 999877191997177868) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731791) (lf 3539301) (lf 108862791794726) (lf 2214731791)) (node (lf 11879702697) (lf 1144046255808168048) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 9372081019704308629600) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 5903651735997144842254) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 1026915282100977708) (lf 114361960628286) (lf 10805780629)) (node (lf 1515577) (lf 9371981911925203976236) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1022435872601735188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1135043461982748852) (lf 82473304375316) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29140078370853) (lf 1135006071070359604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022435874480783408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3162439) (lf 999920074293477408) (lf 1106053)) (node (lf 97318390243469) (lf 1080987063388209157) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 9371954913417183887446) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958125) (lf 87970325725196) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3441009) (lf 14899609648) (lf 11879587985)) (node (lf 12148170915) (lf 8412499018511429255212) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 9372081023002843512934) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 7969714093854136991758) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832378011) (lf 95666571952174) (lf 120959433146436) (lf 14832378011)) (node (lf 16711622825) (lf 1008901980485697582) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 1022405086678351898) (lf 16980386013) (lf 16980386013)) (node (lf 2023655) (lf 91269397528596) (lf 2023655) (lf 2023655))) (node (node (lf 6641602578041397330052) (lf 126452763508814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427854647335) (lf 124808529051708) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244301) (lf 8117504223624242528278) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 101165404979226) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1035945568885194757) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 1080981565829988430) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 15235334214) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9597722763) (lf 3424597) (lf 104464611000356) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1117018060839911524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898621072) (lf 8855464095949909688410) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 893029) (lf 999907978323214348) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 3391869) (lf 14899675192) (lf 1220629)) (node (lf 134702591025301) (lf 1144008871808450604) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930391) (lf 1044959917515800588) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056439) (lf 122055320633358) (lf 2056439) (lf 2056439))) (node (node (lf 1812127759) (lf 1135002772669693998) (lf 127558113624156) (lf 1812127759)) (node (lf 68723570810925) (lf 8412724199592309817390) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401323032608) (lf 1022438072430329888) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9187586568371679461560) (lf 8117504222524730900500) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3440943) (lf 6789149504627947126816) (lf 1089541)) (node (lf 15637749925) (lf 1026940568519524357) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1144037459110920270) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404873) (lf 124809469722716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3318163) (lf 999920074561912868) (lf 1171471)) (node (lf 62125695688749) (lf 1135033558256893957) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241853509) (lf 9150612004428334268512) (lf 6241853509) (lf 6241853509)) (node (lf 7584210991) (lf 5682272792713718054926) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 139647037456389) (lf 13959299132) (lf 3825410071)) (node (lf 12819259543) (lf 8855446056262632734764) (lf 12819259543) (lf 12819259543)) (node (lf 1558296054712582170) (lf 1044959917650018318) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 8389566565) (lf 999913476015652878) (lf 8389566565) (lf 8389566565))) (node (node (lf 1843361) (lf 1026919677798285319) (lf 1843361) (lf 1843361)) (node (lf 12752191664) (lf 9298239972726016966702) (lf 12752191664) (lf 12752191664)) (node (lf 1013430876934635680) (lf 1022418281623388198) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 139105000063196) (lf 6125039690877872898070) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1368199) (lf 3277113) (lf 8117423164328507850784) (lf 1368199)) (node (lf 24741897609229) (lf 1135026961925505114) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688330010636) (lf 8265123247394833252438) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9150666052578913616040) (lf 666609714691473420) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473613) (lf 3457383) (lf 127554489745446) (lf 3288473613)) (node (lf 132503030833321) (lf 1135043454599921784) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 9371981942711529554020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 62129722499121) (lf 7674539167076483022862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563942553) (lf 1080958477495304236) (lf 120959030493246) (lf 14563942553)) (node (lf 1405189058262892584) (lf 9298276000423524368428) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510321755) (lf 15234924564) (lf 6510321755) (lf 6510321755)) (node (lf 8121147479) (lf 6789122476433113088020) (lf 8121147479) (lf 8121147479))) (node (node (lf 88253503491431971867082756) (lf 1144013270325116980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 8265123228703135580212) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 15235153968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646727) (lf 3342663) (lf 747687702123823140) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1117015861816655968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 9371972927815693402198) (lf 6510223439) (lf 6510223439)) (node (lf 1941675) (lf 7969732107153134878732) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3539313) (lf 936849882932019256) (lf 1204243)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 9372081032898448162936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974965) (lf 6125057700878335901710) (lf 974965) (lf 974965))) (node (node (lf 10805747853) (lf 1008901983103090734) (lf 999917877820325958) (lf 10805747853)) (node (lf 16711622837) (lf 1116988373153202222) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 1022438072027676698) (lf 140202833862871) (lf 140202833862871)) (node (lf 66527500640313) (lf 7674674278363839266836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526040113757855876) (lf 131950455947342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035937878814244998) (lf 9298185932829023305780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 1859644) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 120956346138646) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 999903581216161818) (lf 1597573)) (node (lf 3288670245) (lf 1080981567239487574) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1008926169741606990) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 124809469624400) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3408215) (lf 999906880422182948) (lf 10403045515)) (node (lf 131403519221927) (lf 1135032459349426276) (lf 131403519221927) (lf 131403519221927)) (node (lf 745555) (lf 8855473103149164445786) (lf 745555) (lf 745555)) (node (lf 892973) (lf 8117540246923703418892) (lf 892973) (lf 892973))) (node (node (lf 12147957909) (lf 3506557) (lf 972881979022753852) (lf 12147957909)) (node (lf 1098979476296319124) (lf 9150548925446248644652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 1022399588314824718) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056419) (lf 7674701296663068655630) (lf 2056419) (lf 2056419))) (node (node (lf 1288063580436119574) (lf 98964972617780) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8523341871) (lf 9298167915131978907694) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212113) (lf 16845635616) (lf 123710025212113) (lf 123710025212113)) (node (lf 2089211) (lf 120956211920916) (lf 2089211) (lf 2089211)))) (node (node (node (lf 565253) (lf 3211569) (lf 7674638256163890004000) (lf 565253)) (node (lf 1400875) (lf 1035947769988956250) (lf 1400875) (lf 1400875)) (node (lf 119860392116362) (lf 1135032458745249870) (lf 119860392116362) (lf 119860392116362)) (node (lf 136905372803301) (lf 16846127196) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3473761) (lf 8560081975002093977638) (lf 5301985295)) (node (lf 62125695672337) (lf 1144040757645852677) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262711205956) (lf 9150621011627589025888) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8523735119) (lf 7010438366023221690382) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893717) (lf 810742494416699399) (lf 122060555386940) (lf 5972893717)) (node (lf 16577454231) (lf 8486529189186280128556) (lf 16577454231) (lf 16577454231)) (node (lf 121510733439179) (lf 1022399588717477908) (lf 121510733439179) (lf 121510733439179)) (node (lf 7852564533) (lf 118756785979406) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 1035926879402246196) (lf 2885984291) (lf 2885984291)) (node (lf 12349472928) (lf 9372080992216517935150) (lf 12349472928) (lf 12349472928)) (node (lf 811043) (lf 1022438072832983078) (lf 811043) (lf 811043)) (node (lf 210015244697662) (lf 7674566193072293806102) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 335877) (lf 3440955) (lf 8117450185926272122912) (lf 335877)) (node (lf 59927477755949) (lf 1144034161180262490) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523139655) (lf 9150566962934502342742) (lf 44535523139655) (lf 44535523139655)) (node (lf 892971) (lf 81373255860236) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3391851) (lf 7969849220534656024624) (lf 5436219409)) (node (lf 16174686377) (lf 1144052852273938437) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 9298276031209849946212) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510795824) (lf 84671925010446) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 221203) (lf 1116987274648551468) (lf 8117459212916736180292) (lf 221203)) (node (lf 11511308765289616048152) (lf 8043591159733843034158) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369947) (lf 1022425977131155478) (lf 8389369947) (lf 8389369947)) (node (lf 17114800375) (lf 87970862596116) (lf 17114800375) (lf 17114800375))) (node (node (lf 125905424130211) (lf 119855693643854) (lf 125905424130211) (lf 125905424130211)) (node (lf 125357547602052) (lf 9150566944242804670516) (lf 125357547602052) (lf 125357547602052)) (node (lf 134705543946405) (lf 1022425979412856888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 10066821142) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3457357) (lf 792723698397610020) (lf 1646725)) (node (lf 1433647) (lf 1135030259721961479) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 9298239994716249522262) (lf 6510223433) (lf 6510223433)) (node (lf 1958059) (lf 91268860657676) (lf 1958059) (lf 1958059))) (node (node (lf 5570207763) (lf 3473779) (lf 7969849224932702535736) (lf 5570207763)) (node (lf 33538930286613) (lf 8412526040109193527340) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288983) (lf 1022405085738827788) (lf 6510288983) (lf 6510288983)) (node (lf 974947) (lf 7674584203072756809742) (lf 974947) (lf 974947))) (node (node (lf 87971266199692) (lf 1035923580733145134) (lf 14899789894) (lf 87971266199692)) (node (lf 4228358187) (lf 8265105211006091182126) (lf 4228358187) (lf 4228358187)) (node (lf 1144037465621479638) (lf 16845586458) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 113643491687329514818043960) (lf 936830091722719252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10846892702916925472774) (lf 138546787237893) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 9298194940028278063156) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 972881979761164350) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 7010483408616565243930) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 999887088541499418) (lf 155655)) (node (lf 11745435815) (lf 139646903238734) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 9298276004821570879540) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 1044959921273897028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3457359) (lf 101166076067876) (lf 1646745)) (node (lf 26941189316623) (lf 1035953267547095140) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 8412724223781565628506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224444023323630321834) (lf 101164465455116) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 3424633) (lf 107764488110136) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 9371756731943835041836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288921) (lf 124803965485068) (lf 6510288921) (lf 6510288921)) (node (lf 679987) (lf 7674638246268285353998) (lf 679987) (lf 679987))) (node (node (lf 120957017686156) (lf 1080959577141149742) (lf 120960238452816) (lf 120957017686156)) (node (lf 1414164371881738266) (lf 9371909855430677545006) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 53332555800657) (lf 124805307662368) (lf 53332555800657) (lf 53332555800657)) (node (lf 136905641238745) (lf 8560145015501272629268) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1204363) (lf 3309863) (lf 14899429402) (lf 1204363)) (node (lf 7046897705) (lf 1135024762163740677) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 1135026961187029070) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1022438076188426328) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 8117504231320823922724) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1144039658738401380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 9298239996915272777818) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 127552744914956) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 3441023) (lf 990899676335603772) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 8486484153190006341676) (lf 12416606359) (lf 12416606359)) (node (lf 1117012018962432152) (lf 855762001170251790) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1728691) (lf 8117450176030667472910) (lf 1728691) (lf 1728691))) (node (node (lf 6509830169) (lf 981883683873701940) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 9298185929530488422446) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 137999715631140) (lf 123709890961617) (lf 123709890961617)) (node (lf 1711436585662906428) (lf 7010456384819777716246) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1105927) (lf 3391797) (lf 101165807632416) (lf 1105927)) (node (lf 11611234467) (lf 1117012562409111557) (lf 11611234467) (lf 11611234467)) (node (lf 6241787973) (lf 1144040757645852750) (lf 6241787973) (lf 6241787973)) (node (lf 136905372803273) (lf 6051171644292049518604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95667109314694) (lf 3424613) (lf 11140562982) (lf 95667109314694)) (node (lf 11879702701) (lf 1135039056553410672) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711091220) (lf 9372026976508780085344) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16175194287) (lf 8117243010447808053262) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780631) (lf 1008900880973791237) (lf 108864402407486) (lf 10805780631)) (node (lf 1107986675349635222) (lf 8855473077860397006892) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675210) (lf 124804502355988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549861) (lf 5682272796012252938260) (lf 16980549861) (lf 16980549861))) (node (node (lf 8338730055520019054755) (lf 1116991671687872519) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1135006070466002996) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 138000520937520) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678910) (lf 90170020102166) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598041) (lf 3244349) (lf 114359947362336) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1035951066443415557) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551622) (lf 8855446079352376918102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811051) (lf 7231844329804901122060) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3285391) (lf 114361021104176) (lf 10805715085)) (node (lf 417827) (lf 783720898397323308) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 9372026979807314968678) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 7010483402019495477262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119857170497674) (lf 810743599364210734) (lf 114362363281476) (lf 119857170497674)) (node (lf 1515689) (lf 9371756733043346669614) (lf 1515689) (lf 1515689)) (node (lf 139103322218715) (lf 1044959918186889238) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114783959) (lf 999889287162134548) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692598437) (lf 125353251864654) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 8855446060660679245876) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 16845832248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 104463671476246) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 7674638252865355120666) (lf 286739)) (node (lf 15503581351) (lf 1008923970718318597) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 1008923970718318670) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 1022438074980466758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3260753) (lf 122056797028388) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1080989262411497479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329702032) (lf 9298167939321234718810) (lf 123159329702032) (lf 123159329702032)) (node (lf 925805) (lf 7969876222341210996748) (lf 925805) (lf 925805))) (node (node (lf 12013756563) (lf 3187075) (lf 118759604551736) (lf 12013756563)) (node (lf 99517816152213) (lf 1080958476085739564) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 1022431474018287628) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007267) (lf 855761998687207438) (lf 2007267) (lf 2007267))) (node (node (lf 2214780943) (lf 1135002771930857477) (lf 120960775323736) (lf 2214780943)) (node (lf 4094074925) (lf 9150566940944269787182) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 1022431475360464928) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1121531563521933528) (lf 8560172037099036901396) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3522861) (lf 7231862355198526914592) (lf 1597587)) (node (lf 15637749927) (lf 1144031961552699397) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 1080987063388209230) (lf 5302214723) (lf 5302214723)) (node (lf 136904835916005) (lf 14496325720) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11610988683) (lf 3473755) (lf 999917875538624548) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 1117019159478976517) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973368901) (lf 9372081016405773746266) (lf 5973368901) (lf 5973368901)) (node (lf 7584211047) (lf 6051198666989325418510) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 98965106622469) (lf 972891874627551292) (lf 1253401)) (node (lf 12416508055) (lf 9371927868729675431980) (lf 12416508055) (lf 12416508055)) (node (lf 51133398278171) (lf 1022435872199081998) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100813465) (lf 1008905281637974068) (lf 15100813465) (lf 15100813465)) (node (lf 12819243169) (lf 9298194936729743179822) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714764448) (lf 1044959919126413348) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 8117261029244364079126) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 581639) (lf 3178809) (lf 10737909792) (lf 581639)) (node (lf 1417261) (lf 1135026961187028997) (lf 1417261) (lf 1417261)) (node (lf 6241689613) (lf 1135043453861691470) (lf 6241689613) (lf 6241689613)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3359079) (lf 114360350015526) (lf 3288473615)) (node (lf 11879702673) (lf 1135043453861691397) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 8855473108646722584676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1144046262788341934) (lf 6125012664882062114830) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12416393365) (lf 1035922479140667397) (lf 8117540274411494113342) (lf 12416393365)) (node (lf 66524279119913) (lf 9150666019036560490540) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 1022438071625023508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 55528357437477) (lf 1135006070465789959) (lf 55528357437477) (lf 55528357437477)) (node (lf 598085) (lf 9150548929844295155764) (lf 598085) (lf 598085)) (node (lf 107598678076773038304280612) (lf 1022438073504071728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195139) (lf 96767089967126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3227975) (lf 120957017227296) (lf 1187975)) (node (lf 130304007577765) (lf 1080987064797626464) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 8855464093750886432854) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941731) (lf 738667308729532428) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3457393) (lf 127555160834096) (lf 14027071633)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 9298276037806919712880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919390896) (lf 8117288046444081840142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094669) (lf 963865983540641797) (lf 14899773508) (lf 10403094669)) (node (lf 16711622809) (lf 1026916379263615022) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 1022408385213284378) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023639) (lf 7231916391796985692180) (lf 2023639) (lf 2023639))) (node (node (lf 8412490009117514285188) (lf 126452897726542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520195) (lf 8486529193584326639668) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 118753900298300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 114359276273686) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 122056125939738) (lf 1138821)) (node (lf 3288670247) (lf 1035945568885194759) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 1117010363385823310) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 16845946950) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3473749) (lf 7674728330355460833316) (lf 10403029131)) (node (lf 97318524510351) (lf 1117018059967332359) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080987069898621072) (lf 9150612001129799385178) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693613) (lf 108861046964236) (lf 7315693613) (lf 7315693613))) (node (node (lf 3556974613) (lf 3416479) (lf 127555697705016) (lf 3556974613)) (node (lf 134702322458773) (lf 8265105209906579554348) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509721) (lf 15234859020) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023651) (lf 9529950222) (lf 2023651) (lf 2023651))) (node (node (lf 4228079639) (lf 1144009971319816197) (lf 15571075176) (lf 4228079639)) (node (lf 1423205656064065580) (lf 8486511175887282241582) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585320401054597152) (lf 124809469231136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1121531562716496056) (lf 114359142055956) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 106501) (lf 3457327) (lf 999890387479085088) (lf 106501)) (node (lf 12416589993) (lf 1026940570734198874) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1035953265466703950) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 1044959922884509788) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154255887) (lf 3375457) (lf 14899511332) (lf 3154255887)) (node (lf 62125695688745) (lf 1135033558861054054) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241853461) (lf 9298185957018279116896) (lf 6241853461) (lf 6241853461)) (node (lf 8523735143) (lf 5903633721598635327502) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 783720902088310828) (lf 990910671452045372) (lf 5972893719)) (node (lf 12013854871) (lf 9150593961442522431532) (lf 12013854871) (lf 12013854871)) (node (lf 12765561280206010400794) (lf 9530269710) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1024117) (lf 114358739402766) (lf 1024117) (lf 1024117))) (node (node (lf 15100813465) (lf 1026919680147488820) (lf 15100813465) (lf 15100813465)) (node (lf 12752191648) (lf 9372026949020989390894) (lf 12752191648) (lf 12752191648)) (node (lf 827491) (lf 855775195309785126) (lf 827491) (lf 827491)) (node (lf 2089087) (lf 720658407778156566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3309881) (lf 999903581618815008) (lf 1630343)) (node (lf 33538393350181) (lf 1144034160575987717) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124504285802479628) (lf 8412697199984778100822) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 909421) (lf 7674512144379207122956) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3506535) (lf 8560118009296671146032) (lf 5435957261)) (node (lf 11879686289) (lf 1144050653250650117) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 9150666049822886068324) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129454063665) (lf 7969687072256372719630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 1080958477629521964) (lf 1044957172092174398) (lf 14564139161)) (node (lf 1405189058262892568) (lf 9372062976718496792620) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 68725987057755) (lf 16845537300) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800679) (lf 720657308266528788) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414891845003001860) (lf 1144013269854748679) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 109964384813188) (lf 8412697181293080428596) (lf 109964384813188) (lf 109964384813188)) (node (lf 134705812644037) (lf 16845766704) (lf 134705812644037) (lf 134705812644037)) (node (lf 3416479) (lf 855766396733718550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3375437) (lf 7674593222366639472676) (lf 1187973)) (node (lf 1062946280693907596) (lf 1117015861950873696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965263) (lf 8855473100950141190230) (lf 7583965263) (lf 7583965263)) (node (lf 1958115) (lf 8117306059743079727116) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3359091) (lf 972878680487854136) (lf 1543675923)) (node (lf 31339638579221) (lf 810742496161595436) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 1022395190134030348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958563) (lf 6789140487533087719438) (lf 958563) (lf 958563))) (node (node (lf 14832378005) (lf 1026916381478387758) (lf 118760544075846) (lf 14832378005)) (node (lf 16711622825) (lf 1135002771931119662) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 138003608715290) (lf 140202699612375) (lf 140202699612375)) (node (lf 13872496543863466164312) (lf 101165002326036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368103) (lf 136347495546885) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 2056252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178773) (lf 14899396630) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 104463939911706) (lf 1138823)) (node (lf 3825541157) (lf 1080981565829988359) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1026940568519524430) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 1044959922079203408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3424599) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 105015240155279) (lf 1135032458745249799) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 118756651761676) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 3539325) (lf 1044939574134423612) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 1022401787338113038) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056403) (lf 7969849201842958352398) (lf 2056403) (lf 2056403))) (node (node (lf 1288063580436119566) (lf 98965106835508) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1040447) (lf 9371954891426951331886) (lf 1040447) (lf 1040447)) (node (lf 123710025212065) (lf 1022408385884373028) (lf 123710025212065) (lf 123710025212065)) (node (lf 2056411) (lf 14899380244) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1155205) (lf 3244337) (lf 96767761055776) (lf 1155205)) (node (lf 3154485291) (lf 1035947770123173978) (lf 3154485291) (lf 3154485291)) (node (lf 6241787979) (lf 1144039658134208590) (lf 6241787979) (lf 6241787979)) (node (lf 132506789388489) (lf 1859806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 96768163708966) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 1144040758115811430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672228290580) (lf 9298194964217533874272) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8523735087) (lf 7231799294908138962958) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 810742499986800684) (lf 14764703804) (lf 3825475609)) (node (lf 16577257623) (lf 8855464070661142249516) (lf 16577257623) (lf 16577257623)) (node (lf 121510733373595) (lf 1022405086275698708) (lf 121510733373595) (lf 121510733373595)) (node (lf 958517) (lf 999920073085517838) (lf 958517) (lf 958517))) (node (node (lf 11208532131) (lf 1080962875541815348) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 981883680853704756) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 210015244632126) (lf 7969714098252183502870) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 598021) (lf 3473723) (lf 107762877497376) (lf 598021)) (node (lf 59926672416781) (lf 1026943867054456837) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523139599) (lf 9298140915524447191126) (lf 44535523139599) (lf 44535523139599)) (node (lf 909411) (lf 8117243009348296425484) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3441003) (lf 104465416306736) (lf 9731956877)) (node (lf 16174686353) (lf 1144052852743716988) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 9372063007504822370404) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 6051252710184853962766) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 1135001673023848492) (lf 999907982081310788) (lf 221195)) (node (lf 1515701) (lf 8264952088618760306734) (lf 1515701) (lf 1515701)) (node (lf 794717) (lf 1022431474689376278) (lf 794717) (lf 794717)) (node (lf 16712130791) (lf 7010501419716539875348) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517413499043) (lf 119855827861582) (lf 99517413499043) (lf 99517413499043)) (node (lf 125357748953220) (lf 9298140896832749518900) (lf 125357748953220) (lf 125357748953220)) (node (lf 9003074085041039229124) (lf 1022431476971077688) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3490125) (lf 96768029491236) (lf 1253521)) (node (lf 26941189349415) (lf 1135030260460388448) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 9372026971011221946454) (lf 7583965257) (lf 7583965257)) (node (lf 1859787) (lf 96766418878476) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 3506547) (lf 8117423177522647384120) (lf 1812127763)) (node (lf 31339638464533) (lf 8486313016404165951532) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901719) (lf 1022407284762116108) (lf 8120901719) (lf 8120901719)) (node (lf 974931) (lf 8560027918612425900046) (lf 974931) (lf 974931))) (node (node (lf 990879889287708812) (lf 1035923580867362862) (lf 127556637229126) (lf 990879889287708812)) (node (lf 4228358171) (lf 8412679163596036030510) (lf 4228358171) (lf 4228358171)) (node (lf 139653010940122) (lf 1022407286104293408) (lf 139653010940122) (lf 139653010940122)) (node (lf 13872496542763149099064) (lf 990873288056471572) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811084653856798556166) (lf 138547391594574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 9371981916323250487348) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1022435875420307518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 7231844337501482516506) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p40256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa2974c75717f619d43368399073a2d8c10792e7858e0aa2927d1c916064b9c604839f0d46300492783a322b1493e5b189c9178a11dc05e9189249e3d0a973c6710cda1da43e248d591e223528e4c68907264724491891325cb1cdc3d251c984820e4c42c892125c630241cf91c907094b8e338866d0ed20e943e352e188562f1296fc92110b24b763dd92db8e020e1296cc39f07094b5e5b1919d17f54b568fb8912a5a71b6c15982a88f531a243d187a90e6a0e4c5f986a716054b461f38e14a59f245c45c48819246220292fc5b924bd4b363ab86b70f714b2e10782aaa59319fc391854ca58f0f9c2f752c581c6030a961c6a10f614b06274834aa57f04840d152bd87421afc49287bea577107c04547e58fca01aa95cc81710a7240442952b7817a3d0a95ac8dd122e220a42bc8b510ad4ace0da85aea56317e432852af8d621ee2956c6c70ddd4aae470866aa5531b143e247b38ace1ecc3888546a54f1d9c3e247d78fae2452952c4770db949b6216869924d91f763ee89130f494a8e49188a8a5431af43df529fa3e6220245fc0bd1e451f663ec88bea47701ac91d835ca34346845e2529d89fa134a292c34d05660eca290c521010e149227bc76f069513c627b871909e14a6e3d1926925331d5c35b87ba8be716e42f952978d321eb639b87aca52b08bc11485e0a52717042e28210a52346c43dc528f836e0da41db525388ae494c43b8703251b1f7446d866aa51719ac489892311b522c63ec88b0a3431a642ae928b0f46244c3ee88a912424682945c4310d7a1bd437c87b9092614c2944c91711554a1e23b8456a50b1ee4249c49311554a0e30585f0a503499c493527f8b861714019527d8eb21ee293dc91b10fb23c443e52798db649de48a891711d549d68d288e8a4c71a4493186db1062248c4745273885a49b2938c49d24df1564298526d924a1f5c45589210fba244c2ae87a30df214c2935c6b10f7549a69258920907702f414a47db8fb620ea933c90911a54996121828ea4c708fc15a828ea4c319f43368272a35f46bc3354291817a0a4292fc3e70be5497646a88f11141496e3e09247051d496633588af11e22382141c65d0cd21b74141846aa4af126c26752558f723022929c53108ae4946454892310ed493e07280c4a49b22a4925c923122520de4788836a493090c1ce82950f82491e41b88f11251491606380c5004e01fc09652438202047a920c36b0f2948fe1ad923d80d648ee42a87e591ce1f922fbc2f30e5204341a2429d80aa17dc14e82108647010c11481bf03e10c6618c8713064548e62518548820b041c0828728a46f018c02e8091015948d63b7812ca4670bac1a2519d8eda4672918c415092148be020814f011517ee2e085fb0d0d48b60df81ef03da48ae3a5831ca45306fc0f7522180ae4882913c5a1091d489602a8245048e08421ecc5bf0b860f62911c22b045209ca910c3c707e50a8e15181c50499487e111835280030034000821f03a948762a28686a437244441e521980ae10640455217a0e61b5c8335215875640fa909c7050e0219ac2f888dd122e234240ec911103921b6487886ca4231e743ae920c90b70e340d1885b122e2032907c85910c21f743ec8913116214cc29a86f90cb61eaa906c6cd074e1f1a905c39b017a067a904c79b0d4a1d1c3d852078f3615b43a087b286ef0ddc1bc808aa40b0dac1d183b6a407108c0455201a4021eac48987dd10b223dc1c286670e11480632c865d0e120e148ffc8fb121221728fec07f0a4547ee43f866b0fb2238a8fcc49b09fa133a8fbc92310b147d68ef858ea3e7248c45b44938fae2492246c48d0106124a8f8c4750856115a8f7c6a904ed47162db873d0d2e47128f6c5b70abe1a541e984c705fe17428f5c8a9093a0f4c3ee88910979479605481c904f1477627e858ea38316fc2ef51a18d7a10c43dc86ff0a6131061ba831c955731046718ce70b0a468467291c123ba479445887d9155547966738c4119c6479464e91e9885a15548f3c1610a6947968d08ce523c71d043cd91e295571d043cd8aab23c715ac3d94aab91961d043cd8aab0f6245046f986890d4a15f4667876107a644ac2e683df0c1210743c751dda34233943a0879b23b215442b58c9d093a10b48ee88a90fba21dc46187b10d121a943548ccf168e16dc1e9845904c217428f0c1610719477e8d288b6a38331046718ce72342470467251dd8aa215ac64e91db885a14c28e0c6f5073e1ef449287d7115647642a8856b2382058464e51d98e82475e3cd87b2a34346843ee891323ab1cdc8e951a1873e24848d051d38ac646f28e8c7390d360e543d251cf8f7a1efc37a86570f49473649291cb922e216a8e4c7010f7946868d087bea38f0b941c251c583a61742620cce70ea20e7c3de89210fba22dc2828c410abe470e23a858ea38315ac8d18c9ca37f0d7c18e51bd8d321e8a8ddc8a911561f743eb8913124a46e63d186570f7146de0b082430a661c1c1c651b58ea20904172838f073e0e148d9c85b0fae24943de51b18cd624948d7c91711b946b639686990f4946ae24e855b0a6146a61e084130e860f6a8d3c161071146964918920a34710b429a51a18d7a31028cfc7d9125546762e086cb041e181a8cdc7690f95466621583e708cd1936121824115e1192e32580890c99) (q (ReplayFast.packedGroup 6 0x45c0218e651b61184610a8dbe822f23744c8932b0e3a2adc03d806d0036084402285df153a234c3858745022e4ccc389807900ee005c021807d06d606d43cb83470182148c2718ef51dfe17ac77d4117822e1c7455b88d30e8a273402285df153a0104036801b008601ec30881d11ed2427c25c90b10f16421410c8e0b20f1045e08b8e651a96237403b801700da03026a5cd4b007e010c72380d31dbd352e01f80431a9539964698745139a01142ef92a91539045e02285df153a234c38e8e650e8a4cc49998117265d3abe1e990a0822f234c3a289cd126609f403b8041006a005c03680430ee20dac0608eaf1dee045c91f5333939a4aa60e9895f05b24aa2998d32b265f23744c8532d8d8a1f1a995c0bd13fd4aa601f80430dd619f413a4e65956e011430783d122e1382e46e82109a9703340658e648e3b234c3858d0b041e1b0c37486eb0bfe005c036801b003a01f434183f31a962b7c38e82d9049a1a1a6a5d2a923e6137419487969a171b0c30049b78abe4772454c8a9124622dc2c748e1a4a2114246ec6c705a21baa38fc2d90e3d234e1b587630f21177e2df85de8e3f00fc021827a8e3b27fc2388077007e005c0368043008a10a4342867b0cfe177c54e85b70e3e18cc373827512be1a5c38e80c307460ab238ec6bd132208fc33588dd122e249438e488591a62424442471f808a19fc2ef8a9d0b6e19ec21486bd0dd60b64168895f13221a5c11f866b11c2238c47888c11252222423383e10e3a1d7c2ff471d93221af455b8757073a1f022efc7430c7a177a341c71f007e010c4db871d0d06352c37382750c6616dc3cf879d0d2a342c5288adf156e257c21682410d6e19ac47088f1115e49c2685c6091a1536ae47888c89a971c7c01f80451c15342e39a8693008200fc02180450b6e1c8438683d30aca17346858d4b1b56231c48489190f56098418083211275382e7128e0b0892346298fc6b70bdd1f8e48087e300d54bfe24392ff00d54c06035930103a94c7646389091231369e0a4808a8e3f26dc98f871f0cf21bbc6d3879f0f3a1c5438682df25ee0ddc3c9851b0a3e4c72991c299042120064878800a643147c045525382a6494a38fc05100ae4c843c6932326561c7a47cc91711f21c22995ce251c2e118469d471f8e3e014c02b871509ea276471984cd1c2d4c8e0298d6aa63f26dc6d393230e2a1c3498f87930dce0ddc7198dd70e3e1c54341867900a6014402a80571ad634ec6e182ab1c2e13d414384cd12e11fe648887f8a647369c38e80eb09164c8a90dc42b08a91fae3f5921b05894ca61c88b06a647171c9918d18a64f01ac056930d0fc14c9640b81aaa6471e7c1ef856f1c16113c71e531fa63e122c720879f0f3a15fa98fc78d0c924c7c9909316a63f4c7c990c05500a61c543908346a63f1e7c3ce808b0a364c762bc8e40a63715642af8c8ea6330b0c1ad8853107d4c5e28f93158916022a989c05300aa0d2a988c73d11f7242447d8708908f245c42347f3921e1fca987c36b0f2549763ad84cf24ba17ba986c9110fd54c2e0aa925381da022a6e3c393072224ea4dbc70d0e2a0dac3c8471d9b4e1c7438a86790e1a4c2c4db863d0dd61ba42ef87910bc208dc07880450116008c11b837505b207b24dbcda70cf24c3c4db82370c921baa6d3c7150cf21c3432386e908421e3a4dbd30f2616369c9888df705be26da6d3d30f26161a0c33c86ef0dd618cc6d38df706ea0e4498649b786ea26dc1bb8391136526de1c889b69b4f11c43cf879d0d06338464c8a9d1542334c04583750d6e03ac2458bf504ee32dc61e8b4303ea10c42aa869d04820e3c6d3925304b2371a987d30b0e2a1c343c886490c8e4c3a988ca9d15424bda987cde71bee4c441c7839105fa2d0c9878d56a6231c8434186790e1a4c3418e804126222a8404592f70dde03bc1de531187260104987894d01164bdc0d883bca61f1a0c16c83bd02ea09da986c9b717ea26cc1c9808b25ee2bf40588276a6171c8438a870d261618f46fb83790f26379c0aa8151063a355c17e8bf5077a0e4c16c8afca6171c54386878f02ae1e42984c3e713d14c1e6be81891ad54c161e684bca60728e451b808aa60320743f052ff8fc6240444642db85b6022a97ec1611af94bee0fb8346a5f3055c04552f785be0b7404552f584820e4c1c452f385964bc636382aca5df04d40a184d2a5db46ac39b92eb8cb61e8a970c38924aa14e296bc4a307920fca124d2c90a9a1a1c25584a90492091c019525590c621ac45951f38f3a1d9436487c691b747cc454489f9212227a3d4d2e10f52301c3508c010d4a2fcc5e284770d661a242db86a91606090433588db124623a436c860b17f6182447088f1125219bc336927307c217fc3a7876524a949ce35984770cd64ad4233524f918222228e4c0f10115248643588628f53493c8e48b030d46248460492730f52246c489891511e2248c48b8887115222e496b8bdd25d310b48f352d7980215cc5f4848d178a11d42ca842b0d66461c235853b03164082939c55d0ac62f742b98be89243472458186a717e616dc3518c010d121ac493987b9124224a449188f111d2221c4708bc5085611dc33586d908ce090c30583e125ad49ce8e48b030d463004358924f0d121d645e792e90f7e2484939892317ba244c2b887a90ac6) (ReplayFast.packedGroup 6 0xe408c45ef8b7217ba0ecc03b03b1075e01d81d683ab00ec0ea40ad806e02b2093c04b024d02fe02480be83ff01340ff4201809a08020fec04d03f9076e01d81da8407013410143eb809e0faa1f6c04f07d90fa602783e88be316e42f84879922e21e2449c9171125231648b88c49183248c46f489b9246233a447c9231135207e473881e8fdf239c3f7484191ce2102438c8e7111d21be47388708fa324043e84805920220123fdc9010ff521ae480886e909b21ac426482f90d620ba408c86b1021228e46088a29133230444c487f918221fa407c8c1101d239647892aa91b323c447748c79212241a424c90910912256484889490eb2424463486990d221d245ac8b511b1210e45a8842904f22d44134821916a20823e7c9110f9d1f3648787cc9047243c411470991fe1c22471c8fd0e11237e47b87088cd7239433547e991c619aa3f3c8df0cd501ae3f4806a8fc31f9c03547df8fc201aa3eac7df00d500563ea80148fa71f4c00a47d18fa200523e7c7cf00294dce1e986950e761164054827903921742431c86310d64dc649687baa5071abc2dc9282a6df0e7c0b083870e0e0e2433487010cc61eec455c925122e22ac29c45cf8b6e173a2e8c5b70ba14d4e02b9352a69f01449a753378b864cda995c79d26554cb63ce932ca58b01449624d0b8b82342a341c79b0d054b5e02b92d6a5e7091497952c38f364b0a953c79d254d48d60299234853b08ac14e52958b7e4a52921c041248549f635e927ca4731e7c91c5229845248a2151c0a3054548363ce920c8423015410843f780ae0fda1fdc05707f50fd602b83f487e7015c1f943f980ae0fe23e4c79d0f911f1e3ce87c68f8b1e743e247cb8f3a1f2a8cdc79d233507be02181ee8a971e7c2a545498f3e15222a7c79f0a9d151e3cf85468a9b1e7c2a641c78b8a071a1e5c5c30795031e02880c68c0f1704303412d80a604b2062c0510189030602880c08187014406140b3807e02ca08fc041023d17862df85e08bcb16fc2f246058b821812301c5c10c0518062e086008bff17042ff41ed808607b20fac04303e907c602181f083e7010c0f943d7808a0f5a1eec04507b90f6e02283da87bf01141ef45e38b7e178a2f3c5bf0bcd1ed63cd87b48f631e6c3d847af8f361eba9aac05126a93eee0218fba8bbf1a7c2ef4eff8d463bfa964c79f25914a4e02a929287b301141ec51a9808a46a29b6c39326d94ad695a866aa6db058490791a6a6d7096c12b8e7aa6d30e849a25367817a0f9c79747cd8f9a00529b2c40125fd4d8e0c58f08a6c3030404f80a10d0d4036806903903163c129afcf45031640a29aec3f70b860f24394535b894a129c0195359a09e44d42c6913aa6af1a0433f80a724fd467e0c38181012e02ca444c6b70be11f0635e846b0f82467c444535581ca4d3a9a9c3c707e94d4638787170f1d4d3e05080c2a69b014402a82aaa0fb1704107907ca6971d0c31e878ea6931a5c0e98262a68f015c27853458d761d5c3e053438b6e16e46695341885611d4235533f8eae1d6463c533d9e4a0a1c865436f86de04a41a347998d7e1adc5d747978f2e1c2c3cc533b8f121e1c0ac5337882e10741e553218a3a4c827ffc14b02921e4a7ddc073004607c2774cee91f7606547ff5005a00a3f040ca8eee822f045c96cc2d106d60e8c1da52cfa34a230a08bc04100863b7c3418117008a177c99b92d926564b3c4b389b313aa1a4c39a933184864cd2967c68325b24cac08b9337008a177c39c92cf0d364cc44bb8aa5047e4cd61ce933aa6631a0c08b933725b24b3c0e9932b266a26641cf9330a66b0e6c02181d321294b3e01f8043266a4cf248ad2cf12294cd61cd9334a5b3045c99b92d8a67b47fc49b5337807e010c8ff8dc6a5b30e6402285df266e1a6c96c8967136608fc39a83a513aa4cee35f8e64a67304ec91f52d986d64b6299bc03f00864cdc8ff893aa66f0e6499ac03f008647fc39c80450bbe24dc4a591c70d261c7a999c71109b61e4a998c0432129211639a86930b6e230c42289130ba20c2425d87aaa65f1cd434987a4a6571d7499652df8b3a05fa416c8f110594b660208043255342447c282ff21f5492e21891aaa38f090c8e3507d8c661d7c685507585660a3a77dc6c30dd53be624f85329ccb1e9492592de910f23c44434859808200fc00c8017030e05f43eec53b02cd1c7e3ee8858822f045c3198ab70c1201142ef8a9d0082010c38f86c71dfe257c168921115be399477a86b70eae1a5c2db873d0b9e230c4918859119e0e8c2f881f7055208f4172838f25b13996020804303a63bd238fcefb0e3e41e44e6471f86d61d8c4c8807b00da045c319801b0422399430480450bbe2a742db873d1df20d0c17182430e3e257c34b838f0b9e230c491885907360e1277cc99100ee00fc00b806d00860ebc13d80c112be0e3c83a907d050e3be28ffc2d904f53bee77d90b185a242161d183b8a0f301040218ede91930c0c425c8c911e2212a77fc03f00860b2c12282749df7010402189911cca3bd402285df153a045c304836b077a1cf42db82b305b2257c34b823f0b9e231c484882b071e098a77bc8c7121220aa732c0410086399477ac9cd1dbf0dd418c4e65808a177c54e81d30e3e257a723c67d0ddd382e41b885e9a9747fc384483191861c764918830822f))) (q (ReplayFast.packedGroup 6 0x23c05f5519812a037c06152dda34a47dc96e55178e4a1c5c1a3551591ca217c49492dcaa271eeca88d1cd0709543e11881f0a4f349e43d1550d8ec60d0aa85c1bb03ae08042e385e90ca14aee02292baa5ff10342c680db25fd54262ed83deaa0f02540595505842e0802a81c4a309e5243646387789147228c48655018cae1eeaa7fc77b29fb230448154fb819e033481e4ee381b6034477152e58d364b92a7cd35b09e553de3ab9299250223f2a7ac72709e553ce1218292a9e3231c49354ef83760752a76c26d03dd53ae3df91df0b2953a63048796a9cf126c46054e587c211b2a71c49b0981538607080c4a9bf04643fc8802a9bb085c9b054db8d7e1eeaa6cc1951dcd535e48d94d5817a1b044439340a9a71d643dd54d18e5a1e9a9d9c7372765533e34a947ca99b1fbc3fe54cb885a1162a64c7510f79531e3b19456a98b042409654c38d2651c2a60c23f28994ec61b293b0a97f24ac48e87bf0f7a195c37a87a2a97b090c8d3541189f65042a5dc75128e152e645988b1124224aca5754b78d521ec292dc6bf24b552d60e9873d0b9d52ce334838ca9630e843de54af873e1efca56c7bd0cc61c041c654a78742529a915c35f05d648aaa55c7010f7552a61c891c6a94f1afc3df53b185d64ec2a52c35f076d528e1b583b6a9431da4906549f86d61d043c9549d8ea623eaa4dc7490f6152661788210a92f0e6c12191e0a92b0e6c12188b312424782a49c2eb06ca0c6aa48c24504ed523e12282aca91b1d2c394548b856652260d283b2a90f05841c5548583be0842a41c39116c152060e98302a8ff1a4c34d8b3ea8fb0f4c2e8547b83d60c82a3cc475178551de21886c108dd51d605e842b052a51ce3ed866aa7771d2c9dd54718f4651be93487bca8db1dac394546b8e964702332c6650a61514e39c869b28a551a6449889ca8cf1d743e45465812a00caa1ec6cd2879518e34d87a2a8c31d7c303545f858e0ee2a2ec76128ad516e3ae9456a8b313fc26954578e8a0dd43c9545583d61782a29c3950f5549c63609270a8a31824300544f8e721e9aa26c0bd0d820a4a7f0c189031a3f82a25c089010a14aaa24c0bd0d824d0294ec49b2539511e39691d298831d1462054458d0a09daa21c431017a1b04235544180fe125aa1fc11502f950f61d387caa7cf126c9f354298d7a4a8423a9429268150ee3fc87dea87307aca1bc6a70bcd50d603f852aa8671cdc8e99431a49a48b2a17c24105ca0e2aa16c6a90f5d50ae24d84bca853064c2ca5427912a231c47d84c105ee1dea8ddc7510e5a46eaa12c7d70f45508e34987350f45508604f80c6a83f077c1395413893a504a8dcd1b90b2550763b2941b8d921f12a0cc73f11f5504e39b855b23774bb48dd8531124a504aa0bc6890f4550561ba8790a37322e445b87d7234a46e2a09c6610f715046304878e911f0f4c34a873b093612f444b88911b56223c2e684cf281f18241f085fea81b22c4299540ba4d21e92a04c1c303d9501e44c891ca80b0b941c893fca8070f041f954018ac6474c23a9389a71224729ffc18909a54ff63d292d5070d4fee34a84fd0e76126c2af83d3097a114443e8896a7f31cbc24f84ff27a54fde36487650c0e17fc1178654a7eb1c148f053f3836616d29f8c1891fcd4fbe1d391f2a7db419c83184611de54fae0849234a7d306d42d953e789fe133a9f2c6a50e8e1eba9f1c72f0b994f8648493df8eee4f7644d8902a7b70dd43cb53d9a0d6418c2668fc4a7af0e7c17287bb11f224929eac34d06354ebe35293aea7a70f4c9ba53d1813a03029e7c74126fe10943c953cd8fae24129e5c0bd1e594f260ab852aa78f1cbc306877891af10c424f88d111ae4a2492788a30a7211bc0ca84d4a78b210c3f053c384361f8a9e0c09d018d4efe839906b0eea411a161c7e110860b0a9dec60d263f1a5498f53758ab24dd491653bb83d60c6a9dcc925251248b29dbd25d232d4ed692687aaa7671a6c3d552eda5121f5c97653b18e8a0c72400c12710021f529d7c74723814eb604e92c4a757027406153a984824b829d3c2cf059a022a9d2c55523b54e763a386a527394e8e172838ca74317349cfc4bd1132232a9cec56b0f5d4e6e2af858ea7331d9c9065397a49a1e9a480c47512014e1e34c855d270e4e5692687a2a72703940625391910e22ba9c7c50123214e3628285530b1d4e2e26e8528a7131f642c751dd8ac247729c3c49f0aba476a9c2cef303223b2a9c1c223247d4e0611881f4a6ff1d043c8537d8472193a9bdc49d26f310c4298537785ae0b4c0455375897a4db644a88aca35722c48d553658e6214143bb53618fc2210c16253338d32158c94d53238ae2128c2a3531f87a6173298bc6930f554b1e2808776a557090c1c6527381c60312938c23f11c9498e86885eb22ed497688a87752321494e09f923ea493048c09287cd0fa9491627f8776a45b10b49385227809e4d92124c79f04914856215927285071b0414151b7873646da8f6c73d23d947fe120936ca33301449b049238b72497248bc489262d244615a9262921f010c91649098eb64b1a3d9c79f0f65241e35f924892031ae48cc48898b7222221b7c76106dd23fe38c933291fb16e498f48f78d4647fa478c055264523be11b925291cf014c92248df8842489a467c3ad242917362db85cc8233) (q (ReplayFast.packedGroup 6 0x5926354870f0f61591e17e813b023159161138352ac87236445756418b7e170470fcbef17e6184c5f84e07903a381642883529b3f381470384071c3d18466cf86111b5d58fe18094eeac7b050409c8d4cac771a04b1c87230e4a16fc3878055064649fc18e832f022558ae06f962aac73010c01f8278ac6f1f943ba885506b958d60699633812202b2a87c5bf0b8a543ab18c1510a55589606787e49a8f58945fd4d41ac62351c17d8d40ac630bf417f8da49b3f088410d8d9e9c0b103c2058e04a60306ec980562f81a6036c687562d8fc61f7c3f6952b8ff254aa6edc3111bb5348e02680491a4558ae04a80c0ac5358a46e882171b7d58a6112821b1b65585e20b9616ac4f055c20b852aaaef239442f838a9bf31a2cabb4d499a9212e46fc56258c1630026efcbf10c1a2fe26edc5bf0b8a38aa682cddf1bb611246824d8b8b96362a6aec04f00963572b11c0d926c1588638b87230b82170c1fa84f4ac3f390c71887751bc958762128650a7431a541e993a0ac37382425c8e30ac3322d43f056178b82170c26e83f6ac2b38c4711858d1b350b5616a823b0dd5584e20d955094d316fc2e0807d00f600fc3278a68ac23368c2e58dda94d316fc2e0804514d22984537860b1c6e34542278e06ac1f4f1415f560d86460aa2a92c49b27ad5156075848ea6bb208c3ea4e2b846607c2708c73d0b960c0a6b2ce111c5613346b252b185961baa8d4c4230dce55524e3c16502c600ca4dac6b10ea21eea2ebc74b28a913b60878166862f012c18b8eca867f19b433a82ac866f1a9c8e04317809a3c140278f2f066e0cbc786833f0e8a1d2c2768f3d0bae10642098f45062e3caa2ebc74b0e8a0134782804f1e5e17f479589c71e8a0c5e4da8f0109720c5c75944ed8296138c20b8526867f0134782832f1e1a0cdc0278f2f2c123acc2768f3d0296138c20b852723521d0c3c38f2b06460cfc7a244edac123acc0278f2f09723cac20996091d660cdc0278f2f23520f042fe85d709da3d1256dc0ef091d271e11792b0936b1dd42e58a968bfb0f041ed44ed866e0134782832f1e1a1dd44e384b905fe3cac78085dd07b50cfe78082ff0b9626d219bc04d1e0a013c7978d3b0bfa052c27184170a4e014c19f8337065e1e442fc935c89cf139c27687288bfb0134782804f1e5e34ec69c85fd09ce13b4a92498b902a1fe408c45fd9e7a0134782804f1e5e58342fc85fd1e8a0ce4197820f1e4a47cc786877513160e8456d560d809a3c140278f2f1a7634e419f83370e520f241fd45fd8bf217f43c7560ba46a5492b04c1452485581e0df81ecac0b179c11a91c0ab1b1cbcac6560381de03c41dc560181c24f42affc49f0a7157f62d981b7037257e432395fb8de20ec43cb55f986ee022c3248796abef0b64375557baaf6240aafac23303e957ce01681f0abe31a84a4d55efa8161ee2af6d5ed0f2e147428f86f3a5ee1bc6379866d0de157b624585a109120ddc3cb49098b722422af5c74125853b960cd8ee4abd3051c09655e7a49a14daaf2c8a926f1578e3d195e1a79a1ddaaefc5770f955776ae186d8a7c31acc2dc861327c1576e44d8912abb3246c46c86d8abaf128c27753258fc64c92aeac42b08cd574e30c8776aba30bec2e755cf924e231c3bb55cd8ae248e2ae5c2110685572606a82bf015a4c3441e558bab161ddaae3c77727ba17ba258c7bb0cc60e12182c849118e23ec18284b10ef557163bc95c3918e23b2ae0c62d0d861ba2adfc6c5254d238e47288e2ab7b53c43dd55bb8a2a1e4aadccdab115d56de43f88caab6b0bdc46055b38ae61f12ad8c23503e956be20f83dea133426c25b9098ab5b107c1ed55ab8c5e1e52ad4c3e724fa24a4ad3c88708cd569645d858eab470f9c49155a18f3a1da4acfc2eb0e515676358868f09021b62acdc241070956663b68728aaef1ac43a886192aee1eea9eac929124e36ac46385cf0ef207249ea55978e360c6aac1d583125156562b884eeab2707ac3538272918b23144755591921a249aac7c6190b9e562c3bc558d8c321732ac5c8c5120956268d287baab0f20bc47a558585de046c18e558391b21b6aac0c7190f2955fe0909232aafb1d8c1b29232aaf746943dc55798e720e443d254558d4e5152abbd2750db155d62b095738e6e1e8aab8caab197555b6ab685530ac22cb2ab7c649022e022aab6cb230ab62ce23c0c7870f021ca2ab5c2ff03a955a6086810b0e51559e36582a8aa53052ca9454618c9e518432a556582320d4c42b87fe83ff17ac0ff5563904607f413e80c0aac30c4408f55498f1a5524aafc69f0ca155762d386eeaab71d2c2f3480b90d2202aaacc6c90f95555e2c69190aaab03c424b555380fe14a2aa8c0eb0929553e20c83f8aa9b0554294554b8dae465aaa4c78d0ca5551e0bd8278a4f31a3493c5545880a1f8aaa1c2eb2a1955063b686cb041e1802a9fc6730d0a09caa9ec6a92a771d243d74349843e00ec02581350fc90d061a4871b068154e61ef83d70a46149c0128645264154de46a88e2aa0f037ca8355358bb60f6aa99c10f0e5154c60e181f0aa5f169c291552d8bb207c2410c5db0ca901a6033806500d2075441087ff0fe254ae08c800b015954a6271812caa4f0cc41938728aa4b0cdc39455238fda02b2a90c4e907e5547e10088231035547641087feaa37) (ReplayFast.packedGroup 6 0x1c44254831b03be271abbec9b5125236acac68927118e5d5430c87512ef61ddc0a1965910aa487aa39c43128e65132bbdc6192ef356444da577784861aecabb57758d424cb438587b0aeab1ac434589b50c32560a969c6cb2a82083c30492d2a817502c48986632ea95dce12286a30d0d5dc60b087bf0f7a198c33086ff25c15dbe8ce96a52a815db63da91d70cda1c2c3e3576b8ace15cc3d9c7b50ce61ecabb4c6bf04860e74472885f115e0e343838536ab8b571436d5761871e5d82bb3c82f123d5d963cb85ad0de1502ea0587baa62b122498a5763aaf24b54a54559b85ca0e3cacd576185ca09041c2885f10ba20b4424873d03a64d2418182b32ebf0d341da550b842a542aa3ac6c128e949260259248aadf191cab75539883a54e2b35c21b2cd50c360a7830c800b013c002563b8cde58eaab2c13b2ac94bfe0a092fea42b1a3c90a573582865cd2a15c737285556669499598adab1d44b6a55a98d7a56a29bac49d26e94f4e39d93d292231ad4488490f8452243aba0c7672e815cae11c972aae3f106cb8f570586be5c12aa9c2372aa559d609d9674ad03102cb40548d8b7e5232b1fc2152c7d0b5635182d483ff086c0ff556b843e55aaaa4c4252a914bb62ad92eca78f1d4c9e3575d883a149ab57c2352d5d5c9e11a9726aa5b08d4a96568784665a1abadc1452d29208611a8820abcb16b4b4554ef842a53baac6c68b2b19570633795e4aac3053cab0554386ca550a484c6b91211548634f95c0aa371054a9054fb8196546aa76c23129d951fe06894fa9dc7037477148fd8d1a51fa444c757111123c63ab88fc8bfb08ac478431780920c5a209c4130bf90f6620e83d8aab31d94aac54398e9650e2b8bc41526a51a0e3388682a453010c91451b18b7246c494c42ef85de5c5abacc2cb29215d5e490891f0f4d5d568fb8384aea75a8c2ff5751a4aa0e2a249c4930f75195e32b865d2a255d3e175974d86be4eeaba5c63d2e931d0c46957478eda181aba2c0bd0d820e843dd8929106e221c14a866908dd5d0e212852aae831b24aac84e90c0d4b068ce820f25814be611b92f8ae7f08c40f6573d88461b9c11c8654ae77103406e87d4ae7310842935737882a0fe2b57c41f2d5d5cd63ba835aae671dac3025731809604dc3f1546b83da51ac0f7572f8112020c36586c305c15cb63a185e0ae571b8c13782e0ae5303949d55509883e5422b93c5db03e15c960a187e2ae47038c9e857218da21242b8fc04501d6022c01283daae3b0394060571b81d602ca901c2392405028e05280a30d0d5c6607882390dce0b82b8bc2ed00655c5607882e0ae2700c40f7571181ca123ab87c699085a1574228570d8ece4cb2b85c2972333038c8cc542b8aca50aab84c42b08a15c1e28285610ef61bfc25e570585d60c6ab81c7110e321e4a47fc4f10ec223fc2775701882a0fd2aa9c23304e10abe0419552854f0abc33e82a6adff1b343648b70adfb1bf433556fb8b721abc94656f98c5e5502675cbbb233a33aab7bcb9f233a3302b7ad1d70f6a1d043a487a8ade70914163833f04ed5b663b196d8ade324b43df56ef8a9615342518580addb18cc3cb56e5828e5b9409684ab0a8d44761cd911cadd707840e356e9923636ac2e856e781c24eaab72c1472cca53142a656e3894615dc2a356e1901e24aab6fc35f24655b6e23d96daadbb1c4c1a256db817a3cda9f0c75b09fe4f82b6cc36b06895b5e3469578adab1cb4af751759e7646042309174ada71b0c2ff56d18e321c443c756cf87ce5b363068922ad9748d4b328728ad9313a409656c78fca22942885533822254cab62c1bb03f95b0e01e84070fc95b0620b808aad7f1e143c58104ad7b1b4424656bb882e055426e85a30a455ae69e6877cad6f039406156b5883e0f5ab58c5a902aa14aa13dc4252d6109c6138867504f5202e093880b07d95ace3b68650ad6305540735599805a08441799598ad5f176c328498b8b1a262c0d556ad8bf210641fa56ab882a0fcab54c1ed066e07c2b53c1570f1a109429356a588320fcaa46c2eb29195a8e1e0841307ad5a8620e852287d310041f4569f8476022ab4ec0e101855a6eab4812cad330cd419e8728ad2f105c1f95695820204b2b49c7690f9155160279544ad230064010808aad1f005c00f808a86270c4c1858728aa574c34a95568daad259bab45c42115b55a261e183daad0f0c2c0f8431584761942186c11f061a0c543945685843e00ec09f80db244d026e04c809b0d0d5a0e270967eaa6b107ca9a56078452581ab40c3bf0bd60faab3fc14b2989039e01f80e7011559f639687a4acf70f141ee56798ab232ba98dc565263559de904856e852f0a5c1508686aceb03e417f8118ace701fc043848e9043107c41056718bb20c8ab37c14b09c204b2b36c7e110ae0d4ab35c04d080a17ac3f09669904e0802b33c03103e15996272810d0259598e10f8352a3fb020c8fe5661836a0e942c0565f842a06ec0eb486f847608cc2f0400590de1f9400283e8a807104ca01520381e2480ab2ec21100520302b2dc4230921596601e84090fc9595e3a4874703e159562668d66aca7027493f564f9ae616346b855e58d02593a6ecc05300aa545a6d1c49d2bc935066a08da31bb20c046a25651a34a1ef2b27c2792a1e09dab26c6d71b1d592e69f813d1b25)))) (q (q (ReplayFast.packedGroup 6 0x63469e38c62b19f4dcc2158c1cb19b4ee43de5805923a46f2ba9c6c32ea54dce43e8dab0b6e1a54c029372a50b4a1491652458d4e4912c65c6a10d522cd459892cf936a4b3cc0c57538c5a5d4c8e0481b85d20b9c3e6881b03a963260b094b90a65631e458922cb18b3e748c784b922d919969448664b1870f848ce58c1973218645ca58bf8eda342ac5bc6bf316d62f630c958d096a1ddaac4d589122562ee3a986b90c1a17c2c5cc161297260dac5bc6bd16d95d5ebab91c6b16b44ec89584b91f095dce3639772b167107429558b18e2213e2c57c3e1312162b63b385770f9162ae8358f3d031e3fc29cac55b272a492ac54c577254d4bee09092fab11318b43764be597962f045f2849b09fe1d54c4457ef962e5fbc631557f918e227c27f97bb069a55fc26958a7a4aa468ac52c3e107ce467465f58a389fe44da82acf211fc6063c82a58a188360f7ac4fc0a904e162769f08be4b13713fcc44589996664b0458b589791aa610a5a3cb3f0c1a2d1ac4ac6090c26550465858938aa64dea1b1c2eb023a0d8c18e58918d9217faa7ec75529fa3a12c47c41d07bd47ee8fd97089153157c454582d893260b29cfc55f0a0a1cc4c0c8619273e36ac37f890b0eed5f0e0b097c2915311d4454922caf83011402185e68bc35f042f0539f8e620f4c9cf981891b7236c91653058e622254463877f0ef6182437f930523816236138988b82f60c629e9c49d27a5601e24d9806b1130f9c267588789365162c42c2b310dd620e122948f2f6254640df8274b103053c08f587f8eee12d42e644a78256129c089587d8c5a5502a4ec5b92939556e6ff84bca48b07acaad924528f561ee426891eb0f309b418c587789f612f2c3ad24d284561ce5c9820f194561c61778728b0df190c1eb586d823a5a52c35c73730d3126cc0558678cce1c141c255038a2a1d84a815865824207dc1a5586380525e4617897910416070433d97b0b0c300fc020817eb0bf156c8d1585d8ab614d2c2dc7432c0956063889580b0b3103c3f1585787a65c226ffc609079a47026a4cd491bfd61563af85feb0630f4cc185853afe62e32c28c42b11c9613e36088e4b09b1ddc257958cb097015402b8606b09360fc4bb58478c263a12c22c1bf0421610e35786130ea617c2c20c20d2f1560fe35385e2b07b03e408c583b807200f426258398c261d4c3bc583782c25f4ac05c5b9301560d641387d2b06711dcb8457c98e761a3cbe4931eb06313149178115015205f2369c3d30e7616dc21685590d1e36ac43e88e5263e1b4c228582f887610e4177803303be0c6aa49c745292560b608a84c0b0571a5c2e65829ab6e48bac13c363304b04740948158b04716e435c88e4921f243c18c582189461ca2c0fc5712bad532e35c928ca45f1564a65486f8e9650e42eb81eb28f64eec437841f04e202c4917581d85e600ca742c7311d0914de29b866907115eee39897bab0371accc09581987a65632c0bc20f06855e96aa097a5233949161e6811509893a163aa92449d033a142238e80b02b021c0428654b02711dc36c58118d66186434583d308ee5634462c8c50db1603e054811503095d46ba897feb01b13fc63e580b8eb623eaa28c83711b20a3c36d81f728a1602630485d6af070bb4bc157dd893a1ad4121868f2ffe5f7437e87053001601e27f84c0b00b08f447258038206047a705ce0b2899600645688b311f62484333838c860b1cc418257ff8ab2468a46bc3e711ae2422bfec1612fbb156421697dcaf07091cbc157fb8ce61a1413c43c3848a16fc353943907865fb2bfcd51903055eaebd58166afef010c01f8270afeb059c0818186afe71b341d4919aafe310a447256b588821b722f0d55b2d6a1782bf7d4390bae52341e296b4a8b31d54a2c57eda8725ad42eb57eb805e059abf4d53302cd51ee3a5947aafcf51ac2f157e58ab25f1abf1c76b1a155f862158458afbf03a405957dda4b2468abedc4ff19095f66a2697d3251220cabebc69d11c95f560b7831104e15f4e24e97d1886214e2952c6b325495f3e67797cd99b2183467257cb8c3233a2be3c73b07a65f1c8d1558f8d16563abe1c5592f855f2646286daaf8f56e42e843c387861a1abe2c3c307b95f0e39d868b0c3212741e9842d0b9a56e429b504b8d6a1b6a7ecc18701d2467a789cf132096063c7ec57c183c600cabdfc3c307ad5ef62b495ccaf771d5427f877aaf73054408f57b58c325ed2116c22d04215ede0a5812caacf083cab357b58c263352bd9c8a30eed5ec615492c505614a5694a8210af5f1d4c35786130be24f743bc57ad8d720f9c46b85f2af5700ac25657a9893a23e29f0c73127c158162f3960503d95e9e94688e8af4b08ec20c8654af470b64bd0c6a30ddd5e7e84a82611d19565e3859596a83f091ca0f579d9b5623642e782570db55e6e107976f06960d0c0179799829204b2bcbc20f0eda55041a18609069a1de2bcac6090db55e4e36382cb0d461bac139860903925e32bc8c24b0416071a96bd541233a106496b92210a995e3e15986f0af1b1a4c39a85ceaf1715a4bc4d785138e15242a584ab2f0f10ec0195785895210e42a3578383be071abc0c4390876271c019811b03015dfebbf87270a8d5df618c953f04e205bc2a642b7aeaa26d415b82b912525df441b804d00920a52bbfc54b0a8e) (q (ReplayFast.packedGroup 6 0x91436682c7055a0aa4a8c8207041609dc13886a703e111763b4842707861cc4418932d0ee2148422e8b3917d631acc7f8c3305ca126c27f8755101a2e741cd8dfd1a96566a406c75509fe126caa098a50c122034267445d8ed24cb422e890f31fa1a346078919113e231c58b849b09fe1d5474284cf0c1262ba58bcbcb31f62df222ec769265a243cc7e868d181e246c48c891311aa236444f87710a421cc422e8be5093613fc3aa82e511f652746fe839b172d243e3b4932d0ee21b34487820f2f3655048ce976f0e260bc41798419280600acbd886752c0a5e9432a8341010a04b2487c90f0d1a2c5c607d579241e2bea58bc68d0ee2148448d89191226235446c889f17ca0e441728c2d08bb303c58b8c650d6609043a986132df61b6422e85ee985b1cc424d84ff0eaa37bc47d490f966a2f9c6338cbb241e0b94c3548318ed215dcc7495df2ab24cb4336867d0cf61ab4b7198d90aa205b40b9815b2782123441882770566243c6628b9d186602f41cd84771e392cce3099278921f30b434687a3185a1a3448d891911b2231c36e890f31a22ccc5cb4c2d97ce2e64599c39b122120c64188b3917d6331465f8b9d18660e3c17286910b7210acbbb4831b1fa1a643d1891b1232244c46c88c723ee20c4487c6133072149436d483196662e5c1cd92f48787109c3b482eb185a0d7cb6f932d068604840fb986d2456243c18c81c903ca077c1e19397106231ac24d8c549063093c3b487311062126c3aa957f282f2464c7548318ed21e746338c0f16fa5fbc35a861904860e6c05e978d10620a521e1cc2d078608429fbd39324470e6c05e8f1ea41f0e4c9724c2d85d61da42bb98e92bbe55641af866d0cfa19ec1a196e331b205c4487831924465212213c3a5084d24461c89756884f109c488873131e6483c6168c8f17d630cc172983711662484a4b8b9d272f09141639566a41f1cc421398f3122230b43988c8f17d630cc65f849d05ca44c6c1b949d115930b6616855b2262483c3469902a41f2f9c5cc839102c2483ca5e51318ab6091436682c731e2523c4589519123a505c13b4c2d991630745ea8391263615bc24684772261134e1c89396884f24443b4842731e65d3cb6f812109a612746168c558e6233146358cb709fe1d54a2c86192f6530b624e855b25da2274a2c8c6302c2508c451d24d30bd134e6458c55190e126c27f87550c32134c406c8a31d090f0e17587690f3a1b341e196cc884f0bac48887690e621dc4c7984270d925564960835f2e9e5b7c1a184e909c207dc9fb85ff0106107c062880d191e33146198b9d196e090c21898370d8216dca39480d8ed220343468c2d0ab6640e3d18913254663c2616cc1d1712090c1cd86c1017a3c6414a8f1f096a50944194427922263cc3b88427185a323c6628c33173a32fcba78243086260dc36085b9196e51ce457868b11c930b63b8891131e6109c3b48c2ca57f090c1cd828e985b0bac398880d0d1a4afc2ad92ed28e61e8c468834d12260d0c95181f718594afe60e974f3022321a406cc8b185e2e6497696df02c20e6c05e880d257d109e3b482eb26261e7412286cd2fe60f0c32582c706be5b7cbfb948f05520ecc09484e909c2123407080c3040e022c01583dd084d640607c9564985b610c6164911874a2442c7fccc5186631ac9f08cbe985b492c616586bb0d62462c7ad1f7290d51ce34687310f46246448988c7254660e4644937b185937a60c08187012e059a488d4a1122263cc39898f5191e2ce45f58cc518662e74120838f0d220e6c36082b51bd251cac7ad8fd31ea1a342ad8b8931f62f52c7ad8fd0d1a63d43d158fd966a2f9c5cc869b31f70e6cbb15695aa3205f2488c9112d2963e607698f784560b82b4ac35f05d61da41d28343121e0474b4a96dea68723f43d152958e1e16fc914831a92230d7c1758769074a0d0c487811b023a5b7c3ce9343122216fc3a592952d9619b48cd491185d60d7c3b483a5068607dcc798731122263dc47e83932ada2c8c59a8b0b16622bac3d186b5086216dc121928a92232ce46628cb7173a0e6c30c8910b1ef1cc447e87a531eb246c4898837254663c45918c8b183a2e24c4cc24107360ad4a2652958f3a1d2c18d96cb03c6556494a5343874a1da4b6f98f30f3a50f4272948d268623f43478cc4a6871e743b483a52dbe50f4272948d05d60d7c1a1820f03ee63cc9a1989931e94d0e6478b39198a30cc9a182410d6610c492c9836b1331324175876907262c8c59a989925da2344c2158f58e621e9448d891311aa4a8cc788c8b30863222c79c769074a4cb2a5ec39b297963c60b0985eb1df30cc23b8cc4b1db159490058eb8aca46f2c74c5772fe56076178981caf270914bc958e7aa3209dac72d6e30cf662a2c71d13b22861dd487d58e18d2a634ac6fc685087210ecb1c8032b1bb15aca9e58d197ce11dc5e058bba5aa4bd22f0d7c10bc129a63cf93130e52170c2e292c914d2271ab66c7312d9a15948de891b1232235444f88c731760d34bdd98d118c962ee1a28343024207dcc438c0f18ca62ec63156cd98d630cc65f8cb7093613fcc5286b92d99636e27c841726a5636625185770a9d63563cf84a30ede6352c6bc04300820c82c6ac7492b3d577e3b395deb1a70d341e9873110ea2254a3e931f03921dd418c8115098d) (ReplayFast.packedGroup 6 0x331c3b78c9102c212743988c350d6660dc45788b3106e20444908def173e090c1cd9497060a0b945f64def9166248445788d5115a37bc8a58bed05ca52746609397167609041c79486a2970bac1af83429bdf07dc107984319813226350949b24121ed45f68cb90aa215ac64881610d2a5f1c0e481d316760b641e1817904e103ee05f83a531e64824bb6856b0ed21f1c35691f329421dc43258c8901f637bc398816121bb0e6cbee4defaf862e5207dc0fb197632cc12185b90d2a5ff2644c48d1916322460e8b890c260e6c23b914a90cf577c33d96e2902724948e5959a900718b437547f58d8210ac94647d186d206b41dd412582c2156c8d38861124222c448f812488bb10c4c2744438ed215ec3e443c385b20ee2092c7ab0cb6617207dcb9f265a2e6205fc3c301f633343a880bf17d604941cc83a3173a11744948927124a20dc46391cb06a2566c1218ccd14fa29e4221447385a20a9a092c12501f60f0c1cf8ccc824b03ec05f8beb078633343a88a7d14f211744948927124a20dc46391cb06a2566c59c8125173a090c221cc33017a513421589070f82085c23b847308f24d82092cc33181e33142468477229902fe17a83c301f633343a88a7d14f21cc405f839907462e7435f87bb124e225444f88c70fa231ac24d84ff2f763a14a2c84cf25de089c202812506a6559442788550982130c43687e5016e110c22389070f825a023e8c0bf073203ec1d18b9d0fa21e7c1e18ccd0ea21afc3dd89250486128c3b7948d196e16dc6198695085646ba3e8c3c301f633343a886bf0f7624ac407892523964a2449388c706be0bac17a8a7d14f2323c24e8161292e14e417482e7086a10dc3e987cd0f9e215c40988030fea1f4463597bb2c8a3a123e8c4c90ede1f4405b92ea8feb1cc4285877b027e04d40ce47d1824e06ac0ce40bf85ea0f0c07d8ccd0ea21cc41cf80bf0fa22e7435f82430f7624a44938837112a227c46387f518d6126c27f97bb1d0a516486e8227024a1544ab284c08feb0d7c175876f068607dc14a80bd18651f4607d835f05d60f0c66687510e620edc22e8929124e23544639797197e1f44635849b2afe4374385817706391f463cf82eb09461dbca4683431bde32da22ec7bd199902fe1e180fb199a0e7c17a875114fa29e43b88c8f093a05843de94b91252249449598370a7220b441b91cb101e19a432d8661086a10dc9b791e105d20b9c3e887f510ce0e5c05f8b9d060a1dbc2908c6b0afa13fc8a8430586be0bacb6f8343024207dc0ce948b051d02fe1af827d076e06940ce819f024202fca7d96df019e565c0e4826481f70c141e180fb24560e641d187510e6211745af86bf266a1eeaa05c227024a5592915cbed07462e7c34c98fa884f19f413b40fb8786109c18280fb0ea21cc49159335924a1f5cc7552fb88e211aa975d2eb120d48ae1cc87bb074662da07dc3990e620e8c5cf8243245663ac63684ff09360bd439889191226225446391f72f763a1411385650982559407c80fb071948ae121879f0e62128c3b7948d19721a4c91598eaa5d74bec0d1522b8f3e128c3b7948d197216dc48d8c350d82614288ec69f238144463518274a1ff082c1a150f78e4e607421c854ea1e754043d150dd893655fc1af82eb0e16565c18e98d730da0d0402a81bf0b025e221a8c7310a160d443bd4dfdaf0a5e1c2a34def83ee2f926a5c1650876153a633c20b2f61319635e87b897cb183444443058aca0c143a88731121f0e7ca3791bc860b0f0c1828c6d0ee214842b2873117ca2fb41c882e50f4e243c48c4be589fe126c39882f506be2f9459d974f1972508c48c8895118e243c26097bb1d0a0ba4310956497cb13fc24d87310726483c87b8919112a231c48784c11d0a0ba458bc2272ac90c16398856507862c5c5f683910f4e246c4438dab122624641728be516761a64c7d8b9f058e4e5c66085b90ea65d7c1824c558d4609da616c2c704ee5464a474c0f85b21a8c979824531cd2f968fb82e50722090434d959b07160e6c0cc8b9f186a10ac5be8cc12dee55041f0860908de52d43598cb930fa331a5bec5b929952c5e3b78427094615941e1879f0e620d7ca4696df19721a4ca11891b1b562c5c59d8b7d303251f466381c9311623da5bed4231232231c34998d321fe44449e3839b09d25bda58bccb928462464463891b0d2616dc1c98c350856634c1e99271278e43cc20996f6921f1d5427f849b0e62231cc0588fb1d0a33046fe8609073655045cf48c18726090434d933490630b441d94657a5121f5c975985c89a70b1c1d944278786109c39886570ab61274269465799222f543a8845d873e0e441728657281655e2213c3c30e624c6c213849d02c246ecc2f88b1123a508c9078cb92e9e2cea213c4272e9e1172269c1612376617c2698bec88bb32446438751073e530a213cc9116461d441cf869b28e10f0e1d284270ed21cc43b883c310621484996845d101a243c5ce8beb198a31ac619839b017a0b9424d84ff0eaa37f478f88c124e64e4c48190dd22921b5c742490f8ed220349968b7d0d921cc4487868d162e505c5cbc75509fe126c44f88c7099e503c7424b7d8ed24cb4406890f0d1a2c5c5be89192af262745e04b7d8ee2148444f8be507220b94616490f8ee214845f38c6717320e4427f911c901b))) (q (ReplayFast.packedGroup 6 0x1f64c5b592d8d8a5e8ac95c231077964a60c594f2b24f184c3068bf0b24b15b49f259238d66314aa72d4e528456486a008bc2b23f50045b956e3b15219ec2b496e28e3b090c38e591d8d4a5f02c8dc619322164661e99918a9cb1834a725435810650d28fdc42b23f5646623a9708b22f500461f59158d16570e30c95d32b866442c89c07f09216426357861332114ff634693fcb2231acc23d86d8b21f1abc36c590d84825d42c85c42b256920e63648601312207dc1f0829508da493c41c54e5a79a4d9238ec6b508f602f438e858f03ee22f4303888729c91c7605e858f052a1c7445b53af879a18249d75909abba4d92c83c2252b9164168fb838aaab7556c9b259038ada632aadfc5752b7d4a9634792a4b1ff15b43da58fda63a1e8aa59d1cb251252ca958c6a30d8e4ac2c78c47b0db9639e240868f0db9637635886d8b1ab096cae452ef8d7a4bbac44d4491879575623a95d4a1e71b0cc444903920a240c3eb91a521e552cea598538b0a31a64c2858d38b6e1a54c67c6bf04862392c65c74923ad54f6a9e885cb18315b48d358bd84821a4447255d38e5e574ac5bc4810b1d4ee69dc87bab15f4ee4c36554984765522c52c6a92935627612282728f67159c3d9589588221f8abb8d36f239a5dc2c46c921125a2184458849f0f76198429c588b8d422372c36c6bd0f7561ae0a8817eb0bf5e8c375863726295f5e35f97d6b09f01e408e8fd8afe3091415557ef8ae215a4bf897eeb09b19cc33d86eab08f06d41db580784d609bc34357f181e216c2bf7c5710ad206d42d785b10a261242bebc6bd16ed5cee36d86d92e761ddabe3c1b507795f0e08197b88c071b0c30157b38c6a1dac36183f10bfd5e761a682b307794d3633986852c7219ec163953f269a077cbc0578f87c2119aa60c2b52981195e3eb865707061e9aa3bc0bd28ed5e1e34f85e18e96178232cc49d0cb15df612192d4a8db1704a3657778d861dac31685feaebf126c47d57578e6262f2a65c02129955bee1c88b5eab131a8c37552d5870a4ab696a87aa90071b0c40146598ab64ab432c865f2b121e8a9b6c73107a64db2b66c56b2d031aa43da56578e2219cc2a65645b11a5df2abfc6192f3954f64248302aa271cc4c0355018d1a1e8aa7ec41b0929532e038811ea98716e435d9258a97b01fc17053bd858e4ef2a5cc56b2ed952361228c2ca917204c4da546d894651b2915d22b136952162b591a685ab08cc93082d4a3c30b648f05473817a53ca1f4c86d07d1503e21586d9281e119aa12d4251209200e34f8802a8b306c4a0bc423091d4f5612187f4a77b0914ac9536d8c32562cac6533584824bbe21597d6a5d71cc49de52ad91f223ec492891921e548f630985eea3df1cc424d94fc9bff0e6c8e34cb18b82192c7214c89a4520d1a631cef7269130be17283089857231c44a8731098e37fc3bb4c1d83a652d44258308972b0e7cacd4a6988e25e3a531c6c30eda2e5a52fc2d1255918961728751060b0e7435f82432a2503ee35f9284817f03ec05f8305093a1564c6440bf81f61d443988a69073230744da8929124e36ac4638c2f017e1864bbd97551bf248acac6877704460374172803d0812050c1a989ad247902fe60e80fb14d20e644da80bf0ad630bc9f283a3124a472c49388c712521ac43a8873114c6297c5f18b9505ca0d44acd8243071a1a3cc65815b02be05743d786250e221c0c6154c2f817e15ac9f28927118e03ec3a887312a7a0bac3a4953b06be0d8c347866f2b0a0c6cc6a9229025a0d1c3b68c2f0c324f52617cc63308e32c2615d7f10a9929a605f856b01f630745348c2f073e0b9405f93e50d621b444da8929124a48ac46c868f191230ac2158477235e1b641219895318132263688c2b091a11dc6fd4c2f8ad64f945f198111781307605f856b234e4f9465980fb0ea21a542db8731185e10ac35e8c65125236ac472931f048618243068b992a8232ea534c56b234e29a4644482591f622b429847cf89824db4298430581f60c146458c1d073226d44948dab23de60646434625936a24a441b89270d621d4447d949d0b7616f43e687cf104a4bac312862304021f7c05b8294a5d726d449388c71252236435887512ef21b6c36c8777069e5cea60ec0fb060a322c60e8bd505ca47bc6438e29245718642db87510e6224a44938dab118e613447d51efa41202fa60ec0fb060a322c05f87510e620bac3a4868f183a321c30c93d51c51307634782eb0e920d7c18e93e502ee0ecc1598e29125223649528c1c9c530e7c4da4305817e03ec35091a7293648242a88bd5190e0c141cc83a31c522e228f0c69528fa4c7c0e4860924c21baa714c6bf0ea21eec49489252396566cc678b22860b482464386a129362f548d392c3073e5d8459182d907860ed40bc955311ee47bc123965681f703ec18280bf07462e7c1cc8e29192215ac8d38cc727ca32e434585b7048630d4c0c87f51185469e35087b49c531cc40b08e292fba331a714c1610d42526c5f682e5292a5ffa644c56b27ca0bac1af874931ba0c7418d986d24520d02182c0fb017e32241828cc70ad630d49f29811197137be1c58c6da3ee230a534c4a30ede15ac175874914d10c1607d87310ee2324424e8161060a1484636857d09fe1d5489c8e2922a20dec38488b12ffd0c1607d80bf1912) (q (ReplayFast.packedGroup 6 0x1c4c3859816a79b2e5c63a52bf8a0a1cacc8b520fb176483a1f4c74b024a1c2c1f4874b154e2a9409281230e1644841af914b330252941c983b5041202fc0d681b1168a141404582d922a6108466d84812299228e371868687d30e6c8a5820f175109fe41887ba83f31aec3a985b90ab612743468613153e4b843d19279284a01340fc850b1236246413f88d511b211744728895118e17bc36c843530760fa4b9d4599807200f4263425d914655d2092c25d0b321d2c3858125257e33543a886bf073a090c3dd892922960d7c41b81f7051e0acc1da52bf82461d2c9e6825d024a1cac2cc870b22960d7cb1181f70d76158454f8cdb076a0acc16c8b4528c6246c41b92bea79b1664091839d2bb52cce1599264824b049405f825d16661d2c39581230a0a645a599c125017e048c1cc85990ea21afc3dd8659924a18563eb9446824b04941cc825d0b32048c3a582430cb233543a886bf0c2a1eea32cc599048604941cc825d02461d2c388865906be1aec3a985b9036a15a41de82b3187e513441a8833113e2ccc2b8944318e92cce2a384290d3246ba32cc5990d76090c092839902464a6430ac929124a20dc3eb920f036a0e643a5835f0c2a0ef432bc2b3289a2c3230ac35f0e261c2c0da8569077a0acc16c97ef051e07dc1a3975b30f2061a092c39904ba1664091874b0e56049464d95db192504961218399093a156c30a86bb0cae04941af81b5077a0acc16c8b3319b5195e3a986592532195c4924615b1923352092c399168a0e4c092425d8e16659c12e87c30c2a588a12ec70b04b930de2c9858f027e036cb364ba1a79a5a1a5bfc6c52b6516663a58599017e30dcb128ba116fe2ea29f0c7110e1615ccc9b95b296ff1c2c3a58b6f074a63cc3e48ba30aea4f845bf562587461664b11d981017d30de1cf8c36abb720c494c4c378e9630dc4188122986f1d4494c87bb0d7a30da32bc55b0cad52264188c64a887126cc4d45998e9618542cc8ba11752048c9efd2cd10633be449245998c2a141409185610e961cac41892e127be336c1d1835f05a25a1c48e87d92912166423a8c3ea7bf048c1d191b9034a5292667c75327be2222418c1230e9633548dc81a50ea215841d1835f199e20c45554ccf8e561a343d18913234a4aba30ac505024615843a5872b0c2a63cc667868d0f4624743ec858f08f630daa05c4e10a414b863a9868d0c26578a30ac74b31e61cac09185610e260e94385835f068607dc54f8a8b151e1d4c28282f51df222e448285930b1e4d943bd813f01b6185430b966c9df31f5cb434a9f8d1a610caed87a290234e44a2141238e961d143a48cdd0246338438583a5265a336490691f3174e334c32586130dab0e6c8ad41238e961d143a48cdd024602fc3a886d5174e52c4494888731111b563a587450e9233743a88123017e1414395870b073e1ef4493892b118e1f6440793650ef618241a6954119a6184c66c86c705a20e8cb6f81212912165c0d08471016a0cfc376449389263be2091c74b0e8a1d2466e872b0e16502c6708c3d29422e9c091825d874a1f22091c24307361b0405e8a9b153e15d42b98c731932126c3aa843102c260dcbec92e1115e22b44599801106e221c44f88110e0a0a54a21846f310e482c22e82170802048c12e86d52c45502ecc083a30e921d2c3a28cdd0ea2502c64c8ba72962249494498371879502e3a587490e8a33742b4998107321d4454d8a9f05ea1c4c38587bd1252249c41b8887113e231ca0583a306be2e9c35f8243330631cc24d84ff310e133cbdd8e85024204d42028227068e0d4c0fb8855051e58944835983974e15c491c9323187a4f0421497c5017a11ac2238f28a8171d2c3a2874919ba1d44cc083990f7a249c463889f112a0bd4cc18c73310e544cbdd940b1d09660e2b48571232566060da94a4aeaf24a44938dab118e5d5aac8c7512b2238a2cbfc6b30d6a2de2cbec1b5076565ee309860b19b965e60e995b8ac33095422c53fb88ea10ac9fd4629ac3218a2babc7512ead65de714848123e956e691695b9299d46e62b087370a0a1d448dc59758ae66572cb9c41707ed65c63b08794b2df1f5c8e9596d85b23152a5fc555274b49b4a5f87bd11621bfc9d2596b917222dc94491a5274a1bfc3de59698cda659e1d287c6b2cb24542ca57e981465fa2cb1c09d02cd65862308feeb2bf546478b595d874a5a4ab4fc4232d3d656e7a1818f1fed65662b587b4936f11d44db5957a3fa64cacaac759255d654e23d868d0b1e24543d1595186d61d8c3c9594f8ea21ee2a12c7310d1a156ca128e84a6030854980594d8e821ebaca5d0e91ee212e487159498c12178ac02c8b13009651ebc6931d2845564e12282cb2b25651621688e4aee30e7cbb84cb18b7e32c294ac725252951f639d947cae6b089cb9a50f38d3e43cac75c75930d951b63cf946ca72f0e8c9cb54cf8e76533ab43c73731d5540e2b89502a63f1cec98f54b58d2e52d2a4fc763293d070e0e19686a84f1ccca13593186e264c2ca1c6090c1a17fc676589d858e6272ca0c42d0aaa115a464c697296a074c464593f970a2ebc1f38b76b27b1a54c8c593b877a0b648cf5939818e3cd2c9bc569326b19ec2a359338842123a705ce0b295162463b29890b26308d418c42d585b20b52c97c38f16b1644e0439912b16f) (ReplayFast.packedGroup 6 0x1d2c2b48c5108560e4c12087ab224e246c489841324e22df467551e1995a31441e98693245a492c45795b91b5621f48f0922f04c22d5a214c7450852645c6468745085209fc97786a3024658942b28c31085a1af49bd9373115d645eb12968725de09fc16c81230e22246c6d594cf03920d7cb2252efac4a5a1c2148745166e048c1e996250aca1a4c2db891b1b56533c9778c30ac3306d4326442982465894214891b0aca508a326c74b0e8a1c44387870d0e161a8c16c97f7077a0c4c1b88373310e498498a84890dd6612c3284429ac4a15943269917024658942b283d31b56533c98f8609073e048cb12869310fa66142db92ef0e961d1438592990852310c33086ad0bfe11642098261225510a64728429085a30942b4932329a6305a326c72b024609fc6d591e1263e18241e98745162221f409196250d2609fc2db87450d7a5c24c2884710de20b4432652ef90fa10acb0c92eea3c31a8c8f059858cd25862cc1c0a911ed603e0ad980eb26f5a1cb1259179062589296dc7bf0f7a198c96d5865b0ca1352c64c3d323f51176121845ca497492c2ad93b4b003600429c4893912622e2c18c3d30d2a157cc1856258e8a1d24b128cf5317763cc13f58b98ca21bc2c3cc55f30f158963a48745024658945dc98b9189d61e624d9878b17310acc69989b9252529ac44c49d07a6156426258878d46498437754df81ee04c4a6f5875924224b495056258e8a1d24b128123073e61d4627587989fa12f2c3ac6950b6e1af4215928d11ca230c494931f0f7618243ab954119d1545635e842b2a2960c623a91fab05310b42ac849d0d2a0f4c2db95b9245a4f4c45788ad1b5621f44728895263e116422886b7098a088420780d7027a18a2b9dc3d33052533ab12c7490e8a09fc11e8243177209045aa86a30d8e0e8c6165623903e215293dc35f0746611a1f2c569036a16c215cc48308b6035436e42838572120c36e427f8e8a0f943a4927b199209fcb1181230abe0a0c62753e189fa320293dd68704fe588c569c6b1122646941cf87be87cb09fcb1186b127c21d143a483e519565a1c48991a50f7e0e7c13f43e584fe588c091962507ca206e345856507a649ecb4343e584fe588cb1286b1024616dc3a287490e565cec640875924fa126c494892711f6221c43e8dab15a62b3c34585b705ea0f4c23b842b263e533c22a846711ca187412a809307ca206ab9dc1232e7615443a5857126465f14bf7c3d322dd5e3e4948dab263d5cee13f96232c4a048c3a2874905071ac434585b707a611dc215983323f621dc43f91a5110223cc9668467050633a41f0919d17715896b1289250fae1d143a49687189d589609187450e924b346278c432d0e246c6d5931f0c125504a538b74ac47589448991a52c4558963a287492d0e33bab11c27f0e8a4b34a53962519c54f869f0855b093a588a470c68b0aa60f4c216922d09022382b12c71d1765588ec64827ea7c309fc3a287493172313a95fc6b10f7d33461af83a5308d245623d9575122a477246bc75b11ad09fe66887450e921c2c13f92bf241a2ee295fc7490e8a09fc6778cd10d6a1d243a2812307a61a2c6278477102232ac95f888310f260cc2af93e119914afe05e842b08d52046408922ca4f749ecc19427fa57e3344091874b0e8a09fc2b09423123621f46d585850d2612341e98481263e64648b386090c16104cc488c4284ff4afc091869319a21d1413f856507a630c4c1986b308ee10ac43d887710ea220498f86090c16589465e427f8aca334495f827f02461a4c3a29623184a1acc23b842b07a65c2443d887710ea220498f86090c16327cb12d78f3121588e9f08cd0a57f09fc091869319a21d146528565257e246c43e8c4932324f8466152bf8aca508c091427f824609fc9164cd182461d14678868b0e9233d42b283d32d0e246c43e8cd0a57b159498f931d0f553346c198c509077182cc87427f8ab661d2092c49d3061048e38981250e8a1d2c13f8cdf074a1c2c1af834303ee63cc66b812319a2325c95f891b123a30ec41b87d90d664af4a1e8ba50736090c41d52bd8ae615dc65a8c7108f64772668c123024a1d2c3a2827f19be63cc66b868d0e56156c3d1891325464dec61d427f8e8a04943a592bf122646941cf929919a21c745d292bd02461afc13f52bd8e8a04943a581230eae334438e8ba51df24af2aedc49d3191510e95191f7236d0fa6385920c824b0fa43a892bf12264694a5892bf1226469409283e90e96510c3a887bb0d7a2dbaa21c39f07d14afeb438122824b1c74092524d82b6493238ec35f074650921f4c12507d21c74a0e4c39883208d432a471d8e3a02fc1f485730aea049436481230e9630e462bc161249930e63858c57172e304648c96868e3b1d2c091812507d24afca2186c90e161c742bb95db18222e5cc7989191872307e34695748e3b158428285850d921c4c3858c1f074a15ec96098f3171632541cd871cabb7048c282872b2801510e1f4941d02494f36951922ca57f50cc09143e9824a048c3a587110e160fa40ad816119365a1c48c92bf017e15a42a695cd0cf64f321f4c74b07d20e641d1944317512c5e28289191226225446391f7071a1c1c38082e909824d9458b877aa8871d2c09182430d325a1c48991f7071a1c143fa8c3ea49b5ffc9269686a84b))))) (q (q (q (ReplayFast.packedGroup 6 0x230a9d0d31f1b56242c282855f26ca1bfc9d0535d8d264e52234d35d263d0a4613f81230c320adc234829118ae32a42b286932d0e246c43e8c4d32325d5405f44698522315c09182910d2609fc30682b708d21594b838cc12aea246c43e9919188d5c1e091827f0c1a0adc2348c470522048c13f860d056e11a4baa8ca288d3048c148869304fe183430482b70b6e1c2c685970708d230a40fb987304865d5a234c6c308d21c2c36186093096342c14882b72eaa281cc20446985221594091870b056e09fc2b884692eaa306aafbc6a32bed5c1e148856504fe048c34980bf2aea246439588c707a62254c709706a7cf1d549f3429184fe0a4405f855f04fe0adc3a482911bf202fc62981230d2a646423a887d2f9b22f42c7577b81e2123a335c569264511a627f8755111d0a46385874904fe048c30c82b719e618243068ced1a1611a437882b30d865e8c5ac81f705a22ef4629823f0d2a16dc21586c10cd61f6c148446982460adc3a4827f0c3233cc34a8c530e1618243068ced1a1616dc23481f70482083c5de9757873651d2234c2b70e9209fc091861919e6314c21583d30d2a11c438586090c1a33b468586c315be2b8c5ac86a325621bac115931508d2615c22a8551015206bc08e818688d31d2415b8bbd0d8210ac385827f02465d5c1f08877110202f423457578c1a18646798ced0d86650abaac56502461a4ca11891b10fa615c09183d30e9615a48b6841307ba0f7c8bd802b010611840618f40ae8b158428291e1123222542cc891d0fb2231c48d8dab0d264d942e6978d0efe1bfc1e8821f098230dc0039564aca30e948f955c7841a5f8a478c60d11e1565627f9406a857156ca11540787a65a1ca03942aaaff1834ae34b3383ee2ccaa37d81926bb4c74b43527b8c32604a932c39d2ea9496e13480d504c548ae10f978c9bf3141405f4be587561bc24c9d7571c51210634987510c1a4b344948927124a36ac46387d730fe508a326c6c32fc617fc0fb935c87131c443859594856f0adc13f875102460e7c1c4946f265d0e261cf884102461a5413f8619132602fc0da8389056e16dc3a4927b176a193457982412a2a2dda420c27f073e1d44091931f2ca2230a1f2c13f03564ae41a9438984fe264c05f81b5073a0adc12187510d7e1eec49291cb071224a441b9619056653cc0c5904e856f210413f83e509fe13ec4c980bf056e5d1409185b70e920b4416e8be50d2e09040da8df9132a26445c2835f304a4c542da856917225f5cbfe4df984fe264c05f8be5036a090415b82b307ca13fc27d87492e8a0e7c3a887130e1652c492d8929124a07dc41b9289239651341af834700a637e424489ff183204a497b4df98b6a15442b491b7184d2f9615b82d105b20acc3a4827f2e8a0e7c3a88af3048652c44948837289a2c4a1f2c27f056e210416887492e8a0e7c3a883e52fae1eea1f2c27f132602fc0da835f056e210416882d905661d240919745073e16dc4948925106e4a24beb8be50ad2613c1f28af3266a2dda1f2c569036a0b7c16e82b30e261c2c1219265289a07dc50189ff068e4c54c9d975b0ae20f925f2c74917ca090ca26922d184d2f96091874927a62e42420c27f1326586405f43818d861a8cbfb985e856f048c13f82b70a16538c13f82b70a165d141cf8840856f048c13f9745073e0bd4395838117ca0adc420cdf9108237e449388c704fe1d443a587490e565f343bb4be58e92048c13f9745073e1c2cbaa8df9125220dc46a922b19ca2f940fb914b07462ed4121944d189548aeba2812304fe0e7cbaa88411bf10e063a4812304fe5d141cf874b07025d546fc8929108236acbe6931e9bf309fc3a887490f7652c435b8bb50e3a33921c0d74504fe1d2439582f502460e7c15b87510f7a249c463884119ca0e049e348419252048c3a4871d176a312c21598d2870324a46d58775263d0ade3a88e290d161ac4915977b1bf224a41c08223243e0374abf82b710aa210415f5745873e09fc3a8872b02461a4ca38c56528e1589616c961986be5f1aa71c7511c5253c4ae9535d87c25d12101d35d0405264ea71892b0fb224943eb892702464784b12827f0246231c3a893650c42183430f872b0a0a1dec44a874905ea58642af8599186e1c744c9561984fe14143a482f515722ad4b0c5625a9c624a44439449024609fca718927118e1d449b2860d0a0a574c49287d723c21d24b128c450d86312ab12c27f0246538c49388c70ea24d9430689250fae47843a48c450e161d2413f94e3124e048c49287d723c21d44463850526ca1824310861f0e561dec49587d905ea18040fb8907009227f4b0cc55f186d538e13f924b8ea20e7c3de427fac4a048c925827f265e4dce4898429a3ee46941cf92da84ff09fc214962502461a4c9259575122646943a2839f0f7e4a8435f8b7484ff58941c984292c4a048c34995751226469413f924b0e8a4b3438e8b4884ff09fc16886c70852589409186932aea246c6d5870f0e1a1a8cbb9953f03925e3430486ed26aa0e8c97952ef924a1f5c8f05269a4d21efa925c7453176048cb128693085264dc48d887d0ac2646462851e18d2655d2675c4fd29c510a6c5d8745085247846758b56a3c31d14c5d84291996586413f4ceb8e561d14091827f2c4a62ec2148ccb23c20f4c2b286930b6e) (q (ReplayFast.packedGroup 6 0x5a1c48d88d921fa1a9c2eb8609310a1b6a87eccb514575a1c48d8dab0246287cb8243838706332448e96868e1347cc1084383a1fa332c5158cc312561c2493586fd07051c2687e839f19950e0e1c18a2b198643f466586b10d1e455a1c1d0fd19960e0c465823d0cce090c1208b9b166e0b1c35482730392533c65a939d03d632345f4849d0e7e1c243ab911fa72e32f287eca2b1986232c9048cb50d1e4c7c2db860b197a1d94906911f1736090c35a87e887070b8c1728be923a20dec87e8ccb07063324963c3a5314a4d121c1d1d106f60e0c1728be90246218446592f5166e5c14ba781c9299e32d28e8ca2b258e1bec48e91d10f4a33228e8d1d107320b945f482e325ce4c0466593458ed2048c1af914b063648249145301873e4742973c2e5314a2fa2963c68f1985474648e8a2b19861bec92f8cc921fa4744665525f8d1a1e928e8ca2b198652845cd86b504860b945f48705314a2cdc34891578fd2447e2158c30a1fb1c045158cc3125649aa258c2e5096143265f49593265e32d2849c2452125412637d838a945728ac61890fd21922cdc12082d10d3a10ac82487e9196a16e44018cbca1fb1af435c8ccb27de32f2864ca2b0d8e5e8c9588423048a1a8c1689093a8aa09da515cb9b31e6332c1ce86bf125621848498b37295628aa849d8f319960e7435f82431256424c9a28cbca1270b644018cb5186241262db869508561fa27ebc6bd18613e1e9cb92cd1979382e3038601078e5a925b4c86f17d22da47058cc92eda5dd490491f3198632d43258cbd0c165d8488f90c9166e0c8c35494b721261c2c18087c71f0e19f4aa34e0b97d2382c59b8f0fab36248448f91d09c1763cc661868d17d25d8c4068b9a96d307dc7878b3716d22e6c1218be918623f5c15990491c163322824d1f3197a07dc7878b370ed21f1c33698f319862fa43d892090e2632d4325834b0c16582488f8f8706025b34adc8c8c9faf1da43e3867d0cda2da45cd83b50772498413b834d03923f5c66481792ed93f5e17294a907221ce4a9e4b69848a2da2787cbe9071e4482641c23503dd31de7879049031e3f5a61ccfdd031e3c5a61bc1232b41304e95191a50a6a14cc33086ff0f752dee35c925e96d31b349734b178f3e6082515c2412b360e145f4839302464b0c6644a1f8392533a431c7070dfe0e7443192aa942b0e7c3dd486f87361d26a508b9a8c4337e466584fd19051786091804300820c7a148c43b0bc109fe9148607187218020fcc6a710dd048e091827f05224fe40fc42918c42285413f81f909fe048ca03829104fe07e427f875502461d243958c450c1a562c975429184fe07e427f87550522048c3a4870b0d924db4a038c4b16fe02fc2af888e942f0e94b6f4a158c421d24613812304fe56540fc4621824609fc0fc84ff280e5d64310474b9dda066c7df46218e56048c13f81f905221d24385874b017e604427f8ca70c4215cca0d474b8e56048c13f81f909fe1d5414887490e16645431086c9172e22ec4db4745a3e64cb4672471d8d725b3a310cce5258e312a30fc5b730610f467868fd5031e411a1c4c1bb2a3e53ba15bc04d260107e614883a50e160a4413f82b7017e4cb4091874b0e8a52843e491f30aea15cc32581f916f6316430686d483f3048c1c4829104fe0adc05f870b0f9215d48f994a1265a1cac9ae8b69182a07e46094389852209fc15b80bf0e161f242b9857529424cb409185b70e922e1462f8c7d18321a2c9d042b7852263cc1c487450b0a5f8cbf7861f0a4209fc282812305ea1cac15b86930ac2478448d8919123a36ac44a87d907a216641af97450c32188450f8b81186e0e6c87e42b784fe048c3a482f50e5628ac5138c7d056e30621c4d7e32fde187c13f81230e921c2cbac914b0e3a07dc50a87530c1a0e249b28c7d312e242a50ac27f02460bd43958c77142e285415b8c128c3f09fc282829102461d2430f96ff22ae63a4c798b16a2af5bfc30f829104fe1414091874b0e8a1d2417a872b0e165d643258b170aee452c0fb9157188a312c3a9984327ba574a8abc50522ae2ae455a82b719c9455e3a9860d322a455c1cd8bb4962f309c6508b17194d5bfe30f829104fe048c3a482f50e561b24aef8a53149e309c15b98f3194d187e148827f02460bd4395870b0c3e5564ba28609312213a4b6f461f824609fc8f0891d0fb2246c46c83890ac21a4c148850505ea1cacc0997fd233619ec362982531b2056c30f96ff32362eaa30fc39b0c3d6096610991b19395ff62bb858f184211ecbfe5813b1d23084c8d97fdb1e6327258bc7533229187e1218561162d0f461e8861f0b990ade2828619056d5fbe1d28290afc709fc091850527a55d66c798290aeab0584a4387070a6555fe24f926ea7430584218845d10be22bc9d09496a9cb16dc34a990b26814e863838538a58f1d541f386b92afd49ee3aa92c691e71acc93d477f85b21bc22cbc6a32eb10ade345991108f623b44798875118e1f642e685cf0efe165c1e8821f034e06a4b3642918522048c23482b687131d4c2b094e4856f0a4415b81230e924c7c46192a3071248b465743898e920adc13f829102464c7c6d5890b1d0a321439593a1017e5d543a58413311e0e22baac27f0e56048c14882b70e924e8405f931f1b56242c7428c850ae25fbab83d31f279a) (ReplayFast.packedGroup 6 0x5076337870f02f21eba6eacdb11baa096468b541b845e4a4aa0cc0830102193aa03c48116754fe639a9278a7df271c96453dd8dae37529e5c7170e4a0a7c14d8342a75308c40f753799b3259346c1536d83a62d4a9a2c5bf0b860f72991c793084a4df298cc1092ca54c061d183baa5f750d4973c421092932963638ca4a5c3108c95c524f8cea19f437552498aea1f22905c421262a14aa486c90d1231474605f81faa39b41bc8c7858d230d46fe87390ab04b23a6a8d5c58b0b12460a8c0cdf90ef543f63ae95b2a0c31a6439686132bb246f27c3c6470c92022a789c72d25c13c3e8c4917d08c23d0a69bc7610a5534ae21595a899e301c403a852a99df1af4ca74ce380e201d42934cd78d921d94c254ccba6be41ca664c18f20c211848324cc38c66615265ed87b0611329635182cb25e61bbc05a92fa98f70484a8183fa89f3014c02b84f8989327d44f9803294eb0e7ca5891cd255529ce2668ff690df015cb6043fb98f629cc678886f194a0fec2b593e519ae0e7c6248a75125221f465ac55f327931ee6779687122646945398cf1073e29d2616c58508ea12348c04c01b1b219ecaef4bb384464c62539ca730736090c13e886f194a0fec2c28bb319c61d9436498a918921b0405e848d085611d4a7293411072335c441888b0c621f6c14a81f70c0e0fcc01580c71a5646bc34c920919dd2ece13e83fb189202f46008bb329aa2282600c3fb10de329462485850aee62a433d848d31b211d49e08f349767312463d875b07ce47e41fd4b4f82925312181c927109224a44168dab0d2e0904172838f0e7a074ca5a82630606496c18485d10816089499c486f87f6154c437922d115e21f41fd8c49327a482466b4a73a9422eca437ccef28660fee0fd83fb194a21bc539839f197a33bc65a855b23fe30046098b4f118630b265ec86f073e29cc0fd83fb194a12742b696812dea2d3c216838f275129ce0fd83fb14e532d643781fb07f632941c8977090df07ec67883a510dd32361c98241073a31a635f8e649863218432d91aa97d34a8c3819378973708dc1704a158aba46f21fdc569142a33bc1fd8cf1173631242b88c7b073e5a04c658b4f2602300250ac56507f633c45cd8571189231ec35e8759142a24a44928dab17d20e4c1c88b4f180230b6091974f2e0a287c66b4be98fae4a5a5cdc7b319de15948c94b7b8246077cb8243fb87f619ec3b495b287f715ccbc285472646152c38c8c7b2b66507462486cd19c60fec1f38bb318924f049e5486f8f6e1da443788af110e2da463d8c4929421f243e391f3176615cc3568ce3194a0f9c05e843108dd2da62ba9692966f14ec2b74a7783163c8a53ad2a11891198e24f988d29660e3449286630f7521be678886f0f9215cc539c161194921be67887c90aea15cc63d8ca51892127cbe84749a5324a044444541882a0fda22dc2e50e724b52219c75b16f50e0e091879f0cfe10ecc3841fba5ce323443781fb199215acb4093e5166e32d434b83832b36074c42f842f9b5651f21c1d2e7191a07ec664856b2de909261c796f483f707ec2a8886f18623e1c1c1839104922fa21c1c6990e6e1eac22d891327aa1d22124c699070621fc1c98b3721fa5c24c198471325a330a0fdcf870a822e6c124815b10de0e0c4078c31017a068c9738c8d186215045cd8383101e09240ad98e518d2482c36080bd048621bc090842f10be20dc46a81fb052910be3b494a9142e2fa20fdc6c1017a090c4378383249e29cca26821701b2594465e83e7121207ec237846d086610bc20792488a8352847c3424990de4b9c6468383101e29dc53a824918622da45f481231e2615045cd8123087610e433d86850ce64d341638c2d283e0eb4ac280328a8310e421d82ef0d3209f412180bd018e34dca3a81f72f065e24bc080330a82069408d8113034304840d04b6990de3e1c17a8b6923a20e9c5cd424999962cdc9738c8d0a9a1cdc39384990e220e0c44c824917d243f42b284c5022a46fa124cccb166e4b9c646854d0e6e128c634849910de29dc53a82e507223e1ca508b9b238e2174490980b123e5b5c65e8cc30d921a8c1244ccba5ce32342a6871110de093c7898f0f17d121be1cf886f19953c4e59b869b072609049738c8d14ee4db49a287191e264f7414896e5142e3e1a9eecb370726090434d936d27ba4d12789cb370726090434d936d1e254f7665a83932cf60f4c2b29126a6db4b9c6468a7714ea128c91c854d186215dc21c843b19960bbc1cf946d2a2a16e465e4f13966e0e4c2b2818103065d6ca838f12a6bb0834ba34291895212ac3398290a68b4b9c64692c90a9256842c053318ad6632a980d59b239a63aa973d8c70705480624e94188e3f1c7c1c5445b8e061bdc37e87052401114e22d865b08a54ae62e085bf0ca1474634c9762a23f02c413850fd879a0f4ca1c8cb4a1934ae40d54f878d323e1c1c98b3707222fa4091974f2e0a32d40e48fd7ad0e4c74a674f8799960e7c6658fd71f0e330c6658e65048609045cd8b372192244c8d29299223d43261208b3704862e6cabc90c89f0f332c7c39157166d399673290fd0df654428abc39322ae24943eb92e4a2af0e4c12086b10d1a0e7c87ec7bb0dea39927c3cccb0d1a43f45f496d707221ce44899331234a3e1c5cd50fd99961ac43468a7705d6))) (q (ReplayFast.packedGroup 6 0xfc0c38079008a01f47bd9125224e44f425c8f7f226d449603c804500fa12dc25d9129224a3dfe2d1852a9ef7010401f80451ef639542278f7eaad7010401f817caa3b2a046fc8592a8cb34fc6a689d5071e258aa0fd00309723d3aa0ec3e724ad4c663a9848132114ab63a9861326c9492634685612aea62dc48e52318d261a6c4a5515f836a061a7c1c69b2dc938b62db928d10524d22713c56d23ad318ea5a838f18c5373e5d08e849a9f0b9439f85650d32353a6cbc76f02460bac58b4d8d87a647126b8c36b0775353e1c892ad070d353616397f69a871d1cc8e4d3f82460bacc6b4d3d848a1aa4b1c4d3980aa0144342867b056117e6b5682990bf200c41084d2f81c663da692c0e5246108be11784190bf2193a050c0a1018d346eab5951d2ce9345614382be9a1b1b5c20782c29a1308ac1d7834099f7088ca0f490385fe3e0a439cdab2ba1202e1d292488a834594230915e80c333dc704854100c2356c0bc81751ac612ec69e40f58ea21cdc481877880c3150467b8e0900c205d40bd8d9501ea111c6c740f599ee1504030817501ea05bc67d85c50b7e53b470483cd02ea558c95e8d870cde1c3c0bd87af0b825fbc67c97012d9e046c5f7839119a503d62a0806102de33dc0ba87250e4619fc0bd854d1b2a382438b85bf1b06033c06e8d211b1e33e408d84b51b2603d4337870f0f5e365434082731afe4ca4684956c81eb376c191834680c3150467b8e0900c205ac0b98d3f09763652030c54119ee1c8c392811319f233ec3918725022601842a0867f02f250742a680f501a234542d6931b032a35d207accf91a36382467c8179097634c2030c5411016018407a8d0d02f238244398d4d0976389a68ac1951ae121ce7048873096a353a686ccf719f734746b640f59c1233dc0b58d93097234fa030c5c50a8216fca768cf700c2018c391872519f2044c0b580f4901733dc4058d9310e634fa405c5410e461c940b5811319f2202c0678d1b10e634ba67cc03f0b8a170ca32487389723822405ce09079a350a2a0ccf71c120f3468b80d51a1a15046c1880b02ee350a405ce09089e373a2a0d5111a2e032c67b85412fde0ec46904541aa2233ecab18d0d19f2150467b806100ca018c7048d150762364c6c096cf1b1a0efc26683ed101621cc00796689a2b544467b83b11ab533e638b872319f213d267dccfb1a2d343668b80d71c46579467b8d9a9a1316846cb4cfb81ae388a67cc4152c4133de06980cd1a7258bc67b8cfb19f25ca47164cfb81a634e4692962f2ac634540668cf72fde3404b808d0d0bd63424028931919f5342670485bf0b82010c54385cb19fd33ee0698d3919f634e40698d25019a33dcb179897031a3422c4bc29f272534e606695191a715c062e085c32e01617e14f80c0aac7108cc2f4d25aac654646924d2d9a5a063c6af588d88021f92c42c4050fc958a614f962a8c2316fc2e2962929da1842bb0c0e32ec161fe1af96089abb36e41978d5cb0f7089410e82231b5e376c6f158558b7e170430c8613151160460299810983b1cf460e5655809e59062019324aac703640698d02a52705040998d609c5b062467d4db9809e01346dc4de1b0aa383a6a3c13f1bc12fe610992930c211fde71696551c25025604a809d030907fe2e096411a8e5ba430c8bf881eb35fcbf78d81037603d404a80df1a7e558c6c387f703fd351e2e08d472c8161ce33b85bf0cde170432595d30ddd61c661e83931619617e2df85c130bd5c962019724b0bf1b9c9be58559c4e13346b1534589361312704d3451c11613e5e3839315ed4f7672193dd1c4551b639a869328d961060a394c487ef105c1fb58318e2e1c8cc12c05300ae13d2c10c66f0e1e1ebaa32c05128c9604e2108528b023040493f580b820259ba2a0c5c10b861502bfed30d2c655fbe115829b25255f8e04880d501595f4609d821f05fe0d4abc0c2252a895dd604780acaec30a7c9e841ff86020462009c1ff0bd6004c1f6575981ee04c409352e184761e34970400d801a02b2ba2c7250e1e0c74a87570987fa574c6cf559384c253baa0dc73d0e722d0a692c0cd01b2349296cc6770cde564c96c941b0dd54b6696c866f11ba297c11792e0add3183430583fa9a3b5ba40c4818b1a395bfe36d927724bd55be33b866f0dde03bcab753238e2e16fc2e0870f26461e42b74cd5b032a3482b72c24125a937b66f6992f18155b3e6c68d810bd63662b29d6531c855b1e34987352dd2508ab60c4cd2d8d594e6e085eb1c2959367218e090b9636c295ecd8b1b31373639d92bc9a87350c6e6536d99b64db46024c6da96a31b4acd561b884a574aaefc23b25c1574e11c92b89b5b16fc2e293a89b5336b467f84491b514ca66c182571b0d37b61c993289bd7341c6f584491bd94af634992bcab67586c6aa55a99ace06246bc4d599ab2347c0c78d6cab4308bc108559584564a4aac9c5c10b8a0b741688210ab171c5c3878792aa8f1b9c1de4ddd9b6a17ac6ee42db8b7e1714021823105b607ba1fbc5c10b86138c1fb553d8a7615faa8fc775247d545e38788d2aa231c5c39285c10b8a0d142fe95169b17362c6bf550385ca566c120818d071552ae17f9564a8fb1c94387831ca8eb00ec10f9324a7df17142e193eea8db63f42e6541f81b20f926e5c1412649350e6a184b91b95) (q (ReplayFast.packedGroup 6 0x28f43ac94252b7628324a4c0350ac216140e587370f4201dc020804500fa15bc4a4848f08ea3e548b184b92801252601a81cb286627720e5c0350e6e10bc0e58a7b0a172b4ca804303a34a0c0a0e5ca49039600d400c842f008a35344aa85df24622524aba89130a1610a24a4ca7b006a25244d58a6107a6178253dc5650069294616883a31ae125566a68a49039600d439b842f14de26fc4aa8561071e0b9434d8241073e4b52524c041007e06d42b4818694530f4c2b285e09267074c4224035949200d2181c39f257d00d66a6895f003241e44e6836b074624cc3b8842f006a28a43a19425153a2adc18192cc945335344af8241003241e44e6873f06d60e8c3b1842f11a61e4c3048a7b158629443588515036a28a41dd875909360acc6318a9d0c5e2adc2dc93d694f735344af8019085e1b440e6839f18d9294603e807900321d8c1b587930a4629ec4698609085e2b0c3488a510c5e2adc966848112522364c6e4a5180321d8c1b5879311a641e44e6807b00fa010c54e864f03a6467426e90b69493292436880190e82350c00b807b00fa1ec433686750746234c327820f2f61292669e80190e82292496189550396006402180450e824b0c12a89be949300640e68d430e824b0c5464a3792be350c4a549518d621b6a4a0c6a132992106021804528c91786a29931d2389173639d98288a1735346e344af803210bc35886b7148641f451e41cd808a2a742ef8ac2839741e400cc50b085e00640e5872d0b9a210448991a519de073430491de839b10bc00c81cb0ea2173448991a50f7a0e6448c88c7123636ac285872d108216dc0e6824f0f4260ac3bc8777069a12bc25a88fb05c65e5c2f089508a1710bc2e68913234a4b340e5842f0b9a244c8d28cef0a162504c3e89ec9283072c21785cd1226469485345cd8032073434d81cb0e5a479a285c42f039638a467789f289831a7c2f141cd803207346a68d3f1b8d0736217801903961a64b6a86b10d7a25020e5c1cb1a9a256a0e5c0190d361cdc21783a303961e9448d89131b5623648d292cd15625504107876d0c12452c4e294b5152a61f41fd86b1255e4b4c37e823d251a10ac4fc41cb872a34fc4e2406d8ada01b2055c56d0a55006600c8d43085e02ac69f81cb1a7a130491688b3124207344d9894b071e4dba0e6d22d115a22544578dab093a1cc421787510b6e0f4c34a95b925d61734c4488fb0c120be40e644c19a86010c02289a5146e251412ac3d303a60e3c84541cdaa8226ea0e5cd43152a271452495b903a634f44ad40ab80f20104022807d0ad602ac8e8852b0abe6312055c56b00db010401f915e803301040228ad11cb2006427f8a291c9601b45288569015612d425b8f8c815701040228f9b097245aa036cad10032142c2848cc91ce21cc4217849d085a48b445688b1125638a45618eff12be1a74055825520563bfc4af8933085e09f401a8043008a074c0e681cb153a1f5434f987d1046178c55b81fd0c121adc909949c803339c45688731085e01b400c8017003a396c528849d245a15649e988ad11622a7444a892b098238a4561978730fa273455b82f92939396e72c8cc900f201f40228e5b089e45a48b78e4b0a4d396e72c8cc900f201f47388ad10e62397c4af82610ad2396c2938e4b2279397e21787510086011477f8ac31c52538c4938a9d118e1a9cca487769cb7010402298c49cb310bc72c8ad099932b442178cc91cb347446fc855f226e27fa664cad1008200fc0228cc909fe28a47258e5b09723a42725c42f15a21d442b889ff14a21af49424cc980f201f45688731007e01146648e8f1d224dd4293857114a1332603c807d008200fc73a8cc90ab212ec5288e591cb615c42934cc980f201dc01f801700fa3a8474e85270b46168426e84e113fe030c72f8cc91c9539d601f8e9f007e166c7524e7195a201e4021807d1ce239d42958df9216539d602180451cea426c02080431cee113c7b284b9215939de0208043008a42647b04e75808601148508e750082010c2248e770b3a429425c8f629cef010402190af09723d9a73ac043008a166c2d3909d089242a2738c079008200fc021804500fa39447388e79097212ec73a8f7f1ced479e1c987a49003012c40051dfaa8227b2753c03f008a3a9c8b884492315254655b89511376074cca35137a386477c677494193e63bfc4a04e119c224712892d1a51c5142d624095d8a14f33bc4f3509ba24a426c85a84490b42429a892c043008a113c226909d0b42425a820c5b7262140ae69f89cc9f73479c33497549ef706547e14eafa0560c048204abf9ffa53647dc442f9ef6484421749158d1a2452217c42f224a34f44b18d43154a27540e98d43154a211602180451d5d10be89289d51ef62b7c89b8abf154a547452c842f0ad221140da9860908b074c1ca815b05ca0904c828844885f074c34d83950e7e2a042b0842eaa3b44dc0e9869b072a1cfc2ad842f8f5610bc48d4abf93aa44dc34d83950e7e010c02285df0e86179456586090c5e2afc2b286af0f56246c46c869b0db211dc50354658e8650da89bcd4d12c5449683c8f7a9eff166c2954f7ba94234fc4ea94651ef615446a689631efe350c2b58aa532f229627bfc24113aa0b9456c8adf28a6244c48e91f70fb20e2c0ad956b034a06d4a8e4f7b8082) (ReplayFast.packedGroup 6 0x8442e590c7018225dc1468f1685f3240c2f282551a86006403b803f002e006c021807b00fa0c0473d876931e60e9432a91f30f8e425485c82110cda19f483d96390182086c1708f0120fe0a2404782f92b91240e2f282551a86010401f8043008a01ec03e8f911ed639747c282610ed263cc1d286550f8e3e84336867d0b9658e44a54859875a2162422c76932cd179612a875d0e8265a43d84541807e010c4a244af817a539224bc73d2901095607e85e513aa150456c8d43154a010c0228497159612bc12a8962892f01b46a1807700f601f436886190caa125c75345e581fa150456c806d1a862a9403b807b00fa57c432a849715961864753454181fa15048f18a588a8303f40368a811a862a945038445996a4944c49428f8a823ca20e6c43124b2624a07ec4451a86073448186bf01fa0a3c4ee97f707f62a54159868b073a1794558860b2b064a622f2c445051e277407e8d3f138a1aa4b1c82e512060e746a18a950e7a16dc0e683fb0d1619f411e97f705661afc2f2926b1252249ca2888fb0ed6126c51245e5888a0a3c4ee80fd0d5258e4481839d1a862a540e683fb0d1619f411e97f705661afc3a7945112524afa147cd3f088a0734481828f0bca01141e9912a8bcb211407e89a512b6240c0e68d3f0bca25ac17d895e908b111448181cd1a7e211414749a59206073469f85e512d6111414781d3134925ae4df82b5127517960e68d3f00ee006403d82e1007e010c2f2893b128b41fc5198e7e8bcb01dc0e6801900f60b84020804320fe3dc418090da851f01dc00c807b05c2350c0218a8d129626cc15a907f21b6010401f82610602394a07ec07b039a01f42228d430ee219543a88d3f120603f402080430bca0a3c15982b52fee28dc49d872f0c320e74182977905f60bf47b445e58ea211146a181cd1206010401f8a8d137e16dc397839d05ca536c49291cb2556056cbd481850ad6290a147c07b039a01f42228d430ee2195469f89030d7e17943549639047a19f44a2839d136a24a44938837118e63fc1478a6103ee4ab4543876d0c01251693289028bcb240c07e85e524ca28da2f2c4451a86240c93289b3073a522a222cd3f01fa27342f281cd158611145688945224a23a2222c4450082010c506896b1ed5283648181cd073a03f456191c713ff248449692be92d70bf44afc36b12d5179607e81cd15861794481444581fa07345618903088a179615989fe888b283407e804100863bd4481824301fa07345618a0d088a257c4208a9d0d16010402285e511d225442e58f91060244aa2f2c9030d7e0dac1ce92dd05f625aa222ca0d01fa073456189030d7e006403b803f008a01ec127823f0d22074c1708a9d21c639fc6e987430bca23ac22291ae941b03f401f8ad1141a39fcbfb895f1467098486d4a0d81fa07345618903141a499454e4a0d80ee073400c807b05c21d4407e8ac31206010c02286a72872179c2f189cd0e5618241ce830505f65de24ffc2b513fd251607e81cd128a2b0a4ffd7f712bd251695289fe8bcb010c02297c10bca1a24bca41cd839a251401f82f9141a09647454a0d928a07344d2c2f90086424217cc03f00864daa0e6c945039a0e3c17c498985f60bf47b5496b8082010c84383011eed0be617c95f1234e1544af589c50ea2240c1ce94db124a521494491cb236e269217cc90301fa25141d0823f0d7e1efc4948837289a27fa0e6c9030da203f469f82f9139a25ac0e6862515a10c16172830492d703f417c8d3f139a240c4a2823f0d7e1a5c0e993491c5a20ac43a91c5007e010c2228e6e85f334fc0208043008a350caf592c31be642447c2912b0e560f4c4d98a9505fe0be43a884b9096653fa4a2c03f008623dc4c4895b0ea203f451b85b7120625acaf8893b0d42469c2a899592962249c4a2849d284e63046fc496b807e010c4b5498981fa00fc02195eb12d723dc4af49039a7e03f400c89911206260c96191a70e8200644c48d4312ee01e4022807d0ada14ac6fc893387a645a2481c01912ce006407e89911a8625dc34586b10da21cf4020803f008601ec03e8933126e09c415989dd131219544b587510c32571417d890293bb1d04a5b4933803203f44c88d43126625da4b5c01901fa26446a189770d161b4439e85b70082010c022807b00fa262432a87510c32563c2e78f69213e230c25995b4839f0e440e74949ad0e244c8d292be81fb00644a48d3f12ce0e7c07e80192d0e244c8fb91a52b3626d449b8989108225dc40d896a9293252407e868d008200fc69f839d2ec626ac0da8a4902fa49344d241cf873a073a4a4c0fd129224944aac7d7183d2526a5385652d0e246c48e88870fb20064a14896a918315448af44af807e010c47b442f8d86330a0e7c24318d1045e1c98e6481fb10bc25790790f42045c35180450bbe01041b580fd1276252c7eb83d31f220bfc88340fd895e01142ef836b0e6e006407e88c112ed03f6b438919112a159439b8041008a3f5c1e984691452073c7c891070c1255943cb80fd30ed12be69f8019106212bc3a88989138a5a1c48991f7006912be00c839f29b61eec35e896a885f34fc4df9687122647dc00c8983006b0e74a5440198032315c01a41cb8ab61cdc34c93b5245900660e584af00320dac1d18763129228cc01a842f2d0e244c8d292cd0f72)))) (q (q (ReplayFast.packedGroup 6 0xc723a6c1230e99281e091952c8e1b1c3438787110e160c324fcc14f02a21e5a41cc765107120361d3880c93e700a4c4149ed8ea664224f3c75927fd27563b6979a91931cf446449118e7224424e6c67331bd271634f9752937f1db496049bb87a638224d9c68f306526ae00b842504724c2a08cc0f70231269609196709343025cbef499d81b662324ccd07122b2064c7a143858fae472c17295790cba0e12086c34b06860434bcc49919fea3d040c7906e9307062c763497d8ed6612a3d6c7ad14122a0c4be898315c525f69f287ad1506282423a802500ea2a9c1ed89678abe0f4c8b1495f8326066c7de47ad92ce257c3d64977842e4f1468a495f88ea157c028897c8f5b1eb44b3895f13d2264449587d912ee280c2af8021003e008c012899909025214624499980a2014c7f68f33031e16524c5ce6b20ca112482e4977a5de26423d6c96712ee1eb44c5899f0e722644cb789249323015ca5392cd13de46744b6498b92ce25dc4c1c0510ac6260a3d6c9770d32259c2b180510f5a260e23a897d92fa3cca3d6c98312860e4c9b987ac93070094bf6497d80ae461c230917a92ef259c4be89770b7e257c501805500a6365c175835f13060d1c3b18ad488f3015c029847892fb25f49f28ad512ce262c011807313222b1c31e80450de20b640f6499180a2014c23d8fef1e6e02f40cd89950746453223cc4a308f125f64be898ba7ca280a4bec96719de249c4638929110e1d444af805700a625f44e88983094625ac399805500a613ec3bd834d28920d041d1899493071dc4038805700a201d42c08a2d0a5214048ba497da73a257a4b3c96713c525de352953a92d71dbc27a44798ec213d205cc42b08f202e42354967a3a2476453f856523a2009403a83d712ce0f4c53285df14e211dc8c3496780ae01448b18f2708c245724b1c19303223b224afc57f00ae01444af8f0f232615544ef495f8afe015c0288f0f13c5256e120839320921e924a5c3350e5124ee0dd8d1a863f048c18f493782465822499c1492cca549a481c6371df5230612d97e286ef005c1bb4655802e5a7a18ac2330e520c4ca9685d90caa0c54361935c910b08cc18895f32ac12166203803d01b604fc3ef4841806e032c3ea44a582a2107429585230f0a5afc18684a507ad1f1606980db1d35131e221857c897f1d8c3ca43f58eaa1acc1f386130bde2214233431b868252641a242f98d161d5428095c2851f1acc46c888708ee503a12ac42b0d66119a07ec691047e0ad4131407d82460c6a03dc13d01b6262a03cc4c70df212fa03bc01701164be411c879080db005c078920325f21e42022c69f0c7a5cb2021c3450bfa0d1a020c01700a6369a01fc7370ab64ed4c2e401d8c6a1ba200bcd3f002d006e8ad828d21a9006639c83912ef9005e00b807913e601dc03e849101fa01ecb2889ed0032006c4fc86530c263a9a00dc07901fa594400e801b008a1d74cb4985a803b010c022807b00fa210435386530bc5006600b89ed00f227cc03b807d092201ec32789e70c163a9a00bc07700fa01e42488019007e010c03d8017130611dc00e82e1237e24da00ec01900f2005c4c184770d6601b44c88699085601dc03e849101fa095400d804300f60104147891b110e236423386d907c2182400e9891042225f42f59076808309540208043008a425c7c5830122450a3e34c87390f4a1e8c22782f8803b006402180450c12172cc24401781fa095403c806d0f8a2b0c39c885908ea29bc4608399017a005c2ba8573143a4e1c521401780ee01f403c849101fa005c00c80c1007e0074022955907ea0a3c2248e4c91831f1403c806d15861a64bb1825490b301e412a807700fa124400b80190182010442c80bd1d620c04788485980f201dc03e8491002e0064060804310b11f1603b807d00f2124400b80190182010c23b87c510b302f477e47c580823e5c12a830122690be6020803f0086395c1808e7281fb095403c806d01fa00644cc8adf1596281c35a87390d1a0be4540847b23a6246c46c88590db90be607e806d15be0be407e825500f22b2c50388c1123623643e2890315b201b407e8adf00322664952881b056a2a944208962920703f400c8999008601143048619154a178c35392a5056a258a3e2c06d01fa2b7c39c801913321ad43e29278918303f403c8acb04aa010401f88c100da03f456f87392a01216607e801913321f1615982b52fee258a2f2c68d31f515063ae87c684ab09544d58079137e00644b38077002e01f406084952db6267212ac54101fa275440582548a8303f43b489d484ab268400c896701fa275403b8017003a01f4060899d2ca20fcc9b389ba80f303f412a8079008a177c01f804311ee01b407e98f315be258c5148aa484ab03f412a98f315b1095607e807931e600fc02188f701fa258c0368adf072a1ccc17280fd0032266411f806d15be1a6c12a806d01fa2b7c17cc5610ab62a045248a5884ab0e6c96a4079b1e62752036c041008601b476f807700da57ac00c807b0e821ec435482e105f2259c49d896b0a8101b612a8041008601b4091831931ae526c38d866d0f8e21643e2406d85f201b46a18079008a01f44d989ab138a14ac282893285f309546a1801900ee005c00d8043008a01ec03e85e505f2424489598f3074a19548f991212286) (q (ReplayFast.packedGroup 6 0x1d744fe930f0d7213ec28a8a2709360f9c02f8922800b000c4988959060e011454d8005144e131427d849b2e9218244fe86b72b45144607482e0898b24c44ac804500060c1c54d874332a101160018307098a011428897491545144649897491016279450887370eb60f9c288859986d61e5a022c045126218242cc8aa31016284439b89e50eb60f9c484851111a2516c42389b91361166630489310d5e1d0c2cc8a0506d61d8c3c984fb0a2a1cd451745998d1a24c435792111016263c2b9859912d2276c39b894f0ab6510c44845998eba1d0c98785732422182427d85b90b3217cc39ac3e70936248a2f9d3a1141516664b788d712e5099608297b8808b24c42dc804524221d7413286090b32190c31e89f1130202f440589f1126200dc1fc8a1b07ce235c52085731d2a5464796459993ca2a2cadf8b7f1422235c51a4265ae9263cc5454045806e00ec01e8aa3126a2b2431e869f008a23744b08a05132e1a6c11f842b0fea20a443b826514d21152262c931060e000c26289e50eae1664ba589f08b3320c49574511807a00e427d85151422126c92b94690985131649887572911017e30488d2800b14543b08743261d000e49884c51446202c56b8959159e1cd439b86b70eae1614001805900b6017c02e86990aca46f42cc891b1226144443e88d5234a229c4528e8f104e00142f994b103f913164988959159e1cdc4fb84c515ae49f4493889514dd13162628735912a3042262c49b0e6e00f401c894f268a130c523855109f615cc95943079262256434a8307159e1cd473b88cb113229bc34a8959159e39dc465889910fe230c44d87350b0a00dc01e856508b2114c747866109890c1e1838930950b1d84c0f44c580b2016c02f805d007a00e42cc84c50a221bfc4528871000a121c30585ee94df00f401c8a84860f0c1c39a86951cee232c43f88991186226c01e803914de2a162b2934494df29bc1b5858500b2016c02f805d006e00f42b284591d1e166433084fb0a221e5c4528609000a17ba537c6ff0aca60ea183c959060e1d5c3ad8add1016289a183c959006e00ec53794cf149e230c46691a5113621341838add0ae6263e1d29466860f256435b830726d2263a183c36b12b209f41d18307250617c4560860905a25d94528430783ee000c02d805d007600e41b5954303fa54344e5882305c61cf4427835b060d299e3c683bc929f156c4a74a3b86ea5f1a4e1c39906d60ed24dcc03b00720e446174959a40e649454980391476291c2b398cb2d02270c4ac94852dd209244dc4a3bb24a2a4c01b803b14dd26e61728a8c926326e451d8931156a00dc01e856b23b2469c9ce8aaf15522a14ac688cb10fe3a9c55e976b14ce157c24084529d4f24c455a89b9147615ac8d38aa9007a4e7454291d9155e563489288c29cf31d1ca5b49ebab6e47124dcc931156a00dc01d920914de2a124a7c49d307524c6498894f072624c44a7869b006e00ec972891b105a09041344931807600e449889b90e720e4417283091092246434c9578926339e4533893113d600f4704803700764ef454286932d8e39dc2a888cb10fe06d4215855d08aa28ec23b879f269a5dcc5544e79926227ac01b803b007a10ac34c856308b25b1c43e8a8512364ef4abc89b892f7535ca2349318d3239e44988aaf0e5a25ecc798abd0ea20e84a384e7995521a344bd8e7913d602f43608037007a10ac22a8e9d90ee22042354e7988ee27aa498c97b13d624c45548477155227ac73c881b150939e6554868d13d625ec36097490c121b6477c88ea9ceb5354494493192621a4cba58a8492630b644f58037007a24c474e88c310ee39dc542863d1cf124c6498803b007a01142b28e749d3b22044f5944914cd3a3e01b803d2fc139e637884712435011616c80450c7a079c37889171c160de43cb4e77807600f439a85d09ceb5b1c5424e73ac7e0c0440f87fd023139c617e9564802f005cc084e6f802e4fba732c0172415397e00b8f868707005c1c1486f802e21ba379c0170de5396e00b993a9cb3005cc0e4dfd802e37f272bc01721ed394e00b978a9c9b005cc174e4b802e3f62716c0172f11382e00b93149ba7005cbbf42ef802e0bba6e3c01725f1271e00b89c69b4f005cafe4d4d802e480a6a1c0172bf134fe00b95ec9a7b005ca9c4d2f802e53e268dc01726b5345600b93a69993005c8cf4cc3802e4d5a634c01726ed318e00b932091df005c4774917802e245a60ec01725ed2b7e00b927e95b3005c90c4033802e00ca045c01701152b4e7458259212110f6052843c95a31cd498b4acb88664a04c754ac3a4d2497a108c6cd0d920842384d4a10e112ade00b842123912ac69c2819b03263f121c0c2d907012676027899c92b71a6c4ad401985ca0062552c04f2e49116e1c8845a8cc71d6433142b780760ada54fc69530ad23ce34588f2953b1974cc244938eb2124a54ac73727292a3634b8c1c894b0f64252425588ee0952405c76710152a1e1208c62950319ec70548638d7e218a1c4c215071129ee39d988891af1ae446b4a6f8d2a5cea530c72d153d296634a97e4823304c408c4a4981f2591a521c0e330bd28f614d8d2e946f0854b624a178ed2285a519c2eb258d2896358997e894f0bcc253436382460d8a50ec1232e09283609195848643048c190431d8246) (ReplayFast.packedGroup 6 0x2774580864f0d6228143a793b8940b2774904805f0e8227da36ac2ed140a269c36a95eb05da28145ed8ac90d6248245eb874111a60e8c3048b5d056a5f22564c2ed140a0904af58bdb24122f5c3a091d717c248445ae86b50ada2f5430f8bbe940b0bb43278741241257ac4ee8b1917e22814564875d13ed2c6617692090e822c645928e2717c52c96120874123ae154424e873b07a61b4c44b84bd09f6527a58cc64f140a0bb43a087b10cda48244708afd17ed2c3639d91eb2ffd2c2e8fa92be95fb0e942a049eb996a0f4c4f54aed8d6a1acc3578b709593336c9b695b8955302f43e04657871e195a4e1d557231125f65cc847716d90bb6a49874105da234a26cd0c906b90bb690489dd0e82475c1ba82ed063a05dc5648031077a08c49148a0d23c61ec4337866d2bd61e6ca4f8781084a12b426c946085db1c6c1768c8326fd25ce23b8b0a9097125c42591c4929b098447ec5cb00bd20d6041808905c11b6e80890210dae40a2327c74123ae15b41cc87b10cda4824af589c3293e1d8c1b588d3076e4f3c4b982390c9e06b44be85228dab1d8c1b589728caf0b94636959b0c12217c42e87971b5621241a68e1089633ec40c78eda88db0224042852280f30f4c465889900f10df61cd8b66859f10b42aa853485030e641dc405f85020e8c57686d5168a0a041cc805f16620b3c59f92bf1252221ca248b0c859f1b545a2828107320df45a094c9124a0e8c16791cb15da2d0caf88afd05ca525ca428b2486fb0df449295eb059e2d0a1bec6d5168a0a041cc9299294e2cf483e8aec859f017c59887d723a9017e1408399059e2bf402f8b43070a24941be83a315d90df636a94a71689017ec60805e859f0b3c5a0837500be048c4a688d3298e191c28f8c1d2f8d0b3e14083990daa2d143a883a315da090ca588929106e195cb0c405f85020e6459f82cf124e2494463837d1632017c5a0846d16860e1457e82eb06be0d8c50689db025a48a474283470c261db459e446db2062bf417287331c4e63fc385866d09362e5ca4e8b3c80bf0a041cc8b3f059e24949038b43070a2bf409188fd0daa2d1449488d90d620dd4be382b300be1b6a1becb3f059e249c4638929110e20dc36a8b450d620a041cc837d09f614545a087510e621ddc3048b7f0c262bb459e8243161a02f4a2682950dae07dc554846c86fb1dbc59f82cf1252221c1be8b250ae2575c1f0825516190df659f82cf124a4a240b097d316190b3e14083990daa4afc5a242cda11243c417f8f7885030a045a182cd1682350c1be82cf33022bf2167c6d5168a1d4439b83910f4e244c8d291f7073e12c2166c28116861cdc6a1837d036a0daccc083bb106a2bf4159836b0daa2d144a687a7122647dc01a8aed14a20b341678b3f18c61ac4a7492789a870a042b28b4286fb0a045a18b310ac60df436a8b45073e4552487c39f27490df61408b4306fa2d0439686d5168a1d442a8890e86fb1544140837d1a862bf4aa192292925350e36a8b451686506c9a18913072210a21bec36b05022d0c36a8b45076a0edc168817715da4ec4a5383a115fa0e1449242818daa2d141408b410ea21cc46a1856d1cee2c94216849d0ab23a3c8d398ff167e38e489f86890d620dec1be88e29d1f15648aa4e778502350c2b68b410e621b545a287511cee632c3d98e0115fa15c417287bd16325d7c4934e778daa0e7c5a24d4396821b545a28b311bf2157c89b8b0c85031b545a295eb240e2cfc59886b10d1e12048f18b25250a48b437e8757115e22c4ca28b3d11b225a411e92d30dba0a0457641b985da07ba0dbc1b9036e350c72f851d0b5a1bca6a1c1b9036e350c72f84892bf53436245848906ee1e5c37383ba906b0e4457e883386ea611a36ac3a523e62cf4c798b3f294220cc5a0864b0c261b5457648338ed20e943e3867732ba1e741b5883303ee0d0c1a087132d1a1e4a419c769074a1f1c58686ad23e62cf4a508aed048665741cd80bd052a20d44199267251210cc58c8577306e2c92617c575254d30461119324870710e41c14b7f8c12184caa08b3c95af05b481f45efab4e22ba265c75524ce231ca4e85ef09961dda567d5dd24f509fe336827e959307bc1b8992a957b1cc48c048db91b64e3255acf8105fe423a557d40716a525ce4b983b495530f84b994aa38abe65da54dc08728812a360d2859495171a3c240990e94df0e4c57c4a69b0962aca520c73b0e7e2fca51ac2472dd50f1620f83c507b528be2a68107023d289e07c94aa944703dcb234a1b8d1e2364b5a88e4942316e41f39214870b0e441c248258ad650b232fc6610cbe2092505d40d12d12816c63896893ef5c1ca0893d293e3089c91549e58d4e5cb24edc2eb00f926e61128d0c93630544b5049978ebe18bc3a18790931f1054b8849738e824dfc3c989ab076d25be383838692d305844958861295a24ac3df4959882659ecc4784ee929f050cb364935885a28542ae95e692471414aad48d1868e01f4453c2293089026e04d80b28413082431b98be914b0ad4825489b872226a2423c1b1035a397a414c63d0dd11fd63b0851526951cd685c90a30bd641ea2f9c0eb092113167308e9f099a3a5a22ac48b27e50c1e2b68940808b00dc01e842b0d1e11dc22a400592124a0493e4003926225641838003008a2a6c3a1800515ba))) (q (ReplayFast.packedGroup 6 0x3e8436b8f969dd3062c7924ecda30e43ac36b91949d7f3ba4766818b03123afa802d1250db6062c79b5001a6c61b6a7ded0811f7a3b740c78fb29f7b062c0c48eca9f5f038c03b4b3d9f7a3bac0ca900093073ebc59e8983200918ee31d808aa24b485c81f5025a04a06247f94ebb8322064c75d4fc19f82066c777512380724c9277bc0970165151673785451ded06e618e81b906313e8e39287231f4543de177831ca0b701d403885229def05942a18ef70e5123f602588fca07740ec36b905aa1eb1074bdf50d78112435a878c08300fe149a86bc0850a4d3ebe59e8fae842306fc10850c9827e48ea861c66f0d0209e2860c2312a620c8ca8650bd8cde1a0413b508d8ce65112213c66d084d0fe620b83f8a1170904abb4f579eae62427bad69121153d5e26e95589eab0e445aa4f539b5e354c6bc8a271bc53abe7578f531eaa0bec7ab4f639ec63dd47be82ff21193d8e7ba82fd05f63d8a85dd97b2f96334a841c73924bd3dd68418f75060243d281ec191031e3c7247ec04f11f93946368848131a1374636885c10c964de26e2c039007600dc7284da180565faa681ce0904e2340c6e28dd1129a368275ac41727152afe75a8abe9fbf5f7c7b094369f531da418d4fa382262b7a771c4212aa13b4e025903c9d9b3b4c0c78fa892bf3b0c4af8fde9d6f03647714abf957e3adc766819b1f4542e60398e58a0bb417477150af8312064480e505d81ba4172856c049011e00dc3f187f30fda0ad405650a9814600ca851c3a906811fce42087f329f540f602680491d7140b602a822b01153abe75782fd05fe40b2807d0a320212a1e54381fa9f9b40f480781891f99429e620871b28ad42967849011032a3f3a851d03f03123f3a850cab11e4a41640c78fe69d5719d4125824528d53aa67548eaaa13f035c0658f369f1b089c7c64fad9f5a064480d509d9f5a063c76b509ba0ce3cdc0c9914ca13300a40168166a12f48349394fd981b63f62845d68f02cd3af674d97751e6d3ab622480ad011e3caa564c05115913aa6756818b03123aa2756cf49032a3ab275aceb71d7a064c0c88eb4a11342248c5840522e54226207840122fd39a6118823706313926b4780b29c8b39247228e68a0a341447754e4581ae03447224e699cd2032c7754e4981a6036c0668e48802710140095081a0123bcc0ca8fc4a0a3257c828507d9e6e063c7f75079865626627ecc0cd1e6d3c1e7ec8f5c9dc751fc7718f069ef7106c7bd507784822842832c1af0366022a7fec58b21cd3fb6346872d2dfd3f46784903f031e3f3a7bdc0eb1fa13d3e8108ffd20cd1aae1de81551ef5174e2e986aa9e8f04e47f64eab9d563d3c0c78f4692fb1b44240897ca0bb033c775504b8d56026a7fec1891fdd3eae0c78faa9d8301547fe48fd80923b0212cc25911f9412601380b2a0573fe40c78f449ffb0bbc01981bf06413fb609e81311f7d3d2e09981411e953f667a6818f1d653f46b47971a9f4f06247e84f95809e62127c6c4112c6d21663fc88589f0f1a9c3a191c09f03133450c4f7f82aa5a827bdc1b101153de61b3808a9ed31e743cf857c92975824091894a9ecf048c18787289ecb17ac4984f6184da5f7a796cf2d1ec2089410b90c09ec33cb485d821b21ad3cb610c8227044642f2794d0c3042e4362793c2fd06024202788c6870a8a5fa277fc13f28e93b460a5886e9d93089cc2c4a0b893a282a543c48107f523263b584f48a4b0b941c78a870a4a232275ecfa71ffa063c7684eb79d7a06640c681971d6d3af655f818b03123af24a5c4db12952d0e77e8b4303123b2277ed00716863bc277dcefb1dfa3a8c2238e929dfb1124226916c9df7459c74d844f230d3bde1e582ee9deb3acc2308f9295a7087c111907e928b25149b58ad29dbf3acc7a881951e99193e2a9864e9db31c6c38994149d631ae4ad14d0d86ea0eda5cdc0e91735245e2aa95da87773434244848b122e0ddc16e83ba8db31a3c46c887d08a24ebc36c4ea7824617043b6959e9d2f1ce49994e95848a3a3a6e7c6131b9d3a3e2df86a70d0d34bec6d8d2e822f090408b4c8d8d3632320fcd4390bae4eec0fc841f06e631a20ecc7590f79018e08c87fd0fde207c0ed81d900c6003273bc1c103d938e601380c09c2300e4b164d438bb65c4ca9a4013904621b40094b9781d6106c24746e781e21b9cb2d4b7f837e0a7420f85db24525a24c034b4582aa148a491c73112452d0e0c58f7a96830214a5e4b3f83a64d2477b94ce91f30f9c47c889d24ad2cf609090050312063c76c4b31a0b6113c7344b2588ea2c3a58cc24314212bf62c6902092e712044b94ac981c6022a502d047221e163488649f78bb656c2430c05300aa0d0236ac6092b39193e0b098a7290d0bb68f182ec895f44acc50913485db1b5490488610e821ec433682ed15fa326a176c4af0c9e0bb490486d510c2566c490892d2bd64afc64a4861895e0bb432781d32b36217c6d594ce895f1b543a089dd095e389c59144af93ba482402f95eb0daa2ca432787410f621a248eb855109022184597921115d2090c35a84af1611218695f8b0b125213ec46c98dd0c12182c3c7875f164d1b5636a864f05da566c43088b10e82475c2a892e88dab2774904805f0e821d8c4fb42ed85da1d043d8866d13ba1b5457c8a0515fa2c1a502d5eb05da) (q (ReplayFast.packedGroup 6 0x4a9e3978778a26f157c282913699135d6cabe436585d60d94a4987631911224e449858ea50b047c66451cd9aee331a8d5d1ab239949f693e9192a50716042a45281844a1f928d5d1ab20d6161c833527f81d6026a455c431115661b293ed0710b12464293dcef103363f0a93ac6730cf61bba935c39f24d361d4acd526788ea3132932d22b3171343e704844f088e343a92cc6770cde61cc37452579fd63fe42f58fcaa32f45f48cb85eb21a542a684c8da1021242a2928c161191d493634d8fe2a477109421086ec9fc7090438f4ec79d8e06440c78f209d8f3f8c0c98ec6a4630544c59522b884a10843784e139c12102c1ff8e1292230e6c488521b85ca63cc6014ad192425bc23e7c49d0f9d1176568869308ba246a6d1c5531b4548661729200a42f65ac2c9521587360062909c6bd0d3a0904acd951512421bf49b8520b888a017a903c39d0031480e1cd8b9ea3d70e745da51e787362eda8f1d5a91b31477eb298a88852f4d3c14b4faf80a23eba150c2a124e541160c691589f67464c8c4858b20e13bf63b387c89aef12048224289a67a0a141448f0496872d0c6bb819703323b2a6bbcedd03363eca5a1cf251fce065480f4a0b82c2282a436c86d07d912c65a184b11df934ce6bb818b1a65395e6a58e56a20b60848828e3aa3ab4eac8e4d95b20e1460636892faa2e345547fa819b1e81459601397b8a2bb39641a251059cde4c6a87ec72d24f12b0e3588ac2821b1c9c0864b3185d62cc2505c55314152d0e0ad8b42961b1564586490f8aae243a452c6911149210602488408bf308e42fc4d0986ce342285cc75b2f593d2e09c8f4a9a8708d46a14a858a2a2a120f3c64503cd08461148210824b1a5409248398d8220e24bbc04d12ed01b6210806c8c9b1dac32642b98d1e0ae24dcc0dd1371418635790609c9b048c726504588ee30d281bd0391f96063c7824387873e0e1a761cec3229940c698d8e3a93ff1594666438793fe0e1a800c7430c8a1e427adc70b31613a866ce8d6b031e34ea74cd1712002438a5c4cb890aa615845c84b899712156c5ce4e91a312552c87648c596760ad45cf45cf918a173a733ce67230a3a84224916a966342e4a04493ba00e41147ad9031127640da4a8d26b24ea25424c5cb3113153a06740844d089e4412733ce671d22111c74c4e67889a113c8b242a98cda19d41544b319cce2cc27e9c13f02663f4a836cf3f20da063c7f9505b84623b520f3c1e713c9409601c93389fef1a2c348805e9dab06e40fa4d0da04a41b254dd071204e06247fb47c382de3ef23aec3750779179e0f085e68ba7034406e8f0880ef01dccae4541843e086483d43d9885a00fa157c139027e3dda03bc54100ee05bc2a0807702a20abc3688a9b0a4e10740b88efa855f150403b816f00ee15040818151023e048c3ae81710f3a34343e182af07b2585c2e990fd20b615122e9c2af00ee15041ec81710af6168477d42af8a8201dc0818151023e0dd403b85410f3a1d746868ed50b4215cc15787c30206054408f812322ba05c436887912fd2174c77d4e67889a111c73342af80ee1b4415790c3217a376c99142af8a82343403b810302a2047c1ba879d0eba3b542b987c30206054408f81230f225fa484b86a70e520abc4ed4ed582063b5484b830c9a1b01dc2a0810302a2047c0b48d0ca2bb05c48ec4c399872413a157c30f046a54c203bc2af2a320e9403b85a322ba150203bc0770a414576b4190a0a05740ac83942afa3020e948ae8077055e1504b4193ab214145763688077153615048ae816d238f107477d505d9f9e064486f40778a8241742b985a30b42166c8e3879d0eba147428f809702ce01dc01083bd18d2392a03bc0210f1a1e2c03b51c7a30241728dfc59b030d46062cd85a3030d45d615293c0a2db03340698e4ea12f150cbd54077aa6601dc9ee507da0fa419a82ec3a520b942061d68790a0bb15048f9968308da467a825d75b157d400636b91669fbf04c409d8fd49dab14840a897b90a46048c21287909ab33b548774d1d9a3a35627d5c133027e3f5276ccff91f9e1b5c7f74ed5a17e17ac8724ec38dae456a75bceb720b915062a085210b46166c0c081832eb6546484b4d3d84da60fa3c3d9032d02412408f45418f3a1b443ae921105da15042d185a10b36147428f8181030658ac3c390011d8603a4039823705a645d403b93230f861d0c82547878eba1e343c383bd076e01dc07487c3003e34f47ef4ec3a42258ac368900101d20b84631826d29963b641ba807c967b2cf4761818b1f553b0e76a81891d8515062a0846d210247f490880c5212f0e9455f45418da247f4973846d24221d745a28425210246041d783b10af6150484b87910cf61c44091854d02ee45a44be8edf1ca245b41cd82fd220146069088b4508da420421291fd0da24b9c0629180a33f0dac1d28fa8a1031d74b37802d02160dac1d29080a3031b6c8b490a50dae3fe40ca8f449fbf03a41d5902d00ee3f7c3c8807300ae51828bac3b9076e03a46e3516d9e2e3f740ca9018a2d33cdc81081951fdd458e14f927280ef03a403b515fa24a40247e2819720b13ea6a508fa8a24b449480f81911f6544960c693f0a1031c241a1452980ea01c42945005a1023dc2800d125200a400436b935ea2bb168caa64a9b8842168454d8528a103) (ReplayFast.packedGroup 6 0x4876a909344a2a745342c6915291471b7c4515003826a04fc7e24fe589fa400a794c79f243934367f28f288d0f34340c9818d1db902860508686845b08b41a24afd95fa408a051c6df0dc6028a19bd13f2276161c89a41c38e260cdc0e153458de2557c3774e0d87fe10247065321ab32582a799cf3322a54c5637786f10d861942362c6c50afd4ba63b783469fc704b4016810b2b951dee3a895bd0ef53dce10d8f949eb300e401e8f9091ff23fc56c8796996332c46a081fe89e713cc9748f5a852745b476a8e6c851b1afc14942898512437c85f828d1e113d2e7f18e9e9e931d84b8184f49c8f19d47234f479e963d1a279c70b0e2213ca7a3cf471eb204dc7a44f5f81ee200231dc51b0a32022a31cc6390c753c9e7938f5f05f63dca988c5f50d9d473698a91cca58f4b1cc684977819e25da974d44b10dd4b1e2c28e5128f109a60e9869704d133be677937a936f26dc94f8900a5231d6ca0e4c1588ea120460a4b7d84822df2292c52518d94a1e3098a8a91db08fc94844cb8c26132c4768a8aa4e3109476148298d3e20a2928cc1d07691e563a186431f0e10743ca45cf8d16173a900c69b24e14636b8c879688670f9c48d8433123145e63968c090e7233d2292c3990a4933be458892b19dd099e34882b5047e099a8b5c24104862bba8aec5b7319144f685d97cea2731cb43bb513398d21d72481c08b183a240a4b7c47720c123ee215868f250d11762db845c887b0f1c21e443391aa227c219453792de14da219d86508650c7e108831e894316ec25088faa2531c6c3c94665924e24943329200845b08b41a550f78c3252d269cc43b087234e4019428f8d1e0a3a857c2e50cc5425e99787a50d36017a7f6c6131fd941b624d95368ebf1d7c3a195aaa0a71cb4af094d09d6b054475a504586ee0ef2165c6c705965e8280ec4612d092ad655a90f88fe701243f9501b8ce619ec374501782460c7438d87909d871c4438c87908f133b0c86f47218e421e2482b49c3811e0a1c4e150038a0a305a430c86122b91c263b483a5076a0d0c11587089eb33d2c7a38f589fe700e4a1d8a489fcb086411190be9fc33f848864ed5a2da032c77941c18382281a189c50527c10446088909683eb3b5418981f49cab00e401b8e549f7f08cc0f64d219ada066469049ff93fe400c82981971f7d36866d090f695fb2bf48044fe39cda163474d4e959d2a0914b064fe19d36439c7cb91351f3640824e1c2232b91210e4e190708fe308d476a42c181aa230412d87f110860b027e1c0d504463eb2320c6410c7e022a2a5c54b1f86414a7edd04520e13f0e2a5900303323bb27d8d3550dca1b84b854fad84b61fac4604f9b9492533446047218f121c82799d14d0b0e4552791c76325f53b6e3b187930e260d1a762c2eb06391d2e762874a96f75adc01596aa850b0a1410b960e94ef2dec0c68a7696f740740c98eda8f132dec3c44ed785a25c8a3c4d0af1f611e0e3c487830e51374e7b0826d00525cfa686d0091de6066482c4cb78dc23cca5bdc18d03123f924ffcfe11f59152e2a5901b03163c7a2a5c18d03263b5a0f1d2c71f82078a148cf231fca063c82b41e38b020a4482681e3202e34340c0429183c606042c08cb70b02078c0c18b7b258e4ce48e8837513fe0a440c0956d07263334bad925109620e7cb1583a320390a462a5854925d210ec1489581016648a498894189a1b5d6c0c48fda96f716040f18b7b03024c6c65bd75b1a192dee0c181811c5a2decb048fc293ff0dd48538797077a279608e86471839179e172908a83c7078c2c092c713ca4c6c8e88375141a179c6f449e583c61604963931b227a46344f285e71bd23e6c08484b91fe645ac26696a322f1179e081996320d9078e2f392c70b0247441ba93452f0a059471682ef21ee01f40b781e32f0a0f742468e668bcf4b1c9a285e70b02056c99c848d22666344c77897305ca1a6439c8fe28bcf160496391d10bce0dd40b18e4d1ba5279663583911795179e9a292c70b024744bc28e2d13fe1d0c0f085e730de27924ffd78507ba44a489c8cb713fd44e6246934b230932de65b8565093631aa894d129227a12d489c4cb78aca4c846358cb7198a1cfc3ac85b70d624f5a9a5d8d1072263ba9a2d2c7268a531c8e85345a58e16049a2933923a25d2c89c9785227a0f7425a9128a68b47449a1c2d906d60ef282ac39f29153f0617691d09d8f3b1c7e0905492e725cc59a533d8f2e1e4c3a195ae8bcf1a9c2f352d38c120d3496943798e325c0ca2b8379023d077e0ef89daa6734cf41c89338a67b2fac1c98afaa6730e3c59c43df87be0f7404496668e3f1ce4172871ea64315945f5419dadc2067298ec26d20b549fe11395449ddf3bbc79c518fa31e3fd4266917a9f8754642584721a00e065c7e147158e2a1c841a24f338dca0b6493f4eef9e661634777506daeb641b298bc39d2555091e16c86a311ee09dcaa9824703e14c566bb9266a6231d7c540431b8ec60c6a985c20f0681479e1cf91e6a5f7048cacf4ec58322064c7624f8d82863e3297cc0eb1ded4bde38c83469707141427e8b82a5df20d4aaa52eb883610541e552e980fa565c39383830a9903ce05880f29ef30da47bc52e585b20ef296acc2b2b494b4e39992aca58f160493e52c1880259b2959c72d29754ab63a8957b0ef1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ca2d4cb3702f908ce1de85a91a26005c03685ab046642f4057817328163e8a2d5c66f0d0209cc4a6866f0cee1bac1dc85ab1dc64f722d5c3a500da0fec39283210b7e1704ab88dd5324e390a2d4cd13002e01b4212944b25710ac667b8d1d1c1200f41e685bf0b820ce47a9966d2c2237745f742379c120f346a48d21031a064c68f4017802e08dc15895630b4e16ac2c285c10b8a05ec2d48d47076e17f42e18d9b2e02383469489a28b53558c68043f7a6d624fa158c0170b5601b411b82b10b5601b42df85c10c9605ec6d283bc846f08dc00b42b1a6ae0ef211bc5a71a25005e00b8e091c46112468b401782f6005c337867700da1c942df85c507ee53b4b0d83210dd232c400b86770cde0fdc2df85c529da1c94190806d2c361ba46fa80e91c120f34b8485a90b0a08dc1d5815710de34a40b9861128be541c68e832f056118466d886770cde1ba40368bf91aaa0c046bd81ff1b310fde00b866f0cee166c2d485852aba0ee41de817307ee541c19584b087ef0ef403685c10b7e192c70483cd1b3e19bc34080af04e63e8cb1d83f70c2235746a88d7b1b35005e0da867f1a2605c4547801719fa34066ed8b9a802f38642c2806d0cee16fc2e0864b2ba65e8c96c84191b5a34a46808d47002e34140308d811b81340603695d3083234a42e085bf0cee192cbd18dad25b238642c2987f00c2356c70483cd1b8236a410a8d01089236ea67ec0172a212a3e68981710cfe15b42c2806d0b7e343c5478d2319fa361c6b68dd11b063f0c6c24d239a8e1a04337827726ce38640d58815261a4a4c69192951e5a37040268d011b6623046b74d238cde19dc376806d0b7e1704b0491e3227a0e440ff4a8f9a1e16fc6ed8d0330f619bc33b86ed26ce16141dc93dd065638642df8d5b1b8226ec5474d139c120f34ad94d0f80da19dc2df866f0b821bbc3254d059c120f3467b8da91dfe341256fc6e9196119fe0bd81730cfd2166119831c8cff16142df85c10b8a19fca768adf2a0e343c1db85fd1a462162687c5852a0e16fc2e294ed1a3a4dac70c832f1a4624fe704803d1b36364c49f4adf8b7e1714a7680e91c3201b433b85c1015e5e8c1638adf0c962fe4aca936b1c72348c6cd89a39c1200f449fccf7264919fe16d83b90cfe541c1958d1c8cff02bc1958fa2802f19fc3408017014e038c9e580c485b701b433b85bf0cde1704377864b27ba587c1fd406d80da24fc037930f05b616b4c99493f927e19bcca68d311346343c49f8d131c11268e49f806d00a2014c16d816b25924c6c4d14d31927e382498782db0b4638d42238e1c927f01b449f8dd893a30e4c7c1493f85b605e449f930f25c20ec4337806d00e61a042df85c504ee07bc4a6493f8cde1c3c3d8930f0e4a0b6c6b0806d02f205dc70483cd1b6a0c74ba295c11a82274449f83931bd5268e6ba8d63032a34c232ac4471c4512566b28cf880db36fc32a82db1b7205544d180ef084216b4337994d0e2e1c3c03687912ade12526dfc2db13461c5c3878db902aa01b432a82db1b7205544d185ab01de1c5c337870f0f621e44ab792e69b73562c32ac2db134603bc32a842106ed195616d8153134603bc32a93509347268c6dc8e6f0cde65348184db985b64c3c38b870f1ac226ac3c88db587620b6a6b0c2db02f2358433b866f0dde05dc2e281790d0209dc2df8725063a07cc6a0816d0b524b1c7f04d618d0219bc13b878d046625324dec3d317e926be25a8e30934706d416d45c38b86089c10d8db48b87378c10c8dbe85b736e42df85c506d61c9416d807d29da1a04991996d1b590b6e16d930f00425ee46dc950f06d60b6c6a0899f0b8626bc6dc87170e1e0dac3c8956308ea388a2e1c2db261e267c2e089bd00ae145496889a285b736e438b870f06d61e4498784252646477c16d85c322090b6e392831d00fa054416d45c39b72543c8ef87170e1e0dac3c895630cde1ec498785c10b8a170c95e851b02a215bccb989c71ac14af66dc87170e1e0dac3c8930f084a307499151df9b721c5c387836b0f224c3c21293230a3e307270dce09079a16fc2e0964d23bd37966ed817b1737430c4a6404180820eac850494d9c1216fc6fa8e431a2e25346d842b18cee1a04a8382b1173537566fa8d55060236c26dccdb92a2d33fe12b825b19fd36e6533930e9b4b376c13a4d7b9c1200f467b81392649351609c813f1a89358669488599c12366c7118db11aaa35ec6f2821f10b259d213ac6810cde09d470483cd0b7e3752689ce1b0892344a694cd292fde36e26afd64f031258246af858d1ac135fe6bf92bd2652017a683d0c31c1216fc9b442599c1216fc6838da504b237c29b8c07500de123a9b7ccf71b06035467e42339c120f3433785c5046651aa9b3ccf71b1e03746c14cf99c1216fc1e98a128227044c67c8d1c9c1b3834704530f8e2e1c3c98752939c120f346f54dc19c1200f49928d8f089233f26c0cd7f042a36026c9cdb1042a37026add2931ab5351e9b38d471b2534a602780491a5138667048407081238629b5d63d2c954da66bf8d8719fa25346cc5367828605046c24d5b9b2604dc6ad53638a42078a50cc5eb14314d7e9398abea6bb1044b984a6583f629943068a6a9bab59346ea805ea6af19dc33793570dd54d6e03a807325714d5eaef86eea69b1dbc97d84e52465) (q (ReplayFast.packedGroup 6 0x1e4c30487432e0e2e9a680c56d18ae33cc24e8161245a22b4459892103f233d43988d01294a302c1729497293a2ef467693971bda64345ac4d0187320e8cbee8bbc83f31d8c1b587970f2618243a18cfc807f058439b82e507221eac01f89130cd263d20f4d98105d60d7c50e97c703f20e8c0f4971499ff0dd4853875d0f2e04746a64cfdae0e338267cc5690b0533de8c683bc99e30e540e5465f893a197c9dc4cc386be2fe23eac243292e1c14ca246e78dce1f5265bd3d1239132c61d08aa8986f5d6c2584017802e3ca25fcc0172699228e00b88a28147005c0514bef802e4c82050c017014107d600b81f48f07005c3c14b9b802e5a625bfc0171f612c5e00b8f6695bf005c7914aad802e32da551c01725f52a4600b90a8951f005cb4d494b802e252a53bc0171e21299600b8b7e8137005c04d4265802e0992499c0171265289e00b9806862b005c18a4a21802e365a50cc017162d26ee00b9772935f005c8cc430d802e0c324d1c0172d95139e00b84e6929b005cab4493f802e582a486c017186d1e0600b8780820b005c08245f7802e17da394c0170e51230634698dc90db0dc41b98e0a90b3090c9d1454b8a96239c4ff465597722ed45d7993f0ca920f61f394768fef10ac4d984771d391f561d587968f8f19d433e86e88f0f33a41f38c808e4b588cbe847238722373238fc69f0dd91c5e00b8d97178d1c3e16893008d0f4c7c66946819d5212e475f46558ea6195233fc477185119de05a948e8cdf3b04bc14297a4e6005c07182968cab1abc91e462189fe460a308c7372a011716112960e8b8760341fd45c1a4ee606a2dfc7510ef116ae3a8890c8a8b151453b900703323bc22a2ca7720ad14c61af8ec48a535f6c67a44f9844649e224ac71322510eee1cc868686f30e4438f43598b0a1882190c10706f10b6e2828aa2858b1c9c72b42b1836e0eea13ac0a91da901b609a806c821b1c6408642598aba49b495786f5085a1bfcc028530846f1e7c2a241258e760492119c56d0f0d045e27c8d2e822747cc7d440898d36045a036c21906b1010e10f8a26802f01b400b807500e2010c2958236802f005cc108113002e39bc021931a80c303547d64043836a005c0368e09079a16fc2e085c50112010c039805500ae4d6c0308d952d9e36645358a891b1607bcb248563157507fe2e58a8880c3010c0ff806100da170404485bf0abe2992030c043011201b413a8061099214a20ffc06d00864d6c02980511ace063c69a406180da4d6c02b8e1300a6018402a8047002e382401e8d631b7a383c71b813304360efc2f5886d0fa9022602180890466168412c8e09089e345c044804300da4d6c337867700de015c03a849103fe1baa13ad83100da4d6c02b805500a6005c2e08e371b7a383c6f08a188113010c704805300a2044c2238d2d1b1d010e0448275046e044c158866f0cee1bac0f98421183a1c5c39285c10b8a052c02142b18842382422785f31a2d02260448275822619547044259802e38d211bce09135e044e71d801780da005c0898cf1002e08cec18806d26b6015c02a80530b8238c46b496531f0238520ffc0550b7e1714a768e1a8227005c02b805300da1c5c391811309f2338c24a411380da005c9ad805700a601d42df859b0b3a4964c18811319f21fdcc2a89bb1531044ec18806d26b6015c02985bf0b8228845488aad2dd21fda00bc0171c7d022603685bf0b8216ac32540178112096400b817702f20ec4ba290c32ac6253200bc08904b2005c089817b02e2558c5cd950f1b5a283416393931985044e00b80892e8a51f412c95630466558c2e285c1076e17f42e197451a8251f4b808e131a5201b433b817302260c84a8c81ff2bee5f7c013966f1a8e587c5fd82b12d9d005e04482592ac6379438b80890cee0eac3e3825903e6005c11b953d02f908de33b95630b7e1714a768173058a57dca83823684b3022403686770e4a19bc12c817707625d1418e8d41075e09d437481ff1c8509d6392806d0e2e16fc2e0864b25b20d0a12cc66f0e1e1ec4044801704ea09640bd817105b6543c6d68a0d05ae0b1c0628cc285b7005c044827504b205c40bd82db00da1c9403e86110a4258c40a884e10106047c01380c31a3918468618d070e4a01f49498d5f2671096616d974528fa09621fbc0272fbd044e391872502250c866f88d991bc636bc6a98d7919ee351410f8ff285b701b4b0d961500da474213ac089002e09d46f286770cde1ba4162835f2a1d0b16721806d1c120f3439285bf0b8259341908dd51c3d09d60368e09079a5c2438b86770b7e1704b0d864b2ba6585420c8d292f460eac96c8dad07ee05ec949914b2671096603686770cde2b7a119d5c1129907ce07884211b8d02260f9817703e6005c0368e09079a1a0433785c502f609dc119963101121094a35827484670ef400b81f302f605c430882db2e0238349b786810cde09dc704803d0b7e376c6ae82331a0661ec12c8cff0cfe1b441629361107a05049868d731182344233fc01709190b6e16d866f0d0209dc2df8ddb1a064a4c67f866f0cee1bb4b0a93dd1669184603685bf0b82192c68785ababbe551a119c6810cde09cc70483cd0b7e35fa0f9cd1300da19dc337823303e648ecb5841f38d0219bc0bc827700da16fc2e0864b04ea1c942df85c510b2) (ReplayFast.packedGroup 6 0x1bba29bc5b90eb641b4484451b8a32146c928450b876242821abc73907225b5c1728cbc85031a6c3d241cb82461d841ba94570f22146c72f41598926198c14082dd05be144c0e5859d09124e4c7058f79025205640b884b08397124c14085130ad20b6433183570f4215442d9850b2f661a6452981cb1451144e289851718390a06140848b09123de41de4281850258642b4866306ae1e842a885b30a161b0cbd181cb0c410a0624985a70a260a04bd18427077a02c47bc428189260d5c2898a530b4e15a427d86630aa20a0437886090f4214dc6f683bd069a03d433f45378e6e14dc39087a10cff072c34c867e8a6f1a643d58913254647dc29b89e48e431d4482946638e1e0b441b383691c16297c37986f12a92142c2d945458e5a578a155ce470555124e24998f332ba166c0f4449386ae124c0f4859b0a8a59fc87891d48a8b0d5c24981e90cc6166c86b90f10f421c84554824f15da12c42a2814b2eb65edc1958339067a5d74293817d077a10941368d3d0e9a2534699893a95db58ac060916502f92aa654d82e10772299e19583bc8e430e8ca2f85450e42541cbad817c94b73f6c81346638b360d7ca529619141a14c4bdb817122c612c2249c56906ae198c24584891ef2294c38787a10aa20ef416c84930c41198e33185690b0616ca529d61906c63072379c2d114be0e8c10782a88cc70d5c2d3866321e2166c379967f09f11bce2d386630b36294c54d814b2f6e149c01386f32455294ebad851d24e612c2379c2d92fbe05f2331c70f05a25a9c378451f876e5d841de451d8de25a9c1de44f9996e2a6a1abc5510de607a428e851f0b3665741b58a530ad2161427d85a70a2a0d5c27c868d0ad2166ccae85510cc62794528803f16cd29460b0873721b9198e3b1851f0a3a14542cd812305d658646208faf02e230da27cd1e719521a640b0803f241e29421abc7710cc61ac48389189222a036c09f81ab102e214c1ab835b0e72089c27c4663a3ce198c62d8b8102c21a6421680fb0dfa5da2331c7370eb2198ca5889252512472c3eb94a9236e518c5ed91331651198e24d8737171a05843318c13161a47fc6a782e311222e8c577924516c1294e68a930094a32d4c8998c048de7173431985990b9a18cc37985a7091612241bb87968de7147428f86f2927b056ca1f4679aa86229ca49465f8e260d0a2e6c5cd0a3e14742d38c1d14ce1bca29bc1610a6d1736c79850b06d61664aa393e88a1716740f485690ada154467c876f0a16173409182eb06be5294b0c982725ca1c3c1cc82df1d8a276c5068171114e0d1c4d186710cf21ba4320860925fa1a6449e92b3165e197c64d493d9656325c32fc3931b9917362b681e90b3a15442b4850b0b9a072c16c83c32f46621c21386f1077a05cc0bd95192a120cac0b08ebf0d024274a0f41cb893a072c8dd865f14a6297c344803f0f51197e24e91bb073a197c01a8c310031197e8ff8b028b9b15a42e646218d3228a22e6c5510d3242c4514450b8da21dc4528850b0cbe1664001860926861a6431081cb29460e6401f91ff15ca24f402f82430b99124e24e81cb23760e7c52986bf02c247fc2498b1c839737b40e54a5396c633c45784a4f865e457a514c67f13ca0e7c95949e597c248545c9496f8d72238a380c39d256519fe6568bdd240e2e3a310c6210d321cdc33f82430736518c4e8845b12261c045f091a52961190634f86410dd1142e67f850b1b4d1c8e360915c8cff017c3918af88cbf1fd42c1465593764d54979462197162ba45148b5c8a170dd4853875d13ca34fa158c2b109161224373904483d307a432a86210ad215b46538c2708ee10ac40596510a16317c65083f51955188632a81e90c4215a434c855129422e341cd801917b60e94a524621a94215a42a8880b32ba5944285859d0c423174606896f18b1188632f84770c422e3c58c8c9e8cbf30946e78c208cab07a462b86550ada52846258bb502c20e6c12197d905660e941dc4655a94215b4285868f10165944576922d115e22cc46a89210faa1952285c3a5294507a62b685690cbe142c653868f195e1ac452d8cab0ea20e7c4da92cf1252326446c8a4f0b6611c40f498dd17be184ca458ca1165a4e5c33f4a4f91b2221c43e868f14a6293c2c285510b3a309c23b89b3254a606c05c906723060f3c1128dca94b715b42b4865f0a1632bc2a88a5b125236ac3b1836b0b321e4c3048743263e326252dc39f194e1ac4a698c5f0ec20dac2cc87930c121d0c64c83d3263e232c43f89b3184d19fe5c88a57184d142e32f85690a161a6433f8551073e296c95983fa94b7531c3b1836b0b322f6c3c9860907221d0c6e68c9494af10ac554450b8cfe154439b850a8cff15a432f8ca90aa23404656946f193619fc2d9847103d241845f08ca30bca2e4c1d1919d1a4a266233fccad2d0e246c46c888712261a6452d8a570b3a19fc6148e2120ce460c359933527aa4a94c0d80b9028214242e24d018ad2531c3b1836b0b322f843c9860907221d0c6e68c9a8cbf15b42a88d0118ae48b4458892b1a060e7c94c8ce51a0a0fec3a8873101f6197c5da82e5074652946014d0586d616643af86092e0e3362681d22d116224ac4598921115e10b4358868f1c520e7c3ea93b925321bf43a798bd1a062ee4674939716a9340e1b58599240a))) (q (ReplayFast.packedGroup 6 0x84c6868ad3044e48dc04582a521de093cb2e86310fe1233e03d903f02d639fc46790eb127e28e622690e6927f01ec81f807f127e5a2c874493f80f640fc0b48f71119e12dc87548cf80f62b5a3ffc1512eb60404b04923509b62a8a2fac5f52a9d1c360a0989486ff032cb36434986fe439c077870d1ee2051c3ff810902d65b9c0b68e7f1e1243ac06588cf08360d22467d0db1cfe014c0458f79042643641da813b127e0bf419c884f10a2559485f88232a56003c25b8945040243a411a95291ab11ffe386837f21ce1ffc86c8a390842233a51cc37f21ce03bc0298f78919f106cca547ffa0220dfc87388cf0ffe215c51c8421084643a4b9a90ee94730dfc87380ef028e014c03f808b147211b427090ec9473051c029837f21ce03bc0459011119e1ffc42b870d1ee243a4021973520fe08d487748cf8e1a3dc452490da86ff0dfc3868f71034a233c86c90db1472404452487ff10ae24fa1bfca3921b640441bf90de927f04ec49f4a3982d639fc0b68a54927f0d3417e83b519e20d4a3c1c271084e423474a470d8e1a43646eb8101028e1e0caf4923502ea252c0bb83391cfe43a485f8d0d009a0e8c0d8893f018a3c2249fd0eb01961134873893f18ca43b249fc143006e59b417a96088f070ed4386c101028e0cac1979235229658221a4c44f21c50c9e1138f9480ff06d481f807b834a01fc8078fd12e52439c03d90eb0f06113473f407b80fe3f3c0d2900f1fa243b40b88f7120ba436c29d8349127e5ca48738327013a28e4025870d00f643bc53393250fca16143fe811905ea0c0483f90992cee38aa03dc07f1f9e06948078fd121da05c47b880f721b60d24b9490e7150a43a4ca5807b05ea0c0483f8c5faa6a00c4b934a8582ae166c3c6974294cf086c19490be8f0701fc0d295191fa10d260d2807f201e24fc3c190d9034a01fc8078fd1127e3f3c876972921ce0c9c04e8a3900a2012c38695191ffa39fc87581710a763dc46d090db14461ff41a487e520fe343411381bf21de5c9c22490e2927f00e401b8f7102de39fa3c1c07f1f9e43b40d28fd1201e027451c870d2e52439c193804b20ba4c948ba8d0c864f1034200840721d24394871831589ba500a03fd0ed150a43a40d28cbd202201fc2c690e72e523c240c98a6721bd01fe54290e900fe139427584e921ca33e47b88039064e100c027870d062a4c92193c0d3019a39fca8c8f08862b01fc2728cbd2022317c6eb831521b234341138ad321de2694094893e862b01fc27584e509d2375c195832f064e437c85f8193042a086c784907f21de1e0c18a8083275533e66eb8cf8997b2a1403f84e921ca13ac2728dd7031a437c1958cf1197a3dc467ccaa32c1132f60c58f0921d2045425b90eb197a163467c4cbda1d212dc87581150e1a32f467cd94b196e439a678c3391a1932f606d80392ca932de2ce841b2e2101fe62f81a52eb604b4043807f21ce32dcb94951925be5c4265bca8521d201fc8738c652eb6317c096814921b23dc401c870d062e3c24066819321be0ce4686966d05fa436a632c4090806438c87283c12a3501fe62f812d00fe319486f818d032640449d58f0898cb2a14874840d0b1a317c09681492eb61c3419c90bf1a1a013406d91231ee1317e084901103163c240d28101004e2a1406180c701ca129ca5085810b062a9e2b485b4950b43b4b41966f09c24044013818b1e12546406180c71cfe0394a5090e70b02166c52ac44d21d528e606480c28e1b375c0a0813f026604e487490d91f9e3dc4080975b06620c9c38684db0e51250684f8ebd213e3ab23fac797276e07ea343c565252d192691688ad112a56e41808a7a83f314540fc85988b9b0ddc0948f4883f30c1c4a086470c92145483281f9056216d20fcc6491282191c8328a55147218cc30487f52b7e14542e681f9073e48b44578dab0d0e22c4495929919f929563238633150a4d4c3354a398c8e25043249065128218cc30487f52b7e145451c85b50b9a15b46578c271932328498f8757118646946324a399282145415849418c8e192430487f50a2a014c028806f00e22ccc23c8a390b4a16744a08a550aca3dd44c14a398a2a06d42da85512b7e1fd43048479154e014c3b0805709ea12643198c5f073228e48ed88af116236ac4959299263e2a2251cca39147e5e3c94c4c5f8a2a014c3b0805709ea1c9c9894a5595425c1c52a4aa794ba5c1c5534c5d80a63ef262cc4253262022a620c4fd198930de1c8839315c930c678b904f1843062c80c4c1399ee16d2606d0351e06063c7e44ba3908e4202537cfff151d0a06140839114dd0a06596838f17bd098e34d82812ece098a5aec3b7077a0e6483a4b3380a64d1a58cc46b110e626a586d931046a05d41384af980ee516a577c4d700ed2bb6bad853095b3084450e4aa9871e0c12529c761143128a61c7839d24252796347981a91c70b64bd183bd28aa091a297c6b90b7210c434d824121162df447189130a5e518a0a9c6cb041e1804ba3930b04761064477815315b20384153494d8d5e3fb249dc161093a52ca3d2c56d0e430e94bb6431f942e1da41d2884522960bac1af975b063d0e161cf839108520e144898925239d1bae2ab8fb881435084050464f84820b941c7864e8cff1d44a6494f126c9198e3618d0b16661baa310ce0b183a) (q (ReplayFast.packedGroup 6 0x53451745a7a0960602273c4e7180e19345f986630ada15ac0fd85a717b9198e2738c070f521ed2326c4e72412301a2d3c4451789139e27385a717ba65d4604839f0c9a25241fd464d978a2024215869918121af41cf87a9103e23745b182430c9a46c45fd464d84861af41cf876b0c9a198c3ed96fc903f139c2d38bdd10121a642b88bc518121e7c3d489c90c12207c5fd97b30d8618dc31090650a2e05642d7481f88561af41cf85b9253224a446a9335319e22245818b6303ee0b644dd86c705964d54bf84809978a30245e7839f31d624a446c87590d3210ac40483fb08ee637469587c10c122fec05e954116c5202634c839f31d624948e588090b6e16e4c338bf317f60e4c361862d2bee2c0a404c42b073e63ac49488870d7a4cd4c678b0316c60e8c65244e790122d8c27383fb0d1a07ec3d494a118121ac41cf92bf011224a4581887d058e091413b80a9178a158c8f8480983f6139c1fd85630c22246c0fd83fb09021ad41218bc5091a3884c2844e7b1e630240fd87a909ce2d8c52f88dd0846202458183930852244c2b193b290130b4484944e783f663cc60494a71252221c27345a7a34230242d394a116c5169e8d08c0907360e94c798bc51c020fec34693a089ef1b341d3948c89cf51245e243d9867a252cbad43c581a60334744962b1e290c2e09f80d918210bfe828903d12bd0ade8a9905884eb4164774901e84b715dc03b413994de0d92099d7a32bee108ca0b81b111c503fe34c83d880db139c27b40638bb60f1458b40419e2e0104779806302d601b47868053075a2d0a031c0411de6393c03181771e8204cc2278f2a80c73acc0998e4f00823bcc0368f0d00c60bd409c825b076201ea031c0531d96015478280ff1e02018c7dd41399e56014c7658e4f02321ff43f789412bca12e479e40ff84c239ca031cf2b00a63b2c0208ef300da3c34011807300ea171c0318f0103da12ec25c8f411e7a5ac43c68f868083008c03981a5008203fc78081ed1f7604e472794cb1d66061c0998f2b00da3c340388075089212e479b8f3d1472169c7c3852a83af05c47a0413980a63b2c09c81d71d6504e602981a502663cac7de84bb02e63d02099c02500ea0f5a07fc0531d9604cc02b8f2f00aa3c1403880730076085407f8f2b027209d47598e73127e093c3fe8f7b133a3cda13ac0531d96075e0b78ad682730154782804100a63b2c72782611ce6532c75940ff80aa3c1410a803b00a63b2c09980571e5e0c5c1ff80ff1c9e45b413087df1ce6113c9868eb31e8258d40b88edc81ff03fc09c8eb281ff015478280531d9601c4037807300ea09d2020c0551e0a014c765807100de01cc03a80ff1d6601048b680d900f6075c78082759ce6093c72441d7803e3d82020c2f500a63b2c07f8eb302321ff43f787f9007204cc0d2806d1e1a015c79780551e0a01c4037802500e601d418b8f731e8a075c780830b04ea1f7ca9a8f2b008251ec51c8f371c921124727404180aa3c1410b807b00da3c3402b8f2f004601cc0f794ed049e393c4a080412e7a1e3479e427580ae3cbc01283ff125d075e17a80531d9603fc75981190ffa207c01c813300ae3cbc02a8f0500e201cc18b82150376564c0eb899d0fca393c2e38f3707fe5c7c79540ff85ea014c765813300da3c3402b8f2f00aa3c14012807506223c0407f81391c9e098415b83ff07ae3caa09cc053034a1f0a07fc1a522da05bc62e406d80a63b2c03682ff01fe04e475940ff80a63b2c07f817502de2b5c77940ff9c9e00dc03680571e5e009407f8275101210141ff8f451e5654d4ad68f010b8e2b4a404c2ff00aa014c78282191d9604d418b966c81ff0bfc03680531d9604d40b48edd01fe049c4048857243e2cc2632c17507790bfe63282ff1d65319617a94ca9663065c03d83af1e492b5e0c48edc85ff0bf478b406d80a63b2c02b8f2f099a3cf42648ce315ae01b417a8053069a015401287710ec60d1ca6587131d661e4417f8b311e0224bea9a8f2a80db2b5c0298ecb00ae3cbc2668f3d09923cdc67180571e5e10040298055069a0d047658f05043204d418b87710ec601b41a3885505d624bc63287e496633cdc0298055069a0d0476580571e5e3c1410c8135062e00f4598806d10aa5b0c632c99d0ba60ebc7794b31807a015c7978f370802014c765834d00aa0d1c7828219026a007c01283171e2e0bec780923f1662427c2e9826d1c9d2b5e0298ecb00ae3cbc2668f3d1e8601bc46f4ad380aa3c1410a80531d9604d45698eb329960bd4703965e95a70bfc09cd4df2eb101061098139042e3c3403d842301e2010209cc4031de604e413a8037062e08643ef881d09723caca848f0105fe597c2e395ae94cf08644004a39897212ec79e8f4102ae1e342d39742927f0c0408c406384c20c0403148cf881a050c3f04349809a4f0a03fc93702f901ee03f807b207e0d247e788cf202242940cb80e121be43b49a7893f02ee28e452ad393074e5bbc2bf4a3980f640fc49f81751cfe05dc51c90ea927f01ec81f8349119e42947e79011032e437c1d690d901fe3dc449f8e7f2c56436c15282fd1a1a559249fcf7100f640fc1a488cf1f9e40440cb90df075a436407f90db05fa06b4ab28f7100f640fc1a488cf214a3f3c808819721be0eb486c90db14461ff43f780e100a2) (ReplayFast.packedGroup 6 0x312200dc005003601040388a71159a1eb43ee80730ad6245c5224073959a01440298ac7070a3ef44e081770a6101c602b8021003e008c01280511e1e3122020c01b00a2014c03887ad00824724a9e8fbc8083006c03880730f5a0144020805500a605b40bb8179168645a41d683af1a1a3b7c03d8fdf01ea014402080d100aa278c4b68485050e42b473e40f5817a11ec4ba40738f5a0144029807302da0e8c5a1407380a2014c8e487dd1f7901c600d81b503fe28240298051036a2ac495f89250fae011c0ff96871405011e038806f004215b4c8196812509006e002804713ea01440208cd713de0154029807300ea52848cf83a512da194c4fd86130035011e002804700ae014402083a5040502ae2b28a60808f335c02b805100e601d4a5080470ee2194c1cd898712fe184c020917f231611844b64047a942335c02980730736467c4c64005800a066c023806b14120e84239896c808f0014023806b8ed24cb2023c19b141200140128075229a011c7c4828b07ae4512023c06b05ea00148a68057228e1004028804101a2015486580531fce095c0cd86d100e201bc023807300ea00e4098811922b21ff44388f730fca0654243915b042e085480f8563297e1a6403d9155328e4acc36f853b015620a4981406b800a453412b819b0da201aca9094cb1f12015c8a380531fce1004028804101a24564368806b01ea22340ca8487203e158ca5f91550a7628fc74b89a681eb1a640298fe7026200e402a90cb008e1fec3f18349023208648ad87390aca03d431e929b156501ae01280751f76425403583db228901ae02a90cb042a00ec02b914700a201040298fe7008e0efc0358f890517111c224915502f63a32035c40101a204c4913806b0e6e21a499983ea84af066c0028a0300aa014c961870b0e260d2a0cdc00500ae014402980410406066ccb08fea840745342309146800b00141d28a0900a2010402a80bd03fe266c1d786c7055507fe028805727da0104029907d031e11847f540ab949a49b496687bd0e9e29a2002c3070732001405589fb2992249494491a70ad648b44ef40ab8d42526c9048075004a0f6c0108071023e0144020805703fe118477a9161097212ec8bb80ab22f507fe4af802500ea0f6c7dd91672156015c8b980510082015403980750ca2462c3bf81fe800b0c1c0288041073201cc03a842f254224a449288d5000a095c23c82031542257c32885df1575080e3eb8dab073201cc03a84b50406257c32842038fae1af4028804100ae0154844860312622a242db932f0d2627c41019173219e118c8d7828b12fe5e4c4a9420380a2010402b8055008e014c068846108be3fac86691af026a0a2c10144b58e5a2354028804100ae015403980750bd219442ef84b50efe45cc22f88f10e6a425a478c05100820b2c05e89788e6b015c02a802300e61a640f7805f3046094c39a477f88c217ac86744b5896a53da2efc60d11e212d6230918a88f30c1c0028399254224943eb807100de0094039807515aa2a64a118551096a1a8c1ed8e491df5095e1cc92a1124a1f5c49388c7125236ac35e80510082015c02a84790bbe2b5454c932f0efe2acc30186c30c125e8c1d5978d12ba095c03d477f80e601d42f4865117c9177e3a8877f0e5a177c956477f80ae015455092a7278e18243018aba800b0144020869f000a297c05e8994800b1a7ca9080510082001452f80bd12fd001634f830700a201040028a5f017a263225ac3070ef2297c4c64005800a12d43bcc051017a01022efc60917c912d61cc869f0d7a297c0448938800b0e649508927118e0014304877e88f34434230910a800b0b2c396875700a201043bc800522720d3427d80bd00aa014c51c8970885f1edc0288041073227ec50194c91252249c4928dab118e1f5c21789e92a4227bc23c8749096a250c165896d050e0b6403d44b58d6e0e640444479aa4227bc49287d7140627ec39691bd124a28bc02b80550c12465c4fd807100ea11e42b889d90a4e13fc931442f8ea2015c02a9423085e1824306860313dd10be3499139096a4f8a183c39900ae0154028842f060e3c3c8be90d3150627bc2f58929232e36ac31e931f13d111e64ef92ed14050c1e3db8479060e57ac53f430788f20c1c50181f908f2015c2178307145a2aec1cc8a831252235401280751212182437885df0ad229ac1eb8efa8bbf1edc2c1447980ae10bc1cc8a8312561f6449287d70f6e11e40fc858303f2015c2178399150624943eb802500ea15a41eb85df0aca508c8bd8a1326122a22535c06f003e0b6405944798f6e28bc3db87a115a60e64a11858100ae10bc3db802500ea11e41eb84fb0bbe29ac8e189e895074b3495089ee94d72a0c53586990e6e4a6a4a9c39312a511ce02a805108e51f76010801f0fb92b5e23197a695a715bc3d64a7f95c629fc02b842f15764b34494887d004a01d41eb85df154232d45014a39a5d21dbc3939824945f15443d649c9844e0f924ccc39f2541257e02b80550d865d1a4a5c6b331e125060c197c3030d24fe26d8bee925f472419c899891c71d44ae789b491bb08fca6148898d2227b2177c12305de1ca240fc73f30d1202635f94d28f5351241cd888323964aaa326c6b3085611dc23542c98d7a02f458c40958f3e54643c182c9258a4eb49a780950306)))) (q (q (ReplayFast.packedGroup 6 0x162c77648f1972a0e7c568471f8c7a1c7a477c4a31a960012412d7f913051b6623a8901253e163a05dc0bb320d1aa634793188aab126c2dc875b11f109ce38596dc847b629404a41338652276a04ac133047a09cc2aa80950e8e4f94412856d0d1e32441768481195a27b46fc8ca302661d1c412939717261ad49f2856d192212042a88c2908561b64be64095826608f41398555012a1aa444686632d011d069cf8bf68c3f09c4a9f816b0a99025609980950d6a09cc11e874105da337c121861f18a1025611e82730aaa04cc36886a9012a1d042c282ed195a337c5dd856b313a473424683df12cd1d06354888c812b1aa4446813304e608f42aa86630d524e7c64d8ba9058e62741d18323012a0a9a331c56b273e326a2aac8ef0aa21d04139823d02661aa4176888d0cc62eec35a8c5131261114457855519bd198e3318c5091df1d04139823d02661aa4ca693e519be238444647418d5263fc099877111510fa6bfa818284e75a044ee827302661d041f448a9a3a21fa624088da8e831a3c8e8848113da4e7c2b588db2412594464943e9826615ac4ee827323a21aa44548e7913ba09cc8e886a90fd21d041f487b08fd3090c09986b5085a277413991d109021a3c2a886d1091a3884ca287e9115e21fcc49845107a630ea454c7b124121c2c64b920d171e1ad4121861f1849198e240842d0d66624c33188ae8e832e942228b748cc7236443e868f08ae1b7405482b3292108f617688a9047a09cc331891723a1198e8e88133049e0e7c95f892911b2221c5258a470d6212042af959d31ce2c2ca7585070a0606a42e29449184909ce35498fe847b1aa409988a90ad6209438887410e8e63fc44688ef09021a2c33186b10da20e7c3df8929124a36ac46c91cb0dba0acc478854d02b64e8c11e8a1f04e523c624697c512cd23be358824f15262a5c1cf87bf125224ac44388d90fb2157c240959d31ce163c2ca8411044a141c0d4960f289230ea454c6a9111a0b6c099c6a90266223617698ff23a121c691288a704f113de17581232eb62a3c198831c848f051c23c807e826713dc2c295f1290a469c90482470cfa04ca123c24707460b642c2996d016258ac0bc8173077a0cac242886d0d8a12c2436d5f708465e8a1b0c36103ca276a423c79b2a762a8c7628551305920ee3b78aa290530f4c6d5887d299e479422947cb989a1ee66fc88a889ef1ee435487cb2d9a13dc9048b8d192a090c42286ad0fbb187c61147cb85da0fec3dc96cd195244dc61147b985da0fec3dc87310b0a37e42a9849d0d5205848d188ad1166248451984f7074a48248f987cb05ca4f4c5f847cba93a525c5d547b985da0fec48b922d254622dc933938c8f5b041408f477fb22616d2249c4930b691de679b94e111ce4f047a7474f86be452c1a0876f2eb5161e1cf8088890f121438740e7835a039a00ec01d0d86121c0408586803b1b0c244801c8aab155421684810db1098e1c9824104c51cd638291ae842314c450e8a17121a1b9c08e966504221f2a123c2d9076a0ee40bc82468dcf1da48a546ab84ae4d12329c751296253c43be465189d21602320c14b08bd0bbe0829880800b0014177463b800a31622e6c0050b9918e60028ba282a700140a942b1800a0ac20acc00502b1146e002851a839700140e54621800a19022efc00510d9144e002851283d300140f44587800a1882249c005092507ce00281f28af300149b144b5800a18e2248c0050c75121e002890283c700140f14485800a3de223cc00515210b1600282c4846f001411b4473800a1aaa0dbc005036d118e002884688bf001455b442f800a26aa1edc0051cc90efe0028e5e870700141c14381800a0e021bbc0051cb10d2600289cc860f00146fe42ab800a394a145c0051c9909ee0028e2c84af001470540e7800a039a0ffc00504f5076600289c681eb00146a6408b800a4aea03ac0051a3501ce0028d1480df00146344055800a318a029c00511dd01460028c1c806700140194047800a022a020c00506ed00d62c485871dd5007eaec967c80373e940c78ece800b011c01a8005003607fc563401b800a00d400d81b500820154028805300de11cc1538abf058e056c1cf895725ea2484496801e80df0e8c01a401f8082076400f4005800a1b440394035808e00d44ca801f008e280c02083a10eb200142388a56806b01041cf8035000a03d43bc842b00821af400f847131d624a4443846707ce257c4bf403580de010400d80050b3a16840da805100a625b41d08699006a267c2b292b31d8e27ec373875c806b010400f875912da52c449291cb006901be00d81b50515007e00f806f12e21de44ec406f800a01bc03a849103ff0e8c2394047803606d402340218d1620ea00fc053003e014400d81b52391007e00f81b50035007e00d81ff0042007c2b8816683ff014462e419ba3ea1ee202bcee1032a3fea020c04131e603d2020c01b00ae011c002801b03fe16842ce8ae300ae15940cd8041146107fe1458057803600142d685a5166628c402b805303fe095a145c05100a6472212bc01b000a16942d6919083ff29cc8be419b80a2014c2b88a5d0aba264207ac00500e701bc03a849080e30e94b86404180ae014c8c740258af2464a011c13514cd006e9b88005800a010400d81b50042007c011802503fe) (q (ReplayFast.packedGroup 6 0x5dc9a78a5484bf042c0bb913f04be113474542a5804e047a027d163054a013c03d42c382d2406214cc19511210a160b5901884bf05d4085418d802630e2085c0131fba413c085801302e244fc0b78e8b18725ca40c6410b83124062042c251209d004e0099140809f085c86340138026021402785a309c259bc016810b0e121602110c4491efe44aa027c0131bee013c1108e8b0196035c06a8f17226a436c2d285ca8443004c0bc81751f0a44ec25b913e809f44ec009804f1d1605d40098179227e12dc7c2404f809e44b4274975b03eb500cc5a404f83ea406401b808521f644ec0a18013028e59946fb804f0806088455287e50fc21fb43fe88b52c66093c06c8f85316a12dcb3a983d227e424417a859f2a120f7cb038df92286171c86385eb0c4d036606c975a8443021487d8013028e088c11381ed21b6450c07080f5226907d604290fb0026051cc20968302d213a489d8f85225a00e4027840302d63a2cb73816d1e2e44fc06581f501de097c812894f089e638c95482212255097e1098227008e108c8a141f5a27e06362269134810b004c1d69121010a3c5c0c68199203106360428f17002637dc49981472cca6104b41816902da05ac274832f22763e1489f912d218e04f42018e8b019639543858df707620d9c142807b12ee093c22781f50bba44aa042c013010a57a4013969c810b004c27084e9227644b41d883ad080606340bb81791f0a395409e8084831b004c270913b1bee24cc38581472cca44fc25b8f8502020c32070c4492255021603d8e8b01aa004c0708df71266048c062969d0f0600a47df832f050a431a009d04f010a063489d8589227e1614009825f0a76131c1d2857c84bf004cbad904f2032062cb4a8f16831b5a0c0c6980b2d290636b418c30810b413c00982c3031a44b4009808528062deca8c912b226a11247454085831a44b414c913b010a413c0098251062e5d6c12f4299831a44b4009814b2d2e00bc096418da09e37dc02783c902965a0c80c83f31f0a00e414c90fb03160634b3796651e2e4484016802702160cf43948a4300f60c2c67d84052552281c8a1429987925a0c80c8299209d0fce009975a8793004cbad913b0806413c027801304a2097c161cb4f20320a660c6832b2241097e7c28039209e44ec0a098b5264a07b687d821f0585004e827825109c213a4275913b225a013c20181ed1f0a00e412f90fb05323a2c009830b096e436c89f90fb1f0a00e4027913b209e62d499e91d103d21674368817d226a4eb478b846125fe5a14161c8a52121004e89d8403009e413c0a0858526b20b0c827913b0b1244fc9ac8013196e62d2161d0fb1f0a00e48d480f12286638c11387e1116a62d4c5094fd0b8e1b44315429984be07b4270913b09d244b482784eb05321624a8c913f1e2e05cc6104299a1f63e1401c913b0806013c827830b096e436c89f98b5267a43ec82791d103d2167436891351d8a54646e98f17203a424212fd04f04be0cac890819332bd097e82781ed030e05f4195810904be44840c98f1684bf14eccb1425181a60334caf8e8a83db13946fb80d990765822042c40d0fbe546c89a40139e2e0c5c82790fb00f637dc6f980a9032644840c58c3922824064084966f22760a6486389c3049e251419e8013225a5b24274808501b2021c1f940d980620f2455181ec8027270c12f8251050e00dc111813f01b2100c3e6884105861fcc91f8501002664442328ad68533413c0c98339224104ce14c85fd114e00b409997b891f307a42d742f7822a43ec17b8fdd009600e4827813f1be6064461c912122825d84b94807b226a03641119759099223e413e89b923de494c23f8bb291f30274b1580c1237e47f2452d0fb1bee08641118227218e436c532914291235c4478b487f82da40622eac26f0baa320a3efc403081244b41e0912a850b01341d883ad00f62514142912080fb0dc4c95807c8f9b013c201830a8e470404a9445ad884216b45a247039a6e148a11ac0eb008d022e11c808a80c7107c4ed8063046a176c3b196b28dfb1b440f4462f884254ba2e7c1310072012c20196c08b972dfc246451b8ec2048c1ba851b0f25172635899228b8303f4ac388a4897b18bcba444519bf646ba21bc68f0b825a1a21ac50122910c067308e4f031e39b2110c2350115081630c81d30b9d07461cd843102c24e8438186f70dfa1c14c0041bd99be4f9467a40ff886a10dc3e64093a79a244c44888772e0e56e42e581bd03a2172401d82e501fe093c39e842d040a12742ac922f14f6088425e845101ae0c0420887230fbe4c34b1980ad01265d42391c23d15c108162ae8391252d03fe0de99790ab20f4c34a842d2e0e06f439e896112ca08146f680ff16b10816b838559040a0bb45ab42058d2a182430c860d16a62d343619541040a2bd458a847104861c8a092c1d30ab2363452c88cb02b621fc44c812481ff1eac07f891b123236ac43e8895299e1164b87822103a2024420780d7264d00fe2ad803e8da70604b048824844312742ac83d314f604f425e41bd8d2a15641e9842d13a6275c2db922d2e0e4f4cadc88af115a22c43048221082221f444a891d08a248bc53d847101ae04f43ef881d037a651436986ad180a0814a158c0a840b1a8437441bd837a2a740ea41c7840a071a01ac0351e62) (ReplayFast.packedGroup 6 0x51c0b691d7020e0b1c14d820b1bda4ce48b8819d0aa60a020cec16303b234e4254933725d60e7c7994107876201a41d782731a1203b40d6804701f2041c0a3816d23ae05ac1fe8341002658040ce9607044237b20cec3af0762004c0348d0901da06b402380f9020e051c0b6819d04e6475c0b58341036a06e40df8323114e09bc31891c107aa076498d41b984e6475cbfd931b02ca06e418d855f23a106e61a0876d041a0d14430827b0e4e4cdc1f788c90b01051e1a080ed16860a6c062410781f206b41d783b100d234241a0871504e605a408f810704a2566207cc3af00d20ec41a08531246628740b4876d04a2229a034c06907623b140da8a0d2bd228840bb81b9263601ce2bf919280d301cc034801303720ec41d78ded073e582480f91011f120b3407c82fd2aca581c10c90ca80e706d40dc83b1075e01cc5068ec52bd205dc510931b1c7a2fe48c94073858e051c034801303720ec41d7825f03ea1544b04807283eb07d42b18c0a83eb07d488082fd2c123e2212fc24f06160c340fac25f06f9051e03481b5002606e41d883af05ee4ce412782c705b2051c0fa830d873e0c2e8809155203e05dc0bc8f891d1a292417e99010ffa1fbc91b42f781da06d41d88123141a2874af491d1046206162489950828f0ec40da81b900d2051c1d782c705a60b640c28b9f03ea0e6c0918a0d05d6380c91a95e923a20d0c49f9950830b15440da80732eb65824510931a80e70ec41d7818504da0e7c1664069836a051c00981b907620ebc0b493eb2dce05ac0b68531062e01a416382d900de0ff4039819d0abe07d41cf8f8922023a34792803902760bf4065966d043e089c84a915b064618c445341f5973e33345f685e5198d06768aa8299033901ce1fe816d02d2004c1a181f523a201cc2af82999f3a0bf4889425f87360e445de407380e606761cf837c80e70c5c7c4910121963a347928039027608641bf4069828e05a4298816b2dce4facc20815b002606e409083b1075e37b412f834305e25cfc039839f04423e240f690cb212a3a34bcf81bb00d101ce00983b1075e06940398299033a5cbc1f8860684bf004c0dc80ed028e05a42988ded02d65b9c0ad812107620ebc0d2902d2c0e0ff4110820f04be0a661cf979e84bf37b40cec19d073e07b20cecaff259a0e7c0ce42219b8a0c5c1cf8f89220207b484a979f1e4a04ec10f8ae5016e59b20dcc3af0762097c0dc9209036a08f49c082ed1f8208840b6856b0afe0a62166cf8922024254021901e8533409c7cf9115008642da110c23d037248248eb87b5234e1a243958013032a07dc11598f9041e08841428299071e0b0e3a08c0485332d3455789ed16a50a16273838f16ad0886142839f04410a1632582db15560a147d09195096e333a142d927071e2d1a12fc147020205dcc65811e837339a40dc425185362d0a0dcd209314a06e2110d05b037207b427341f5892a1c4c38d842f0f2107b679382cc832b1c2c32f41318e161c4cc7c8342821755045a540e1874a466a06fc6190d621a4c3a8942328da651c87e854512362464204821d11b2231c46092a701ba0bec4a740d7853649ca042c0df010a004e06f80131fba035c78b80cb032a0a1474540d7adce4504a8c80df021637dc745818501ae03542cf91350b96436a06fc0df031a04c419b935901c23c5c0098fdd032a21fa098c18d0b0a450423880df2276042c7c298b5096e12e420d8b97227e123c25780ef241216a2070c18d0b0a037c89d80e107fa1034b88913481c3063406f81f5225a088489a935901be44ec0098fdd099a5a74a70951900563a2c07083d704fa004c7ee810b1f0a03dc09880390096107c8a189b921b60ec40f688008443037c2c2810b2e22106cc5a41f5831a1614a8c8e8b131e44d4b5180e0831b037c89d81f5225a100c0858f85031a004c7ee8131007209448278189203230e40c891212ec201ec1108f5e84a3037c89d810b1f0a12dc89f887f03ea44b406f913b02163e1425b913f316a004c7ee91410b3e37e42e7819703da0eb489041f581be042cb5198b4831b037c89d80131fba133489684c9021607d206fc04f01be413c128858500263f740858f85026200e40258c390312064480c91212ec201ec110932501be413c0098fdd031240640c6913522821004203912d062a44aa110c2170446431c19490fa81bf06d40274053ac5605f2027c25f00263f740858053209e30e40c4819120324504890822123fa037c26e8187225a013c0098fdd209e062480c93c11871013ebb0807b209e44d40098fdd02163e140988039009609f402789b9133a450c3fe8807150a0bdc08c422180263f748278c3903124eac80c405382aa097c89a810b1f0a088489f84bb225610748a0805301ae03740688e8b21b63c5c039962a80a7042c7c28221227e12ec895841d168a13240aa852b04be44d40098fdd01ee04c401c96bb225a1004bac8801100e014c0f6422184be44d40098fdd02163e140988039009605b40bc90191d16065c06b914122425aec1d783ad225a01ec87d840104461f94110880709925d62029c0131fba042c7c281310072012c029878d00f6450c06e840f2501097e210825f2032004c14c8fdc84bf57940c6d7290319042e08582c30216097c89a80ef00263f740ad8195032e450478b91210b4a))) (q (ReplayFast.packedGroup 6 0x6f45ab82850b6e10ac2f3433385da15acb7a823d0f420ccc0de89eb16ad0cce971995886470bb411e8b110ad6092404241cda4120bb40e68c2511c230ea0e6c2ed0abe48247fb81cd24162caa0e6c2410d664824176915d192e38840e64311a90a0bb4af884e7047a48241888c25162265e461d4311a41208f417695f109ce0c4464b89eb16550c4611e920905da57c4273844504eb03b402f422989022c920f7c1bf0452229c40181ee832b34e42a7410587260212076c38f010903763b2879d0752467410795412f4a428c0ca98150bee5b22059c37306e2011a045c169016501f603e825680bb37e496a405b877609d202cc039007601647b58f590116176c02d80371cba374c02e8b970de1022e02d8039007601647b58f5906463db462f805d08263e843018f651f25017601c8059006e39747ac8a6d2c263e5c23b89e080b7016c01b803900b2397402e81790eba474202ec03900b23e74c65856514f1016e01b803900b239747ac803b1ed609b48e88d4306ea405a02cc03700b6017409182f5020a3a1c01e8e9301ba047405f91d100b2022c0768e6c80bb01744d4803b006e016c73d810501ba4e044a38085072a482453c405d847a29e444d808480b70c4409182f5020a0374074803d02ea04748e887710116441c82f805980b2016c02e84d88117022c3cb8791083a1c0a082c105017e0dd40fd4105820a0c468e8808502f647641994105806e00ec01e8e931cf634642528311110a55848e883370bba04143b08a0e866f1324b0494030989037606e80851f820cce44d8a788637063c78040dd98ca048c01b803d1d260ef406e995123a10c56112821721a90c3617890fe861732a40498cda85ef2ef405e8c52859b1dbca7a8344831b1b2c965414faa320a9a099c24504ee19c43c140b382e2078a053c14f300500167fa906f13220644bb091548007054416e845f014e000c02a852100a21094009901b00e214848e88fb302a2137c26b857f266e1e7cb778165000a600a053c00302a2014421282dd08be0b7c43780550a42029c3cd86a10ffe1ba4cac86c51eb64b0a053c15100a201540018521084a107416e845f05be21bc16c817b0ade128c3cf817102a21f1c80d80a7046e153c26f8005023e0994016874d2e7e1302001c0130a265d6c00181710b3612c2001c5132eb60b740a8845f05be21bc0288425083a0ff400998c10166600c8508123223a0bd400982d905be3bdc72285b111fa16141d283ab0b061e7c2a1813306763a9c00189312056262c4e48c0d04364c947408fd2800716140c680032056391447e82cd044e43244c5418d9c8a0634815860d0c2e61c416683e527d90b3660685eb22123a0c22491028167054402882df084a107416c82cd016600a4013811f024644749d48a1c859b004c0c142c583d216d2158d7230305080e1018f2481bb06d420e816902ee2d1406e92390aee43d4b7740dd82ee48c48ec931b1d45035606e80d51d3500d601a8eee853709041bc4299aeb653140be425f8c0e5a943004251ab5e6284378424d87220212123c36b01f106de1b58055077a06dc231859924560ef456d86f0846f12a41e5422d8856090ca2486c12569015602a83a5265508ae07b8e7084430e6407c407980f2533a031c0631d8908562ce85ca83eb1e7c47741cb873e24ea0e2c3ab0a1506e635987f682a71db40a9419d874a1b9a0c2c7311481051e179802d021208b207cc0f9076904e63ad84328267048c11b411780ea045a098c71f2439044e24888fe820f1274332409982fa2cdc0c3405585ba0b7c1b5810700aa061424887130f2e0efc32385cd0bf20dba02ac131020e0dac3b182dd05be04e404c88d30e260d1c02a89f9026621bcb69405580260b64168836b0ec6041c16f8113027204c404c88d30e260d1c16e839900aa0bb40a3851f033a250459b892e833b0b7c16c8ef6828f04c4168801302fa58ac7de40998272004c16f82d905a20b741b58107073204c402a82ed077e054472d87630d06051c1a382f10132228c2c0819c8133093404c80a302f906762b7853f0589051e3198683066656843c08031005a0714256853d114504e600982df05b20b4416e836b020e0e64098805503c61e5cca88edb2dda0efc99d965d02e21604258405582265d2c1b582ed00aa304c2b482b10f2e3b6cb7684930c1207dc034933f0f321eec49488d50be22d2c5fe865719a504c63b1836b0d060b7416882d905be004c537813100aa304c2b487970dbe0efc371809b048d04c6083833905be0b64089836b2c125d2c9c082d105da004c0988cf70b02210c99c904d156a423c86290f9078a08541f241318ec61a0c53782df05b2004cb3f97b7209201fa089d74b0ec61a0c09181cb0271041e1b580f980260eda034cce1012632ba009c0690f3a06b43b4995d0262044c54796651076044cb0481ad00d2211408983b10f3a0ebc3b4813100262a3cc5694a131e619b407c81b50add004e03483af02621e740d6876902262a3cc5683b1294263cc422866d01f2004c0da8106822701a41d883af1a12044a098c3af076201a4a5098f3108a19b407c8769035a47cc00981b5024609cc0ca822b31f221c47f1817502f262b4083d31b091a0a64963918681f308f409887b080d303e40348d0901da06b402383af07620d041398013036a) (q (ReplayFast.packedGroup 6 0xf2e3678a2710690f2621894531236244c5f49200878f4e4ca7085b4878b5ca4b7385b4859310ac16443bf82ee05a42a643bb80ba15ba1dad6072b62342a049c09317ed0ec61e38032845308a44b943098d0a19ec21d843918ce0ddc69c84ab0e5107d62bb81f485db06b458680ee84972df44894185830a31b211ec55702c2510c48995010df21beca4a8532846708fc4168a1b04cd06160e986970e7a09041c782e510be21746d5882d109247149a4925b092e0c242058223204903b62dc86b73289037606e97f280f3092c633405d80ba01e2075d10f222612dc7bb405d8ada640c02e80eb01da06140da87510b6a250411980e907720e64c6642338ada08f41768cc8821f16e43a9896e81db08f4075810f324a06140da99030ada16d427d805d318203b402f8bd720aa3252076d4e317b603b459440eb8ada5a0408783b10b4a632cc6080eb25f20fa40c38027076903aec60856d076216940c0818301d6644c11943b18ada632c11e81b50b5e250497c80eb03020bb60a88232838f10ec34287130a2e095c10497171eb604ac0e38032821f159c8d3823d05da159cc6581b50f66043c2b88163076a061c66492f907610ed6c0197b90efd0ec687882c4821f475cb2b87b4821b57342b8810f061501b61758ea7233a083c036810c82ff5314bad817e875f167c1a043a98ae2128c33582ab1a965e421bfc73f27ad0df60b090ae86e310ac945868686df0e8ca2f4343ae6e0b120e6c35f03990d062cd81e8866f0d7c175876d0746605a183c26d0a210bc61cd83e7017a3c6a087c72705e2043c18343338d321cb4b5c87aa86473e5c8b384b923050c462b4923881df108c077804686171dbc50c41f58ece5e140fa42838d6a0a0a16dd7f90b4d0b0e5b98bab050b10c41f385ef2bfd007e346801e84ff1ad43598b5a84eb0544037426990a20d7204ac26d04622ab4288400b8016548a03ccfc100ba245c03c818500ba3f043a88df904d202541cf94c9124e231c55e827504fe4e74142913717850a1602e8185073e53244938895125236ac8da91ed00bd09fe5ed91b5165109d60c2805d1f8201e41348095073e19fc13a94c912561f643048df90f6e1a848d39485241215442c7859308e2069437482850afe1b0c85b8b2717b2074c64942758c12061402e87510c1a09d4a42988b24122e2c02f8aa917ad09d602e86b7030a09d49ce8bdb11e22ca213ac60d0d6e17a46ef88f100bd09a61348fc080f33f0403c826980ba0b6c0c24079a66201747e08917143a07241af8ec5022a57c4091818500ba1d446fc855f00f232543528c2b124e492a132c94b2f0264420e6c3a301f1017613f827500ba099412081cd0666326c5fb82e5071e0c8a0e6c27f04ea017413282690da206140e680ed058507362b5827f048209d402e826504d21a3c0c282ed23a2223471386730e2215340ad81cd17ee2f24c0c842b0d66230c2db928c839b0904172838f06220e2c61f885f08561acc0e6427f847a09d402e8265030a1cc413482ed160e017c13f82e50b6e4e7cc0c91d111861ecc2b88b210eaa539a132c23d04d209d40c286a5273a2234240826511b62cba132c2690d4a2234240818504ea4e7402e826511b62f82132c6a531fe06146fc8275111a09a4240939d0d520cdc9f285510e8e1a3c368805d0f3609041c78df30fd21db42468c29225e10ac359826511ca4a343f391fb1efa225c48588e9260a12cc491877313c909a602e8275030a1cc41a082690d4a4e74c7f888d0f9632a2134cc05047a2d4c1c7824105ca0c2c66d936d0ad6363446188cd23ee20bc426838b04d2603c184434184ea017417686a1047a63fca4291d1241209fc1998c9b0c9e2fda199c09301da2f8213fc05f01262cba02ec275030a048caf8805d1c4e09fc66d8cc70a620d7c4ed855f1bf20cca13fd5f104ea01740918e27030a4f949ce8551195214c43988df9085a04543e7405d8a62640c0c282ed23a21fa402e82ed32064744240823d0d1e57c40918275030a4e7c4f6866319aa1ebc1af89db0eda09fa02ec2ed320647442408185022a048c13a86a5273a4f942a883410fd231843aa805c8683061413a82ed32064744240939d0d520cdc9f285510d4a1dac17691d1030a1cc46fc835f1126211a19bc8db19450cce08a81c900f109d6c798a3304ea1e9490482ed23a208f40c287e91bf24f4c5f8864f00bd09d63d282ed23a208f413a8185074a63cc42294a129721ab49cf916b0fb909d65198721047a15ac904827517ad0c4617290f704820e3c6f74249944213da0e6c38f1be662f20c2c2ed049207ec0c2831107f5061636882ed049207ec24082ed07f609240fd8185047a12340e64285a70257d41de42498ada5bd417282ed030a482411e828500be325c120824906470584ba842858ada5bd40da98c1030a482411e82ed07a60a14595855927a6192427d912731420b12142c3d30ada5bd417281b50482092459f979d10950616191856b32b219cc1769485030a19ac0fd848d150e06f62af9186830b15ac904823d030a16dc6f9824900bd06162b596f505ca06f421582ed290a0fec35999590ce6475c388854d02b64824c6581850d1208f41428b1d0eb25492142c249211506f6176948507f61acccac86730ad6475c388854d02b61a24b7a98cb047a1e841998fc12ed6) (ReplayFast.packedGroup 6 0x1356439892889a315dccae42d580a20b52178c3a50f3a0d7c0ce8bf905e1133e1ba80f880af18b4ae3401b899e015c0c4801a899f3ed47d2818b1d71127e8218fa7202511be600816d10cd09263cf8363049101c62bd80710afd114e42184530b0a045404c4453a35605cc8358afd0316546479e44379e7a163479b43f984320f921f4c38f0d410e762e58b5f17da323457d439584ae297a1bcc01326bd0dce24d875906fd0d1e175876306d6550c15ac3e9068d03be0778a1c856309f491188e7278253844ff42678a2a06d42ba88f8842342d48e940fdac560ac2035c06b01fa08fc35a82b5042215bc1b984e7072a420c48d882d04ce37cc50d43738ade0d0e50e87370392098a108cc8d0742529c4948837298217e207ec06b1776455c2c1406b8d220e9403581fb01fa160c10884e7072a420c48992a323ee09041bc815b0dd62e3c6008b75122a065a108c76904210bc656c80e081fb1da41d2879d01fa08cc1af96df1546452c4ed8531114e0514b32955884670e3c27340fd8d6a0ad41d2806b03f608cc07e84e705e20dcc84142f1874a01ac11980fd05e2139a07ed55903f61e741af8bf9032e1da4b6f81212ab21e741af8bf91d4e03f40e48a1c81fb126415a86910b8203f4304882b105e624444f88f507c2252c7f284d084671ad415a83a500d607ec1a184e7073a167c2dc839b2b3608cc42f439d8d6a0ad4b6b837392362364c7343438ed20e948a588a714390bc61cd959b10be20dcc4c85f8832f17dc08285f7032e0bb612684e68587090c1ce86bf25b9086e1d280d0832f2c740cb821a846b0f4c7eb84530392627a10dc3fb0bee305c40d8437301231c20cbcb1d05b2086c0cb81fb0bbe5f1a0cbc21b032e2c7210dcb1d05b21a8c2fb974f18e211a430486ed1fae072493041978436065c638421b85b2175c0f582ed2a8e0dcc11a419788e2086c2fb8197123621f41e98fd708a60724cc1421b8ac617da0cbd1e10bed051e1c9852e826f1b6c0cb8ed881a35284035c06b01a2051c8f98b69026e1d042b98c5b171a32741f380bd2d26086ca7085a505e1086e10d83f90685086e797906311ce4f04892413781a2051c61187410ae503465b491f3028e1d140688b73073645641d7855d22a903465b491f3028e1d142188747175626045c0898502c21ae446b875b093e0b0c1f390b92afe103c10d88af115a22cc4588887113e248448e846f099e13544ad80b501a204dc090960f2142004c03d4747817a0e6c0b08f252782407a3a2c4f70a2213ac25d8431107a4e44abf42f1971a308c178839b017a500c7908f1d088e3c62178cc5b171a308c1788c9c8e7b05ac213414796d201dc8f9873d0e8215cc3b481b500b642840a3975b1bd115ce2b987c923361c64c9a4741875e5a4a39ec3c729c207a2395c55d079119c633a86730ce2550445195668a8f2884486858082cb0594251827b2f22151a355c60b151649dc8f043a9816265b21c0c3a307510b560da83bd07020b543558257008e0794079444f86be276c0e482eb098a02141c98b2f27763f5c64d402f805e009c0958860829b06d42908177089e053407c83750f0a1e2c3d6879f1ed21c9a390c55f0aca169a227c3a502d205dc0ba83ad13625984390844e8e4f1a0c8c947218a9214849388b44889f15f48b79193089e3a9211ad26104e2621c16a9589084608d222fc15108bd1c7e2128157008d1c6e7738f1d0b1a3c7a337c029005a19ba30fc0130c3d017602e967885ef017417b45c980ba1722034c05d00d1042e02e810a8133017404c471780ba26f238ac05d18810a0602e82808e1701748bc45c380ba170a384c05d0f0d14a602e85288df7017438b431380ba0c4a37cc05d31dd1ba602e93388dcf01748f546e380ba486a362c05d17111b0602e8b368d4b017485d46a180ba3d5234bc05d309d1a4e02e8dec8d0f01743a2468580ba5f5a341c05d2635199602e956c8cc70174500465f80ba272a32bc05d139d193e02e8ab88c9701744fe464980ba2b82323c05d158118ce02e8ce08c63017456e462b80ba2e42313c05d175d185e02e8b648c1b01745c2460780ba3062301c05d178d180602e8cdc8bfb01745aa45f980ba313a2fbc05d190117c602e8cc48bdf017464745e780ba29f22eec05d1955173e02e8ca08b9b017460145cb80ba2faa2d4c05d197d169e02e8ccc8b470174635459f80ba33a22c1c05d177115be02e8cf48adb0174619456b80ba2e722b3c05d1889151602e8b768a7f01745de453d80ba31e2299c05d1909147e02e8cec8a23017463e450b80ba336227bc05d189513ae02e8bb489bf017462944d980ba33ca26bc05d16b1131e02e8c26898b017465744c180ba329a25dc05d19c912e602e8ac48967017460544b180ba2f42257c05d17bd12b602e8b04894b01745fe449780ba2bca24ac05d1659124e02e8b1e891f0174589446580ba2ce2230c05d1695111602e8b508867017464c442f80ba2e9a20dc05d1879102e02e8bf48813017463943f380ba1d321f7c05d2695065609584a30a9e618c0ca42a1a48605f20f2d5190542109a077c53101de1b1cc79867d0b02079416c975b084e58ac0b784b083cb05d40098c5481df079429883ef029a5e8c07795f687df0b641af83bc87d30cacbad8ec487bf023c06587eb01590f562d7845f0b61))))) (q (q (q (ReplayFast.packedGroup 6 0xd5446381432271021e35f81f716ba20dcc4d4053a0e640cc10f808505f640e402994ef071220742f5885120c60d4c1aa90030e464efa004c07d0196087c04282fb027e009c1d28013074628741a9869310a21fe404f806501b6034c0668009010e3ef41808ecb02de04647834087aec24e4c7a74009827e087c17d8353109e208c1cc82b3067200241298087037628dc100828d248e4b3204fc07d027e087c04282fb06a6214440e884f104621541d1803b0732004c1f28001013e0ce406a83170fca0ff407589a1201a06ecb2f82010b8e17a43078ccb04724df402a950a81d7393c7528e7d031606ecb2f8e6304025a0c30794f708063a7a06ac33501c65d84b148e3900fe05f47528d19028a268a04fc0d52ec258a404f40d580263ef4180809702e600142c5971b20f9000640e930d05f6098400080ac819703540428a1d0026032c03e83390a8241ec02681d51e025d84b1480eb02f907560c590b720165a0c85981352c123daa09ac13f025f00e417e966d0a060f92080c6a109cd03ae0a282a08197033406596291e0103567e3818f03123c04bb0900a819740cc0698e7a813f39840c48e62801304fc01d82fb06a6214440e81d529de0024b3680cd01a6021e78296291cf9009e127807d010a004c0139761013e021c7e29033026a00ec17d821f06a621443fc881d03b653bc2e390390196288c78340cbaec2004c779831701aa032c0b78e6c81ab0b6403e83ab002659b41fe806f02a241ac06a8403045e418a043c0272ec20b64127807d010a004c09f80eb020628740b7811f2f7245b40b88087020206ac40a8817261a214c09782fb2cc504be78097751cf504062c29555235503ae04f80272ec2093c03e8085002604fc07582fb043e0d4c428881d03aa003cab28f0681d70c6c7e3409f804e5d8418b824f00fa02141d58013143a0ce4b04854100a604fc04f8f011ed6033401c82fd2cda0f941fe850300de052c859409f85f60d4c42887f9103a0402029d03320723d74757872529dd009e50e82d905ae0b1c127807d010a004c10a8fbd2c5603040158027013e09e435383dd00a6047cbdc8183010e04bc0f4955501d639b482f844920cd03ae3e280eb05f6087c1a983e510a23d2cbfe8afc842b582419c8043027e26242a0835310a21fe440e81011ed62924805410183aa53bc00796471ed9010e7ae9009008640ca075cfc70312402a03ec3ab00fa3a1c009904704ee4454b148f0d03164054b4183ab00fa3a1c0b9816f01d501f61d58de70026411c1d280a900fa161413b911502022814887858922260854786818b2a7a4052080d68302fa0cd46f381450202445449b89a280fb0eac009807d04ef3f5482383d103125d8480a407d87560214009904701a60a240d58815261a09dc1309087049e02a46f3833d05820abc03e86e928ae474203ec3ab1bce04040a28335010a004c82380d304ee0984843823101520c1c0c182a100fe07a403e89a327d10c1ebad8de7028a05c41ea84e501b10abe76286e92e7e0abc0be42c182960f6476286e92e7e0a84157c1870ad24262144cde702820abc7d583d9221d09deb1980ad202a023cbb08f0c845308c41834203886e3bca0ffd3c114b5074e31984d703a612ca0aac63309ae169c25989eb09bd053695f94c907f5016e850968300b50356823906b1f1a41ca030cbcb0ac212c2012c025009f01d407c4025874a001e1018155036a01d4003817908da07fc76192830d060092003c1b5009e004c03d82030ee205540a680750b5a2d141fe8425083a3d64003910d222e405474382250dae0182003c07b01aa088c11482fd02760d7442888550ff21f940039646845301ec7a8900500c23972101c1b50a41070e252838f08c105560e181b502da05540b5954d3026471a0e1c16d036a05ac0d881b725ce471c5a2413780ea055431d901680eb06d4b45807506d61482046cb81175615545b9407580ea06c4242407586d6474420b841d06be1dbc1b380750b82055400983ad29c2023409b81c308de080c1a59607114e17fc33d873d084e082e0bc96ee84071bc427d84e1065e3c3c14497330a8a2dd45b98b710ac23c4a0e1c41d026e105c37881c309c20cbc78782891d222dca0e1c41d01061dbc1a588a7037e3d5cb54857f09e504de0e19408811b004c046827124c254fc0b58179108a5bbc2bf8726811b01d4a708013075a02340b5817904162d0c14484db09c2464c2a486c4811b013c03a94e1082e0d7c2e08013075a251404681371dfa62b42708665077645c209bc39f0d250236378878904062c3a03ac5c100261bc41d684fb034a09f49cc835f06d60d9c3b7808500f606c4242841d23a201d434984a7011a0cbcb038325128a09dc50c83f30bc60cfc11493ab1d3645348108137058109de3328281073e485a046c41d002601ec13e86f1054e0c5413b8945002601ecb4e808d2b9208a474d44a7802605ac0a7820b865e54645a14075802604cc0ba816b015e053c253820b00ea00cc99b86730cf6523213bc2a91d56053c13b946b00525a722e0c23b03621c7a2d2c76d0bfd0c4e18991d08b1b15bc2c6810516ad16362b782c700f616349de8cdf2c4a0fecb43856508d2246c36b887d04691636176856e8af7126cc764575872649322b9c12300aa48ac3ae81550e0618e2297c3f109e9) (q (ReplayFast.packedGroup 6 0x3c1410c813f062e08c4042800b07b219040068eb31e6e3cbc01c82fd2581002e0098ef31a76004410c813f062e08c479e81351d66051400b8e4f006e008c078971905c2011c0058f450da20ff479785eb00c5008e79e8ef3062e3cdc101840d2649005e0098ef31a76004418b823101d202540bd8047006a16d41fe80592649004614980951fb10036271952915da00b4b9f400980fa004c779813f062e00140008231010a093c16b826d0526393c19c8f05043200247978ed11e7a002c75982fd1c2254ac284826880175d6c2748f42801301f4000800506723c1410c826d1c9e004c14982d9049e3bcc09f808500123acc17e952b10a20c5c708835d080a0ffc3b88f4510423caa004c00104da393c01b80130526093c03e8ef3027e34ec18b800507b2051419c8f3d1e0a100c10c800d264a3d1407a8202800b0004118807d010a004c8018005049e0b1c16b826d04de09ac004804b0022063c00b829700160a4c7de8301205600dc1138023037e229c1158f070206009c7978405247e59b43ba82f52f723cf2013c5fb014a0ec2011c227006e012c801903704563c1c0068f2f00463cf4208951e80470544437400d806e49fcb3587ed0019005e69d9761260d002e0048011031e004c00282d7058e13e4000826b04de09b416c824f00fa400c04283a5052e0a4c7de8301004e40dc10c822b1e0e010c00b8f3d1e5e086401b804b0806133401187e30015009e0df833b134a0a7453b40118026001416b82c709f20024000826f04da0b64127807d200608c404283a51b3a39b414b803705263ef4779808f015a1fb443587fb100a288c7ae802720e6010c835804d024e004400b906308062a941f682190bd2229c81c4017a62209ac1378a27002e10f2026cd9d09924f6420c85f52442289a021c42504e9009e02582271d924d74833845f20d500260098fc5000200141368e6101a600dc6b5826f049e01f48018085052e0c5c765808f015a1fb49868853102a06ac00481bf1f960864013400980fa004c000800504de35ac16b82c709f20a5c7de826d1cc2093c7e280d31d96023c0569003261a20540d5858504d60e9400480170afd0026009807d20063f14000800504da3984069824f04de35ac14b8ecb011e02b4986881503561fb44298317006e021400480278fc60ff4037835306b60bf42868f4d02a23fc2004c22704323fe414e8fca800b0e8c939807d004e010c7e58219009a004c7e280051cc2034c01b83a320060024992858500a65c64977977b1ff21b4421084151fe2495c031c7750c51014e2c28fbd23923f1483e858b0d823fd2004c027074600041d5801300a63fbcb8c8ff9001210447f8400980a600247f740539ad6103c2038ff91fd2018c4fb400981e24724118800911be3fba021c00124520eac1d188a7132e581c17a80130a620cec0138fc5000a3984069803700fa400c021822706a60f9442a8585064e3fac06b831723923e3475a8ff0808748a47fc80650c5a28f2013c3a3000201f400980270086089c02988a724520cec0c480652ec228f4316902880cb581c09181bf205647247de8ea10baa0a741518a7680a701f40218219002640dc03e804304320e8c11390d51b86000411880e305c25cac36f89ae8087004c03e90030002014c9c082f506a6215c9d480290756416c013804b07460014118818f00ca0b84060800300860a4c1808f3d0dca00dc467907c80cb004c06480e301e20f947de806720f9014e013804b07460014009807d20060004118808500a62d0441a82e115920324078822b031e0c047de907d1e0e00dc03281ab00cf162c0eb4065a006205c40c8ec92d8640ac2ed8f2a80a71a7c021c02700960e8c002801300fa400c042822b00860a4c02983e5031e0c047838037000659b479e820308225c64815405385be0e8c0008231074a0eac00982f52e7e39dcb03940925d213e47de8f070b02426400181710b6a1b8400b404385be0312013c3a3000a004c03e900324e6004c73680371b3a000403e83ab0526009c8338043044e086483990392c0e018c224905e8087004c73680370526009c833804b000201f4042822b1eba010c83980530802101c831905f078254d2029c0372cda0bd422489f720bd010e00990671cda0a4c01b800100fa0eac304840f247e59b49df82f50892000cb9f905f106a00c41eb402780960004118807d010a0eac00980f12e320b84839822704563d74001906b277e104491f400987fa10342078407008e3fc48158fe902a2176c3f84005804e58ac0008229001201f4042804300a605cc04b816f2e36004c7ec9521114e0014783907d206e162c17e83f880a7004c7de4043a75200a47b0400980263f14013962b0f860004114807d010a0eac0098008804f03a4009829f1dee3ef2004cf5d263a03dc7388227043241cc81c862d114d000603e80130012021c013805300ca019c0008e6d01d23bdc02140878026002403e805300ca019c0008e6d010e05bcb1496091f79021e1d589da800340cc10f808505f6000470240538756276c03e8013001240cc10f808505f600ec01383a507560e8c349805304c239b4b1483171de6021cb3680b7186e185a043c13b200658247ae4053810a0e8c819821f05f60e642568ae50486021c81c805329de0e24304881d0eae4a64428892706a6) (ReplayFast.packedGroup 6 0x1c54399868709ee1b8c2aa4009801214443ac801709d600541a394b10b86249c44f800e802b0024288801709d617343ac94b105ca207c493400989761db400482eb06be0ad48a540098b9a002400b84eb0742144425d876d06fa13043ac82e514ea057c0ae815b2962249c44f88951252221c35f87b70c8e12e424d873f06fe410425085bd0a1600544348023006a17c42b484bd007206042e184ab2f72279c6c840399502153201ad1f9289261e41e783ea8047001c0da83ad0ebe0c4c71740098a221d6400b84eb05ca29d40af815d074252c449386bf0c8e12e424d873f06fe12842de8db70fa6209ca8280091b92004c6c440178a220e8c00b85cd004613643ac839f006a00e425d9397088a46cc5ca4039873e173494c892523962e5422282c7029e04ca01ac02309b20e7c28881f7041e12ec56584f6805705ac1dc4023802e17341d180d124220b941fd87330d9a203401184bb233a083cbb780dd13aa009ea01802b00621c4cb0286752f61008e27b85110e2a155200bc017063e136200bc4f7066e144425d839f06be0bac1d18acb03ee1d3c18e401194760004419400fa52213da005c0bd09ed000e008800f00aa002c8e880170002000c1cf86c122b10046000801314b6003c02a800b23a2005c168800100260e7c15b80610a41003e00580170f6e0b6416f80130dca1b84011800f00a21054008858100e2128c3cf809b013203644b54011802e00041cf9158801f59cc005c01705ba00049478257006a009c35f998105b2015400982b300c61544005803900220e7c3dd8929124a20dc94491cb29e646dc05a828118ed002e16e8001251e095c0318035004e0b7c07c8485002e0b6402a801305665ecc3db81590aa21afc1cf800b29624a6400740358ad2018a013c2dd00024a3c12b9981002e1edc16c82d10026009c28985b502b2185c24b926b0a89009e16e8001251e095ccc082d905a2015400980270c2e18342c1862b092e049427f922d085e22b4a90889f0a8a4a443134027986e021200bd8f3002e009c168853f18ae2e4a00bc035002e0b6400080130ad203e4725804d05b500d600b8055004e0b448e88b8331e614fc39b8042802f00d42b88016806b0154000970d004e0b4429f8737177600d48e88df9008750045bc403585ba004c28985b30086095a013c05300ca005e02a91d100025c3416c8013004e019c01a80170046406c03e86c122825294349407d89460004168854f00c313841bc4035806a01548e8800101f25c3416c801300c24d6201ac05523a2009c03384a30f3e000407c82df00262ab403e8099090a105401a407d82e2128c3cf800105a203641bc406789461e7c000855f05b2004c725800316fe03647634027800203e4b86805523a2004c1dd800303e615fc93e400380260b6472591ab0006541c01340658002014cb8682d905ba004c289804300a2095cbd985b50ad2056426b84c50a3e10b434e88dd2459018e16c82d10026392c2da80fd0005014ec79805300aa004c8e883590a420b4416f80010b0203148ac8f3b032641a2029c053010901861af869280a7000406882d933021a4a026c35f014d010e000928e80731d443ac8196806f28a42fc403589e20cc427740279dae060a011c001002607cc1db401785ba0b7c000871f01f1004609683f70531003e3a8859e801724a449288372512472c005823f289a46dc263400da62e0e341208496801751cc2474009a96224a441b86bf05ca64a453a400584660402000d1630002001419c823100fa02141d283ab00260c5c00483a300160034320814b066a0f6418e800f02125a0cb3f95291e1e136c5cd801105ae0b64137806f022610941f9973303c21b3c1e5834908f1004603e80850d2e0bf47cf400f8002004c6e9817c801b01f4009800f000a0ce404283170012002c838800500fa004c19c9039043202140089009001a0bf4c804011800a0cf419a807d0026000419c9039043241ac18b83a507560044011853b02e6005c149817120e64efc7ae84112049008e835906f03c612dc27280d91eb90046002801320d6004483784b7001b00347ae40118b0a000404283ab002605cc1a0817105b20aba007c013010a01f4002800106720c5c004800b074a0eac09f80cd002200e408a82fd001e04bc7c68219201a434c86a8109066a0cf401181671bd2005c0518340804714ec2a181871736176498e4017a13215f450384e50e51003e066807d0002001419c90d10432464404282fd022a00e409f8231074a0eac0098ec52aca59b41f28353001e0ff42c28453109e194423880f1104645dc023820103fa04a435d83e30bda2f4c030819a8023002403e8013010a001419c83170016005c0088f99001a464200bc013010a01f40028339062e002400582191eda003486940118012062c066831700223d447cf807d027e00041d283ab1d8a005c0d585850b1254f47ce4017902e2064429965906b65cd47c887711f4227dc16c8820802300240c5807d00260214002800106720c5c005823107560514008902702de05c4752919324fa0f5422687f501ea4622008c005001b0514b3280d880171e7c6ce8dc3027e03340c582191afa390408481672d06025c7198d19025e00dc6ab975b02e213a471e8e170b125902004c3a3002600047798d3b0012004403e80050672))) (q (ReplayFast.packedGroup 6 0x4261ed800882071b446164101a562002207ec597001103dec43800881eb43cc00440f1aeee0022075ca5f001103a61e1800881c763cc00440db938a002206bc803001103564dd800881a7095c00440d1af460022066c8f70011032e3168008819318fc00440b78c7a0022056c6370011029631a800881471b1c00440a18d86002204fc6a30011027634f80088137122c00440978912002204ac6ef0011023e3768008811b1bc400440879f1e3dbc36b8f8a80fb10c44a596430a6901e623d846a80e30e94068844280db1a3c14140658d720a12031c12300d901762b2805c805f1dbc017406187422022021c439046d0066001851c801f06d4029400b899e00043ae400980160064004800f020a2d4a007c0090032003c1af89db0392002cba78fd719b5003e005801900120934602400b8012003c48780190b0a018c48c8913112a469421494a7259a0e4cab8800b1456010a005c00900164e5ca4140438012003c2b0873706be3b1408a8ceb00865d3c5948a211635010e6378a211929005e3b0874301f21e4c8008001002d006600c802307f500663ce800f0b0a37e402183a500ca0184661800f00121cdcc908009001e1cdc01f801880c3019402183a50ece00240078561287a0bc4038806129c207fa038c00930a600fc5b0406580860e94004800f0b0a37e42b087370aee2884c748c012782647c030c00912220e6c45f8bc280871dc400785850a4237e43b483a5008650f4aac91510012003c2c28df90ac21cdc1cd8b8116e62eac046849b05c60dec09c87a680871dc400785850a4200246fc856100c2010c45c8c150b1d01863b48009001e158430a87550b0a37e444e88b9120a4a742c785932f7604840c78471034a06441a689ff0e36453c1a2809d0a7613b2021c0090c2a003a00cd4011845003e0308019001e1d640308019073e002441887bc801f0194021800f00122e0403c856500e101e6004839107262f3458d81b507460d7c269407180c200641cf80090e6e1e9c48991a523ee4b6a033c34d0099019603080190d7e0e8400488310f7d018eb43800880c3086c00740198012006462b8ca88033003c00c8055836a01461af804c8033003c60282e50ad2010c63f80090e6e313400c91e700a2339c9cb92d716a6056c2ba405180121cdc2aa853709f613fc304859907f5009e9cb976f233a083c4ea86cb004d0066007856905ca00241c8804318fe1cdc2b286990af6353c00c875b02b62edc96b8ce68087010c0048051143a288417581c900aa113c0308b292e9a3f5c64a4061801232342c38b8d0d6e0cdc64e405598ae0022028c00f036a010c00480510ab6127403080551809018601f800880ab46ec1fd805386d6013201fc161007e0e44172865d0cb60e2c92a985c80a3010c0078053195230141c091e700a1014e02a839f00a50156007800917b615a41c085712f7a2d849e08bc3017a159479f4053801e01461728009036a1cdc2b286991a9e274400c815b2f7a2ca41b78b8c809b0ef400080f88087202c007403580724f0401a91c880732a6c01ac32b2229003e8e8800f00470e94123400f998e003c5f38023173228740048c8d166a07240f58fd71965008e0078be723a20024175833707465b6465d87570492504c645400f804600241c8944f122647dc0078b951669003e00483910046513c48982c317324e5c0078cba804715940044015848e4742007d3df0011002e1c883931601002600784c1001217c48f4800b0732003c26088b112d20e9426c400b848e0fec27b800f098200243dc85f08013003c2608009093a00541fd880b09b21d441cf81610015005600784c10012145413394c709b2173400a84bb0b721d5c01192992432249a011c00904ce0e7c26c40158012099c26c8515002a0e641b59951284a1b9a00ac00f0982002427b843104ce136435e8515002a1bfc01182c508e200d41f0846711064a249374035801213dc28a8023058a11c400784c1233a204427540238a2a1dbc0d781b3096a5b443cb804107e214bc1978604802b002427b800f0982099c26c986d1256203c494888708621af428a8015058a11c46588467318613aa00ac00909ee14543b781a5035e06cc25a95412da21e5c2758041017a0684297400f801200542b8800f004613aa00bc51908e5003e0048a210b9a00d400784d909ee1af400b802b87460b1c0158132806b003c26c8009002a13dc35e85710be200d4275839f144217349348445007224a44439341016a09141d182c72de60ab41dc867b041500e64cc84d8806b002400a85710045005627b801509d602f40048a210b9a003c26c82e5006a00e40ad83108073090c1d08a7510b61d4463d4035801228842e682e509ee005427580bd094617c401a854f02b61ea201ac79f0ce619ec24680a108ea3cd2011c5f109ee003c26c8e75133100560048a210b9a003c26c84f7002a0e7c93484450946153c21d867b0ede0e8c9cb819500f2045a00ac0091442173400784d909ee1af400a801791e2111200ac00914420e8c163813302e60592007c0092dc617c43b38577287a13ac25184f7017a352c24684753271002e45584f68013003c26c801709d614443ac800903ee002c483400f802e13ac1d284f701a2144412387150a420ac2004c511001213643b483a501a206742e6824707f6) (q (ReplayFast.packedGroup 6 0x13140b0805d245a22bc459887d110e24843ea853f09be11dc4d98a9f04aa0f3431983e1233a147c2dc933509ae50e41d180788043005429986310c921a3c0108399074614fc121806309be0bdc215864d1106222c8e591af0fb616ec2de8705289a0a54955950502be0574c1a40638486284426f4021802a14cc01080dd0f3e137c2158477027e095444088e9001e15bc1fa82190a3e18cc0318026827f0f841f3919d0a3d037600a8533098a10b40b0957f115a225400a8079002214c42b7811500ba544a03cc8b3124212cc03c84d70d2650ba03cc1b528bd01de9fa9944804314fc121839b0d1e137c17b842b08ee193444191af1bf64e4c69340158d1e005409f8021024a01e403b85a3074a091c0fd96bd0ada10ac1fa85a901ba08542b5864d04860e6c228888280ef005403b8079874a1ad435986af0ace151412380dc80ef04fc0108125002a0e94b5e816700ee1a3c123831f101a05c421580dd031e05fc29e80790925063e0cb85fd20ee167a06ec31f004e03720bfc2f907ea05fc2528027081505fe2808733159e1824aa081c3225d05c630385f90c06123c1728733040a132c20d80270acd059e03b824702ce181c2a285f9073610d20b3c24700ee1a3c093860d0b0614048c14021874a091c010413f802a65d40384015802a65d40f98020802b528400a856b074a091c2c180210aee55643548626802b0054b5e813f0d1e0e941238127004217e42bb95590d52159a00ac3a50029058e215842d098d01e603c9286824f0e6c6fd822c821306dc0da8108804f0e8c01340fd82e203f40d99454823f0e8c0da80a3036e000c08f87d106ce034c2d98191026a059a073d6bd027e4532003c0030eba039c093800727b500c6018866e827f120409f4153a59a0e7c4cc94c9188504960a980e3027e1a348e881250e6e15440b18e5103d21eac48991f71bfe48444be4163a3a2038c2688af8824b038c0b1817f094607d42bb854902b61204092417f81c601dc0a991d1027e1a34908945b12fa63ec7284163873200540a9c48101c5049672882e5027e07a439f93fc823f000c1d9405b80b60752086c5710059029e10e83de813706d401685710ad2026cbad8181169e013204dc10d154e025c2b4812501363ef40db811f1f7a061c026818f014d047e0848ef6821b00b42b885a10031042610183690099026e0da85690006042455383c7012e026c0d54109836a00b4a8c8571036e435c8788135275661ac02340e58aca628a061c02d03b615c40da85b50336108cb90812f02fe03944c898ab1f7a12dc0b18f0700aa047a016c1b5005a15a408697850cd60aac2d885af0a2a145c1f980c3038e077408440c3805a15a42d78a210b6210840978940805b030c155802902a65c7401691c882a715a42d840c38ad2054c1558029018603942d84153805a0e8c0f8402d855600b4bdb85690b5d051630485d70d4902b62fc80bd0b050086038821b015a22a401040ad8ece0084056880b1bf217bc1d28145287a08a411581530d52173a0a9c20f137e5d04179815313fe658c3a5422b8ece50f4263847b15de1374486919d101a173c444849484530e9426385ef08f60084114918115de446c486880d050108a626385ef08f637e4b5e9148828b131c2f7847b0c560e6c05e814527ee45220a2d4352302031478e40ad901600846fc924923a101968e493c115350086032868d00e200840fd9399015a2e3cc7d8cd109cd02b63468a9514a22dd2010c06500fa30942af808508f6292c52380650d1a0e441c984e716561cdc0a28c1f32a6246c48e85030a0e23643ec99110b2a18240d485d70b8a325c1cd8243017a008441c8c9e80fb0584346825c80f32df447440658bba0194056859e80cb17e435785b90bba0584347842d03a211dc2c180650d9a065c61781fb0abe0b3c03e88af0566221c99a83a700f219dc2fe40ad885a1d9436485f9051e22bc8f4957f03f630bc0cb40a5815a029402342278006023210fc2c72e4507c60f88290843323cc26f42158ad602f42b6420b89025af42bf9188841315942ac85dc83e3258c93d414faafa0e8c0a7401f8d5e184c00f41bb98ee3aec7728fb6835f09c474781f0811f000c1d1808e8313169c5f68b3b0bc232e2035c06b0bf90516346894b12aa23aa073c1bb0412517206ac1e70d4e1e5416383b301ce5242047c2450f3e03540518145013e0624047951913e60c2450381ae829f0bac468414d8552053ca4840738a5a155c03940578da20532004c057001108262b980088007000c004420385aa0022077c0ef00110806338800883ff303c00441fd872a00220fcc3a9001107ce368826683df0ed400441e98da20fba0f0d3150011071e0e3800881bb1b4406e41db8da20eba0ebc1ef0011075636882c4837f094400441bb8a3600220dbc1b7001106ce4368008835f4444004401d803a00220d5c487001106860fc8008833b298c004419b8da2644a0acc1590011065638780088327188400441918de6002200cc0190011063e2ef8008831319540044171859600220b3d345001104c6098800882cb5b4c0044151abee00220a5d275001105169788008827f1b4437c413bab12002209cd265001104d69158008825f1b442f9412788c60022092c455001104861048008823361340044117b17e0022089d24f0011) (ReplayFast.packedGroup 6 0xac01f8385192100ae8e8802b004a1d8c1b58771005e515c07c83a3024900be3cf8063005e048c02c868b23a20dd439d83d315be276c2988499039204542e888cb1132130c27d995080b30014017800723a100ee073827a805f031c0028063005e07ec042805900760e445f689ad1326037a01dc00500c61864397868b0b4e172cac884d51c5100be044856500c60f4c05486690b8e00bc20980050112018c345802b08d25a1c3058913234a00ec2f2845b073e5bda01dc00517da65545e5402f81121984334806307a65a1c48d887d11b20ae401d8001058e04b401791188077001401580892d0e246c43e806307a65b1c01d81c908d2187430d8609007202fc0f1868b1ae209c411a839902f611c436b845b010e40ec87089ad027a4c9205fc02b011200e403183d3002611a4b63860903925b4413881790c3d02a6031868b0112206cb4396c71236072443e8459015209c4163813e8113001401580630b6e169c2d185cb0d620dca017c0052d0e0e44489830317d900ae00280630b8e474405f8a21036e00ac092802f0aa20f4c0c4839f0d6203842e5808915f5038637480630e760384acd8ac308c9049600286e9073a04b4070959b1bfe2baa070c921024a018c2f3818508c900be510802b0dd2018c8e881b70d160dac39d876109460e8c017830d1a7215340ad80e1073e2b0c1c382e50b95038600285a716760a6c5f6402ba3a20dac0db8a210ec2128c09380e1074600ac017830d06921532070c06301c204fa093ca2123a2049c09b83a3026605e46b84137a3a228840938137036e04fe00280630d1615b461a8bc1039e2db209bc06307a615440db868b06d616dc4d984772d7a21ec43b887527aa533c0e4827102f205ec6b88f6307462d7a093d1d1036e288403182c7025a049c070c81b01c104b6002839f2405049e00281b7024e230c43a91a512325a1c95f85a6824f0b5c16984910002018c2e3836b21824c7c30484bf04e624dc0f68bc0824b247cb43400b89461d841c1800b28ae06c41df813681cf00142c0406380c6093407140d58ec60dac06a4063a3a2039c0318be281cf049c8e881b70ec614c4073974f190e1e7c5108aa300720c82073d1d1024a288412480e706c9049609380e323a206dc09286b10b0e2c8a093c0e323a206dc12c8125800a049c5f680e323a206dc09285e5173d049e00291d1036e049c09288c516760d0c0714125800a47440db8cb92df2330435785b901c6049c59d839304821a340924127800a32e48e8876306d6049c5cf80d587460352093c00501c632e4ba78bed23a217940db412586e230d208ec37503d6175c0f383190c860474023806f223d039e3b1853102360d8c1af8025025a1d7c0a740e3800a031c07183a30b4e0e7c07340e3818e038600285a70ada08544cc8929110e1932063c1b723a102062b19965288d01c63839486800b00140714015ab360664a174005810a001400a831e80470714bea401585e20016002802332ea04943478071101a020400a817902e65af4063857704b62cf4026832b048e152c8e88fe5024e2e0a063c071002a05cc0bc83a514b500560118071000a2034cba80150aee14ec063800100260de4bad8098818f04fc0024015800a008c038880d002a059ccba85510d1e0494308891b11b21b74159842701c102060028023101a1e74b158029818a031c939942103ca0204014843b035d01c6002880d0046057c2bb9975002a5af409291870ac61de40ae807082bf008ccba80152d7a04942b2918480e30e445e0402380e20014406802302be02a400a868f0ac605c443e891b2ae505c62b184810d1e23ecca08b6b0bca2efa0afc0230b0a12040af4167872209fa0afc005101a5af409f8001002649cc84d413f884e2112011c023027d057605e96fa827f202c8e841038482090c24b40dd87221a5a002c023000a005439680dd050250c450a40dd802a65d437481250aca0374282938881bb511c00a40398072040a012c02501b9040e012804c81bb013402dc03902ae016c06e84210a460db406940dd80725a9c113405b8072055cb539739044d00e60ab805b0c5e0dac290975d0b3600e40b980dc8073016c1b5852100ea166c1a6803914b5016e0ab836b0a4e1074b9c8efb00ea1484b53805b00020cac1d18ecd1d3258ac223907c80b73bec03a85b100b6541ca2f962a81bb45bc7528449231101e664493b080bb1d0ccb84053895e5f4c301404189be010402985330b0a1c8427e93fb0db218cc1b5875f0a3d014e2c2853309be11d400b856f0a021c8436c858f0a3e067445d404189be11d42c2858132ae462200bc0150042010400b84df0b0a160408184fd0a65005e0108015002e1614105404f9f9a4e0c24f40178946010401084810b0a005426f96bd2306013c0d284810b0a1c842ca8df9117a005c2b7404f890246243cf91ab20ce154429d90211e9e062c06c81b9079a0c8a020c041004212042c280150d1e137cb5e8e21009e08b41d1853e8083014c0108585002a010402696bd0b0a12040ab856f0d1e1c84b1393c92e86461c4f6841d0776147c0219733041a07641948a4e808300842c280530a41005e0d8805d0ec21d0c00b878f0c860102031c74332a2234c123836b0c8a190c000847280bb21f43198cb509bd008600a85c9002a169c3478021021a)))) (q (q (ReplayFast.packedGroup 6 0xe60b08071126900c639681f524be246c44388d5122647dc0188919118e0e8c0da85850b721d4c3578613003e2534c1c913905660aec27d82a70dfa541c24198bd087e1104735950307c900c60fa81f7041e610c0708015826e005432681da805b1cb41d1853106be287419b874f32fa07240fb82b304c602ac0704023874600b4018853100462872018c72d03ea497c48d88d913ca03f4396925f123623644f28dab027a43dc05f402d8c12550410c4021aa3206ea006c0470b0a00340104023a4521d3a006c00d073e015c0118929110e17e4056864c804700341cf8057125200b4104800d00460e7c02b8929110e09141638047021a17e43268255016a0634384402d8046093c00686b1007617e2011c00d073e1ac42fe86910482008c2ee8057125224948e58076804700342fe806b0d6223c42738337001a011c086818f0bf100360338047036a01d41cf89b5124a472c01c86090c2601240868023005a12b408582e5001a056c0c181812c565d6c029402d804600e43098623073e26d449388c71252236444380750ea21ac4016827d272e0104498864f094a4a9405c83510b8900b6011804700920434012839f136a24948e58067036a02ec0168061006100b6369815b2782216430184b1017a13fc79c4023808e0124086802d0f3e00e43098609073e26d4494888700ea019c0da8aed0096008c0a2882502223a9a025c10b091e125c05e864c80930e7c4da8925251201d4024809101b1012601c8613073e26d4495880f124a472c944807501865dc40b08049009612b432f8397094a21949cb8617292e218c17382e901fe14e2025c39f136a249417281ca8093012c02481a2818700e4309839f136a24948e5807500ce011c0da8495095e173c9cb862b10b201860ad8183030258acb04805382b606d47de4039873e26d449488d9008e046c01c89e5098d00e60618047073e039408d89b5124a472c944816100a605841cf804710b200e4030411b821a26d449388c7125223644f28e850c0d03961cf89b51252236403a89e5091d030e1cf89b5124a4a2449388c700ea011c0618e850926043406cd22d0929030e1cf89b5124e231c0238091021a009406192cf1d0a175c204409180460e7caed974f259e10ca03ac39f0d221d444da8929124e249446c88c723961cc403a809112a263742df88e304460af4206959b0cae197c4a7409180ea184c30480912916185caa084a4812326d449488372982522c301407580aa011a033c047036a1bf427d85690aa20e7caed85dd0d621cc4033877a80cb177425791b50929018e298835f02ee0132023c02b2d7a12040de802b09025af4097806504fa011c0488f4f1c4a013403a814900c60362048c12f0a76462203ac11b20cd011e0d681b1002605e40b6817700f63a6c8108f97010a02447cd98d5221a084c1128075008e462c20f832280cb00ac24096bd00ca004ca70817902da05dc03d8f371d3640847cb808503323e6c8a683ad2219019601584812d7a01940978e25009a052403180d901c904be0d9918881cb419c02680e5023740840be818b2a323cda072c53b278241e2032c0650d823d3a05dc1b5021a15a401281f3017605fc2c18617073e15143068e290ea210ac23b837309fe24943e086671b22472c0c593a281771594b4386d31226056c8d291f7295e071c0d781e307220392030c06101175a1c48991a5254648b45c78e2903390186315858302fe1564677854480834e5c2b386130c1617e406a841a807711dc164842b0d1e21f444388d908ae11ac36e80bb31b900660da8551003100e60da836e80631a140118243006212c4301875900c210ac6588a75124a112c39a403187362164490892d05ca29d40308751001e065a00cc109012e00642da402380aa1a0c01d802300065862011c03b0aa2008c01d810d007206d40ea4023821a00e406185d715da06d4c5080232a3204bc7de841502de010c01881d8804701340c38183078a008a01dca210aa20104018803a808301042a88a210a4207fc0458175002642340f840418aa24ec4003837503be09ec073811b06ea0a2c015879f0246294c25180d903e20c3c1df96bd2c8a1204000821f05fd00160028040800f0014003421b800a1c82039c00500e5086600297b483a700140e94155800a055210ac0050b190836002844e81270014049408b800a022a034c00500d105660028158841700143854205800a14a20ffc0050af107ee0028d7683eb001434941f3800a28920f8c0052ddd07b6002896083d7001431941e9800a2ec20f3c0051835078e0028b8683bb00145e941db800a311a0e7c00516f1071e0028bba838b001462841b9800a32b20d9c0050afd06be0028b66835700145f0419d800a2e4a0cdc005194506260028c28830b00142b7417f800a14fa0b8c0050a65059e002851e82bf001426f415d800a135a0a7c005098904fe00284b2827b00145e44137800a2ffa096c005160d049e0028b56824b001457a40fd800a2c52071c005165d03860028b4c81bf00144b240c7800a31d205fc005187d02a60028ba88113001464d4087800a2fda031c79f0e221c642518a8e80b3028c07e403f800a0e1458a402f8056158c39c82c7005e5404240891d0fb20e8c54683b8805f0e8c0ff402b81c6315c0178063005628ac5ea402f800a) (q (ReplayFast.packedGroup 6 0xc00780630232052ca2c81fe8013004401580090016148425884e701ce4e3a008c0090056002c51080050c0644dc273400f8002000c50e853106be03bc1758aed009a07341df81d725ed002600081b7001e0044409800880230e7c002400f800206dc007848f000a00ac89b85fc801f0004001879f000a00ac008839f001224a44438013011a04ec08980a1084e49845cb81f9001e02bca2a88a732661054021919706ee039c3b784a3061613d40958033146a0fca009c001013e00ac002839f0012249c4638929110e000c03d82f50c12004c04a80f70142079445396af001e0c5c3ab94f7002e1d242e9847508fa085c2fc864b26c21ccc2878776802f0c5c79b90cf22ce02b40678217050e00f41ff87330eee143cb0740138002108ca0b9455036207e4b0180cd009a07041a6832d05de026401a401180020162007c6272892159a006c72d0b5646b2004c00529924a842fc400780020044003400580120034002802a801b00240b8849b02be003c0f5800d02ce002c0c282050e39003600081b700021db4050800f03d600340048171030a08143aa8019111d003e000800d001205c40af81b7030a0814398800f02ce02840658150801f126c75885550c120b942eb813e801b0004004817102be057400681670b720f9c35c81b7030a4f9c99a88a0801b0004006800f0056057434e800902be1e7c050876d002607ac2db8017154612a4120976f04be05fc0fb9756802f000400981eb07a61db40da815d027e074c0f78d8d118647dc00181bf03ea540c81740138002000c06b400f800200240b8815f001a1e7c9fd81eb013a26dc0b3876d01b6032c388811702ca5a8c2f18ea72c0d00260af800d0ede2884086802b0436005c0aa80130012059c35c85b902ba1a7423a813f085607d45be9335116e217c00740098002027409080f101960024b5197e6802f0004006876f002e023c0bf401782be0034086802b08ea086c3b794491106221c43c88bd196a07ac2c78013800213ec6fc8185016e1d0c920400faa061642006c001029e127400181b7030a1cc4006802b1bf2154c0af98930862368c45687cf08e20454298813f00d20b9407a949d02cd003600081b7030a1cc4001814f093a586409f806905ca035c0af913102cd002e0db80018002009c00b4001801a00c403e8001001e00940428027001a07d4005820c801f0004013800d298e07d40424001801a00b40138001001e078c2f281dd023a00e2007c001001a003c0168027074600bc03c81dc8003003400780270002007c1d19397210a00bc0a680d50362081c2488021026e004c0434021ad7a00345108531143a0eec9ed9509036605d4733401f801a003c3b1801f01620084510811d03660eecb5e89591ccd0086000801f016209c40e4800d001e06c41dc839900520084006800f0056009c0d7823d035500a605881b10f3e00a4b5e80f280431a3439c8357127a501200fc00d001e00ac2b1868d004e007c27d849106c21cdcca9813d31f6073a00fc001001a003c015856306d61a34013801f0ebe01040109423123621f40fd823480830d8c25a93da803f0034a6381f3001a003c015836b0d1a009c00f80130042017430487370421004e006800f0d5600aa000c00d001e00ac2b1876306d61a3401382b300020b1c16b82d303e61244009812900de01043ca8679003e008430593f8808300341b5800f0056158c16382d705a61244009812900de1a34013875f096a0fc49ed85a50e6e0084336867d0f4607ec414891a802749cc0098001059a0de43608ec680774f44b1580c1054a05f201cc027018e206c0f3402d801a00b42b18031801e00aa016c7370d1a0034007802b0f4624743ec848123b9009e0138399129200b2013c0270d620e7c95f892911b200e401882b331cd00e60138481034a009c1cf802d0d62158ca7540319ae20032016c02700824afc49488d90daa00c4012802d0f2e0032018c0270062157c006802d004e010495f892911b256743048481124a472c43e86b1161613eccb8805d024600e401d89b311e21c5a018c02700824afc494858500621ac412780450d0600ec2634045804e010495f848112561f642c296bd008a157c2ca4045849e0694023802700824afc49488d92b3a1ac4c73822509021a3c49587d9110e21f40d381a9057e20fc024804504ca5752024c64b0cc61c349cd4047804e010495f892911b21ac4c7382b3005a56741128609090224948e5800d0ee209f4164806d0c96198c37d88590abe056c58594eb09f610440a09253031665c40278f0b2c5601fa020c02d0441009e013802a8073180c5ca848e8063009c48b802a805b0dac0064027801e003200ac0ed0949003600a839f0019008e0da804c801b008c49287d72d0e0032011d2bf002b011c02a8014804302a4c7d8086802b00540068021001a011c05d808a80431a34c7d813d017a193477c8882803f07a4c7d8136802b003402381b5074608543968015272e0b1c0a683b303ee0d341af832f2f5e04cc09b8391004100560068047042a1cb413e802d03ea497c48d891911b2231c00a81ed01be04b401180e10ea6184c00f894d307244e4241847f02860d3cb074023aa8218244f280fc802b00b439681f524be246c443891323ee23640118031002a550430489e5048200e40c4810d004d) (ReplayFast.packedGroup 5 0x2eb43958b4880331d5c39c83e92bdd004e00582f500320374b6a8c4316ea1d5c554400d8002001c008823b01a606d42da80090196005c17a800b084a042427d834d0c1200140fa8699001a06240e281db0aba1d4c199400d8002001c008823b036a034c2da84250212005c004809d01d6003407181d10249003600080070016004417a823b01a6005c00480cb013a03ac002820b05ca00340ce81c703d21d4c0a3400d8002001c304800b00220d3417a823b036a034c2da84fb084a042400b80090196001410581f503a206e40cd87530efa24148e58dfe80130004003801705ea002c008823b036a034c2da842502121824b0e8191001a00140fa8dcd000a0224054855d001100360008007002208ec069800b036a16d4b0e8191000610940f08689002e0424009800d00be007c59583e90bfa2bc42ae845c801b0004003800b002208ec0da80d30b6a1094084801700060784344961d0322004c1a68609071e1494514842f001a2e9200fc001000e002c008823b036a034c2da84250212005c00181e10d1258740c880130d7a4b4a009c00b0032001c00581b50c12004c2928751187500662478b0915ce2c442ae8700802f001c000809a8027001c0da8609071e0c142928b6e8023008c003400f8e621cfc2734009817e021c1e4805e800f00040018009077200ac003800f00220e6432c94c8801f003c0008011000e02141c881f5027a01640d7800712f600aa008c00b000e0bb4007c0510013001c08280010362002c003800901460284062800f0022004c0d980e70946005c00c80bd1c9e007c042854703e9007e000800300f606c406281a502a60e7c4958f25101e0eb40cf80851f863c3200cc03f0a8e2bda00bc1a500562bc48dc812480270004001807b1e863a941ef80a7042e42dc0eb90d280230004004800f0362028c062802b000e19ec0b5817903e201cc0d98ae9256e2c22007c0010056001c33d80030ac6109c39e817903e206cc8c94009800206c40048151282e0342004c001036206b40d2800b0006001c015800f08e20022007c001011a064c052805f23c200244898475234a054c07e40098ac602042ca8127117222dc1cf87d7234a474c37a87bc800f00040db8005073e003c00080070012000c002802b0bba0e7c032867f0c12023408081b32726131c95b862a800f00040018009000a00ac0038051002204d429881cd02d205d41cf80130bba18ac39885050d7e01ec042877b20463f0c74f4013800a00ac1cf8a0b000900460038009000a00ac0d681b10a5602cc07c83990022177433f81b324b9004607c8399001f0014505802a8013004400580090002))) (q (q (ReplayFast.packedGroup 4 0x141cf80108027000c21586028023001c0008003000a068408684e7095e180c3a898ae801306d400340038002001c00181b500120132007c001000500260038001001200361b4836701a60232004c01106d2000400381b5001200340ac8004801b001c0008009036a05640008007000606d48428019000e0004006800900160bd4007856902c6004c00880170c5615142c182e532f2040c24e810f085e032c3134019801a006c3a880188037002c01b40199552003600382f50016004400480170ad2154424a85fd092e1d440064017800e0004001807b0476034c0da824f01a203a4084836f084e0ca4195808307fa04d420f803b02e605ec7698ebf1d6e006c7a3803d29b9004e0038001001215a42a882f50016004411d80d3069a06d400186090d121a6434e869501d6025400e800f002603a408484270656020c064841f007605cc0bd842f0c021a04329401388c2125424b8757001b0b9408394b08013001c0008003002208ec069800b036a16d427d84250212005c004809d019604c407586ad001a004c34c869d003217f424b8757003e53c4a5840138016004c0b180190b721d5c010801f1216040c47240218bfa2aa42c1401f80220d3430487330ef9006617a81c30b3e1894313401380220d3400586090e72004c9568019193e) (ReplayFast.packedGroup 3 0x44084809701920232008c00f0002002c00180050126035c09b843103ea04b49d9869b0495002e0079619000d001600780072c320024003800100060014008800b0aa215a4257849d023e0dbc2ce84ad23b6064434e8241002a22ba005c00b0012001c0078001002206541d1836906ce07f4069809d040204e42da40118006004c00286170032005c2388603002212c43ac8cb0803300040018007000a15a40db84af09ce1d4407d4017801e000400380090006023430480050c2e1afc00985b509f6109400884b10eb2005c026834d036e055c2738203095a23b437b8652802f000c0038001084a1a7408484ac8023)) (q (ReplayFast.packedGroup 2 0x2c0008011000a0d3430481b70e6e139c5d085be8023000c005813d000206dc005800309ce00142b28005000e0004007800b000600440d5810d03ba13fc3aa801303ea04b49d98919113e4a4409b80a101ae1db44478086802700040048007021a0134084805b012e2a9a008c0030016001c00780010126) (ReplayFast.packedGroup 0 0x4804d0002001c007800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40256 : (runProg 6 (evenMask 217) (s40256,get4 s40256 0) p40256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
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
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h38 h42 h47 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s40256 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7301,(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4547 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5412,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R (R Z6597 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z169 68),Z3680,Z7513,(R u68 Z169 68)⟩,⟨Z1131,Z4670,Z1131,Z1131⟩,⟨(R u38 Z2044 38),Z5814,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2748 117),Z6831,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R (R Z7704 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1305,Z5084,Z1305,Z1305⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R u57 Z2922 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4237,(R Z7834 u47 47),(R (R u78 Z701 78) u94 94)⟩,⟨(R u29 Z1452 29),Z5281,(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6298,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3086,(R (R Z7134 u47 47) u94 94),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7387 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4608,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z5727 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R (R Z6669 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3721,(R (R Z7545 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1165,Z4688,Z1165,Z1165⟩,⟨(R u57 Z2097 57),Z5830,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2781 117),(R Z6878 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z493,Z3880,(R (R (R Z7740 u64 64) u94 94) u128 128),Z493⟩,⟨(R Z1339 u94 94),Z5164,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u106 106),Z6042,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2941 121),Z7005,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4278,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1573 15),Z5298,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2485,Z6354,Z2485,Z2485⟩,⟨Z3158,(R (R Z7172 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3548,(R Z7434 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z4633,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u38 Z1928 38),(R Z5743 u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2705,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R Z328 u79 79),Z3763,Z7586,(R Z328 u79 79)⟩,⟨(R Z1206 u32 32),Z4713,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u42 Z2159 42),Z5846,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u53 Z2822 53),Z6910,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4146 u103 103),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u4 Z564 4)⟩,⟨(R u91 Z1388 91),Z5180,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z6114,Z2332,Z2332⟩,⟨(R u121 Z2973 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4300,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5366 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7198,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,Z7470,(R u4 Z152 4)⟩,⟨Z1093,Z4650,Z1093,Z1093⟩,⟨Z1984,Z5795,Z1984,Z1984⟩,⟨(R u53 Z2728 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3806,Z7662,(R u68 Z365 68)⟩,⟨Z1231,Z4731,Z1231,Z1231⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,⟨Z2895,Z6933,Z2895,Z2895⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4185,(R (R Z7802 u64 64) u128 128),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u91 Z1422 91),Z5204,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u42 Z2360 42),Z6214,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 Z3028 121),Z7087,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z897,(R Z4525 u103 103),Z897,Z897⟩,⟨Z1765,Z5396,Z1765,Z1765⟩,⟨Z2608,Z6514,Z2608,Z2608⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3428,(R (R Z7306 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u91 Z952 91),(R Z4552 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),Z5416,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R (R Z6626 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3686,(R Z7522 u94 94),(R u68 Z173 68)⟩,⟨Z1137,Z4676,Z1137,Z1137⟩,⟨Z2073,Z5818,Z2073,Z2073⟩,⟨Z2753,(R (R Z6845 u47 47) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7712,(R u65 Z424 65)⟩,⟨Z1313,(R Z5140 u103 103),Z1313,Z1313⟩,⟨(R u42 Z2256 42),Z5994,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6981 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u15 Z706 15),Z4242,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5285,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2467,Z6313,Z2467,Z2467⟩,⟨Z3093,(R (R Z7144 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R (R Z7397 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4614,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5731 u103 103),Z1871,Z1871⟩,⟨Z2691,(R Z6677 u47 47),Z2691,Z2691⟩⟩,⟨⟨Z228,Z3733,(R Z7554 u47 47),Z228⟩,⟨Z1177,Z4693,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),Z6884,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3884,(R (R Z7745 u47 47) u94 94),(R u91 Z529 91)⟩,⟨(R u91 Z1372 91),Z5168,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2293,Z6074,Z2293,Z2293⟩,⟨(R u121 Z2945 121),(R Z7013 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4285,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u91 Z1597 91),Z5302,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2493,Z6370,Z2493,Z2493⟩,⟨(R (R Z3182 u61 61) u64 64),Z7180,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7444 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z4638,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u38 Z1937 38),(R Z5747 u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2710,Z6725,Z2710,Z2710⟩⟩,⟨⟨Z334,Z3780,Z7603,Z334⟩,⟨Z1211,Z4717,Z1211,Z1211⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,⟨(R u117 Z2843 117),(R Z6914 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4162,Z7782,(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),Z5184,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2344,Z6134,Z2344,Z2344⟩,⟨(R u121 Z2979 121),Z7038,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4304,Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5372 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z6457,Z2573,Z2573⟩,⟨(R Z3260 u128 128),Z7216,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,(R Z7480 u47 47),(R u4 Z157 4)⟩,⟨Z1101,Z4654,Z1101,Z1101⟩,⟨Z2000,Z5799,Z2000,Z2000⟩,⟨(R u53 Z2735 53),Z6787,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3826,(R (R Z7681 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5065,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2233,Z5866,Z2233,Z2233⟩,⟨(R Z2906 u128 128),Z6938,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4209 u103 103),(R (R Z7811 u64 64) u128 128),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5259 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u78 Z2378 78),(R (R Z6230 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7093,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z905,(R Z4532 u103 103),Z905,Z905⟩,⟨Z1787,Z5400,Z1787,Z1787⟩,⟨Z2613,(R Z6533 u94 94),Z2613,Z2613⟩,⟨Z3359,(R (R Z7271 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R (R Z7342 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z966,Z4597,Z966,Z966⟩,⟨(R u4 Z1838 4),(R Z5719 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,(R Z6642 u47 47),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3707,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u1 Z180 1)⟩,⟨Z1152,Z4680,Z1152,Z1152⟩,⟨(R (R Z2079 u102 102) u103 103),Z5822,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2757 53),(R Z6860 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3868,(R Z7727 u47 47),(R u65 Z431 65)⟩,⟨Z1328,(R Z5145 u103 103),Z1328,Z1328⟩,⟨Z2267,Z6010,Z2267,Z2267⟩,⟨(R u121 Z2933 121),(R Z6995 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4246,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u29 Z1507 29),Z5290,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2476 u47 47),Z6329,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R Z3100 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R Z7408 u47 47),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4620,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5735 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2695,(R (R Z6686 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z268 78),Z3739,Z7559,(R u78 Z268 78)⟩,⟨Z1181,Z4698,Z1181,Z1181⟩,⟨(R u42 Z2140 42),Z5838,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2808 53),Z6895,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R Z7755 u94 94),(R u4 Z548 4)⟩,⟨(R u91 Z1377 91),Z5172,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6086,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7022,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4289,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1649 96),Z5306,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2504 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7185 u47 47),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3582,Z7455,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,Z4642,Z1079,Z1079⟩,⟨(R u38 Z1945 38),(R Z5751 u103 103),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2716,Z6734,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R (R Z7626 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),Z4722,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2211 u47 47),Z5854,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2859,Z6923,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),Z4170,(R Z7788 u47 47),(R u68 Z587 68)⟩,⟨Z1410,Z5188,Z1410,Z1410⟩,⟨Z2348,(R Z6158 u47 47),Z2348,Z2348⟩,⟨(R u57 Z3000 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z879,Z4308,Z879,Z879⟩,⟨(R u42 Z1726 42),Z5388,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3321,Z7242,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z4660,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5804,Z2030,Z2030⟩,⟨(R u117 Z2739 117),Z6798,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,(R Z7688 u94 94),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5070,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,Z5870,Z2237,Z2237⟩,⟨(R Z2910 u128 128),(R Z6943 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4220,(R (R Z7817 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u96 Z1431 96),(R Z5263 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2428,Z6270,Z2428,Z2428⟩,⟨Z3052,(R (R Z7117 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z914,(R Z4537 u103 103),Z914,Z914⟩,⟨Z1799,Z5404,Z1799,Z1799⟩,⟨Z2635,(R Z6562 u94 94),Z2635,Z2635⟩,⟨Z3378,(R (R Z7286 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5723 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z6654,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3713,Z7541,(R u65 Z207 65)⟩,⟨Z1160,Z4684,Z1160,Z1160⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z6871 u47 47),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3876,(R Z7733 u94 94),(R Z461 u14 14)⟩,⟨(R Z1335 u94 94),Z5159,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2276,(R (R Z6028 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z2937 121),Z7001,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4250,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨(R Z2480 u64 64),Z6342,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3542,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4628,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z5739 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2700,(R (R Z6697 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z290 15),Z3759,(R (R Z7566 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1192,Z4703,Z1192,Z1192⟩,⟨(R u42 Z2151 42),Z5842,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2818 53),Z6904,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4124,(R (R Z7760 u47 47) u94 94),(R u4 Z557 4)⟩,⟨(R u91 Z1384 91),Z5176,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6098 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z2953 57),Z7027,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4293,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5310,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7193,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3589,(R (R Z7460 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1088,Z4646,Z1088,Z1088⟩,⟨(R u38 Z1949 38),Z5791,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 Z2722 53),Z6743,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3799,(R (R Z7642 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),Z4726,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2217,Z5858,Z2217,Z2217⟩,⟨(R Z2880 u64 64),Z6928,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z595,Z4177,(R (R (R Z7795 u47 47) u64 64) u128 128),Z595⟩,⟨(R Z1418 u27 27),Z5192,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6170,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u57 Z3011 57),Z7077,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z889,(R Z4520 u103 103),Z889,Z889⟩,⟨(R Z1761 u102 102),Z5392,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2601,(R Z6494 u94 94),Z2601,Z2601⟩,⟨Z3337,(R Z7253 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3672,Z7499,(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),Z4665,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2034 38),Z5809,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2743 117),(R Z6803 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R (R Z7694 u47 47) u94 94),(R u1 Z392 1)⟩,⟨Z1296,Z5080,Z1296,Z1296⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨(R u57 Z2917 57),(R Z6949 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4232,(R Z7827 u47 47),(R u78 Z693 78)⟩,⟨(R u96 Z1439 96),(R Z5267 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2448 u103 103),Z6286,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3074 u64 64),(R Z7128 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z924,(R Z4542 u103 103),Z924,Z924⟩,⟨(R Z1816 u103 103),Z5408,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,Z6570,Z2649,Z2649⟩,⟨Z3413,(R (R Z7292 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,Z7302,(R u1 Z6 1)⟩,⟨(R Z942 u27 27),(R Z4548 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5413,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R (R Z6600 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z170 68),Z3682,Z7516,(R u68 Z170 68)⟩,⟨Z1132,Z4672,Z1132,Z1132⟩,⟨(R u38 Z2046 38),Z5815,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2750 117),Z6832,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3858,Z7705,(R u65 Z418 65)⟩,⟨Z1310,Z5085,Z1310,Z1310⟩,⟨(R u42 Z2253 42),Z5982,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z2926 57),Z6960,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4238,(R (R Z7836 u64 64) u128 128),(R (R u78 Z702 78) u94 94)⟩,⟨(R u29 Z1453 29),Z5282,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6302,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3087,(R Z7135 u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R (R Z7391 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4609,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z5728 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R (R Z6670 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z218 65),Z3722,(R (R Z7551 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1166,Z4689,Z1166,Z1166⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3881,(R Z7742 u94 94),(R u15 Z500 15)⟩,⟨(R Z1340 u94 94),Z5165,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2290 u106 106),Z6050,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2942 121),(R Z7006 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4280,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5299,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2487,Z6358,Z2487,Z2487⟩,⟨(R (R Z3179 u61 61) u64 64),Z7173,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,Z7438,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z4634,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u38 Z1929 38),(R Z5744 u103 103),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2706,(R (R Z6710 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3775,(R (R Z7587 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),Z4714,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2160 42),Z5847,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 Z2833 117),Z6911,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4148 u103 103),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z566 4)⟩,⟨(R u91 Z1389 91),Z5181,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2334,Z6122,Z2334,Z2334⟩,⟨(R u121 Z2974 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5369 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3257,(R Z7199 u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,(R (R Z7473 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1098,Z4651,Z1098,Z1098⟩,⟨Z1990,Z5796,Z1990,Z1990⟩,⟨(R u53 Z2729 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3808,(R (R Z7666 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z2224,Z5863,Z2224,Z2224⟩,⟨Z2898,Z6934,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z632 78),Z4186,Z7804,(R u78 Z632 78)⟩,⟨(R u91 Z1423 91),Z5205,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u38 Z2362 38),Z6218,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7089,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z899,(R Z4528 u103 103),Z899,Z899⟩,⟨Z1773,Z5397,Z1773,Z1773⟩,⟨Z2609,Z6526,Z2609,Z2609⟩,⟨Z3353,Z7261,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R (R Z7319 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),Z4589,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,(R (R Z6628 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3688,(R Z7523 u94 94),(R u68 Z174 68)⟩,⟨Z1141,Z4677,Z1141,Z1141⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R u53 Z2754 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R (R Z7717 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1316,(R Z5141 u103 103),Z1316,Z1316⟩,⟨(R u42 Z2258 42),Z6000,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2930 121),Z6986,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4243,(R (R Z7842 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5286,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2469,Z6318,Z2469,Z2469⟩,⟨Z3094,Z7146,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7400,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4615,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5732 u103 103),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2692,(R Z6678 u47 47),Z2692,Z2692⟩⟩,⟨⟨(R u38 Z244 38),Z3735,(R (R Z7556 u64 64) u128 128),(R u38 Z244 38)⟩,⟨Z1178,Z4694,Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2805 u102 102),Z6885,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z535 91),Z3885,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),Z5169,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2294 u106 106),Z6077,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4286,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1637 96),Z5303,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2495,Z6372,Z2495,Z2495⟩,⟨(R Z3183 u61 61),Z7182,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R Z7449 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z4639,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1938 38),(R Z5748 u103 103),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2713,Z6727,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z335 4),Z3782,(R (R Z7604 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1212,Z4718,Z1212,Z1212⟩,⟨Z2191,Z5851,Z2191,Z2191⟩,⟨(R u117 Z2845 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4166,Z7785,(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),Z5185,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u121 Z2981 121),Z7048,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z869,Z4305,Z869,Z869⟩,⟨Z1706,Z5383,Z1706,Z1706⟩,⟨Z2576,Z6462,Z2576,Z2576⟩,⟨Z3263,(R (R Z7226 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,(R (R Z7482 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1103,Z4656,Z1103,Z1103⟩,⟨(R Z2001 u47 47),Z5800,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6789,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),Z3827,(R (R Z7684 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5066,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2234,Z5867,Z2234,Z2234⟩,⟨(R Z2907 u128 128),Z6940,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4210 u103 103),(R Z7812 u47 47),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5260 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u78 Z2384 78),(R (R Z6232 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3039 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z908,(R Z4533 u103 103),Z908,Z908⟩,⟨Z1788,Z5401,Z1788,Z1788⟩,⟨Z2623,(R Z6538 u94 94),Z2623,Z2623⟩,⟨Z3373,(R (R Z7277 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,Z7347,(R u1 Z17 1)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨(R u68 Z1848 68),(R Z5720 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,Z6646,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z181 1),Z3708,Z7537,(R u1 Z181 1)⟩,⟨Z1153,Z4681,Z1153,Z1153⟩,⟨(R (R Z2080 u102 102) u103 103),Z5823,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2758 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,Z3873,(R (R Z7729 u64 64) u128 128),Z436⟩,⟨Z1329,(R Z5146 u103 103),Z1329,Z1329⟩,⟨Z2273,Z6014,Z2273,Z2273⟩,⟨(R u121 Z2934 121),(R Z6997 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4247,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u29 Z1509 29),Z5291,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6330,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3101 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R (R Z7410 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4622,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),(R Z5736 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2697,(R (R Z6688 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R Z277 u102 102),Z3741,(R (R Z7560 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1182,Z4700,Z1182,Z1182⟩,⟨(R u42 Z2145 42),Z5839,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u53 Z2809 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3967,(R (R Z7756 u47 47) u94 94),(R u4 Z551 4)⟩,⟨(R u91 Z1378 91),Z5173,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6092 u47 47),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u57 Z2950 57),Z7023,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4290,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5307,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2505 u128 128),Z6402,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,Z7456,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,Z4643,Z1081,Z1081⟩,⟨(R u38 Z1946 38),(R Z5752 u103 103),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2717,Z6736,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),Z4723,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2212 u47 47),Z5855,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2865,Z6924,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z589 68),Z4172,(R (R Z7790 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5189,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u42 Z2349 42),Z6162,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 Z3001 57),Z7068,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z882,Z4309,Z882,Z882⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5389,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2598,(R (R Z6489 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3325,Z7244,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,(R (R Z7488 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z4661,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z2031 38),Z5805,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u117 Z2740 117),Z6800,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3831,(R Z7689 u94 94),Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5071,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2238,Z5871,Z2238,Z2238⟩,⟨(R Z2911 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4221,(R (R Z7822 u64 64) u128 128),(R u78 Z687 78)⟩,⟨(R u96 Z1432 96),(R Z5264 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2430,Z6274,Z2430,Z2430⟩,⟨Z3061,Z7119,Z3061,Z3061⟩⟩,⟨⟨Z915,(R Z4538 u103 103),Z915,Z915⟩,⟨(R Z1813 u103 103),Z5405,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2639,Z2639⟩,⟨Z3382,(R Z7287 u47 47),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7365,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4605,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5724 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z6658,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3716,Z7542,(R u65 Z208 65)⟩,⟨Z1161,Z4685,Z1161,Z1161⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5827,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2762 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3877,(R Z7735 u94 94),(R u78 Z472 78)⟩,⟨(R Z1336 u94 94),Z5161,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2278,Z6030,Z2278,Z2278⟩,⟨(R u121 Z2938 121),Z7002,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4252,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5295,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2481,(R (R Z6346 u64 64) u128 128),Z2481,Z2481⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7167 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,Z7426,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4629,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z5740 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2701,(R (R Z6698 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u15 Z296 15),Z3760,Z7567,(R u15 Z296 15)⟩,⟨Z1195,Z4704,Z1195,Z1195⟩,⟨(R u42 Z2154 42),Z5843,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2819 53),(R Z6907 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4126,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z560 4)⟩,⟨(R u91 Z1385 91),Z5177,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,(R (R Z6100 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7028 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4294,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5311,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7194,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3591,Z7462,(R u4 Z149 4)⟩,⟨Z1090,Z4647,Z1090,Z1090⟩,⟨(R u38 Z1950 38),Z5792,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2724 53),(R Z6745 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3801,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z352 4)⟩,⟨Z1224,Z4727,Z1224,Z1224⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨(R Z2881 u64 64),(R Z6929 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z599,Z4178,(R (R Z7796 u64 64) u128 128),Z599⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5197 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u42 Z2354 42),Z6174,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u57 Z3013 57),(R Z7079 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z890,(R Z4521 u103 103),Z890,Z890⟩,⟨(R Z1762 u106 106),Z5393,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6502,Z2602,Z2602⟩,⟨Z3339,(R (R Z7254 u47 47) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,(R (R Z7500 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),Z4666,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2038,Z5811,Z2038,Z2038⟩,⟨(R u117 Z2744 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3837,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z395 1)⟩,⟨Z1299,Z5081,Z1299,Z1299⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u57 Z2918 57),Z6952,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4233,(R (R Z7829 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R u29 Z1448 29),Z5277,(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6290 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3075 u64 64),(R Z7129 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z930,(R Z4544 u103 103),Z930,Z930⟩,⟨(R Z1817 u103 103),Z5409,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2658,Z6577,Z2658,Z2658⟩,⟨Z3415,Z7294,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,Z7303,(R u1 Z7 1)⟩,⟨(R u91 Z945 91),(R Z4549 u103 103),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1828 4),Z5414,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,Z6606,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z171 68),Z3683,Z7520,(R u68 Z171 68)⟩,⟨Z1134,Z4673,Z1134,Z1134⟩,⟨Z2047,Z5816,Z2047,Z2047⟩,⟨(R u117 Z2751 117),Z6833,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,Z7706,(R u65 Z421 65)⟩,⟨Z1311,Z5086,Z1311,Z1311⟩,⟨(R u42 Z2254 42),Z5986,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2927 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4239,(R Z7837 u47 47),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5283,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3088,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7392 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4610,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5729 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,(R (R Z6672 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z7552,(R u65 Z219 65)⟩,⟨Z1172,Z4690,Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3882,(R Z7743 u94 94),(R u15 Z506 15)⟩,⟨(R u91 Z1369 91),Z5166,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2291 u106 106),Z6054,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4282,Z758,Z758⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5300,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2489,(R Z6362 u94 94),Z2489,Z2489⟩,⟨(R (R Z3180 u61 61) u64 64),Z7175,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R Z7441 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z4636,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1931 38),(R Z5745 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2707,Z6716,Z2707,Z2707⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3776,(R (R Z7594 u47 47) u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z4715,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2161 42),Z5848,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u117 Z2834 117),Z6912,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4158,(R (R Z7775 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u91 Z1390 91),Z5182,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨(R u121 Z2976 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4302,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5370 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6454 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3258 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3598,Z7475,(R u4 Z154 4)⟩,⟨Z1099,Z4652,Z1099,Z1099⟩,⟨Z1996,Z5797,Z1996,Z1996⟩,⟨(R u53 Z2731 53),Z6779,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3809,(R (R Z7672 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5057,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨Z2901,(R Z6936 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z634 78),Z4187,(R Z7805 u47 47),(R u78 Z634 78)⟩,⟨(R u91 Z1424 91),Z5206,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z6222 u47 47),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u121 Z3036 121),Z7091,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z901,(R Z4529 u103 103),Z901,Z901⟩,⟨Z1776,Z5398,Z1776,Z1776⟩,⟨Z2610,(R (R Z6530 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3355,(R Z7262 u47 47),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,(R (R Z7331 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),Z4590,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1836 4),(R Z5717 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,Z6634,Z2668,Z2668⟩⟩,⟨⟨Z175,Z3691,(R Z7525 u94 94),Z175⟩,⟨Z1146,Z4678,Z1146,Z1146⟩,⟨(R (R Z2077 u102 102) u103 103),Z5820,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2755 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,(R (R Z7722 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1317,(R Z5142 u103 103),Z1317,Z1317⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨(R u121 Z2931 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4244,(R Z7843 u47 47),(R u15 Z708 15)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5288,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨Z3098,(R Z7149 u47 47),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7401 u94 94),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4616,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5733 u103 103),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2693,Z6682,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u14 14),Z3737,Z7557,(R Z249 u14 14)⟩,⟨Z1179,Z4696,Z1179,Z1179⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2806,Z6886,Z2806,Z2806⟩⟩,⟨⟨(R Z541 u79 79),Z3886,(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z541 u79 79)⟩,⟨(R u91 Z1374 91),Z5170,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨(R u57 Z2947 57),(R Z7019 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4287,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1638 96),Z5304,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,⟨(R Z3184 u64 64),Z7183,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3570,(R (R Z7450 u47 47) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u93 93),Z4640,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u38 Z1939 38),(R Z5749 u103 103),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2714,(R Z6728 u47 47),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z339 4),Z3783,(R (R Z7617 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),Z4720,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨(R u117 Z2847 117),Z6917,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4168,(R (R Z7786 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨Z2346,Z6150,Z2346,Z2346⟩,⟨(R Z2998 u106 106),(R (R Z7052 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z875,Z4306,Z875,Z875⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨Z2581,Z6474,Z2581,Z2581⟩,⟨Z3317,Z7232,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3642,(R Z7483 u47 47),(R u68 Z159 68)⟩,⟨Z1114,Z4657,Z1114,Z1114⟩,⟨(R Z2002 u47 47),Z5801,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2737 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3828,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5067,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨Z2908,Z6941,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z682 78),(R Z4212 u103 103),(R (R Z7814 u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u91 Z1429 91),(R Z5261 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u78 Z2390 78),Z6234,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7106 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z911,(R Z4534 u103 103),Z911,Z911⟩,⟨Z1789,Z5402,Z1789,Z1789⟩,⟨Z2633,(R Z6546 u94 94),Z2633,Z2633⟩,⟨Z3375,Z7279,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R (R Z7352 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4601,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z5721 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,(R (R Z6650 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z202 65),Z3710,(R (R Z7538 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1155,Z4682,Z1155,Z1155⟩,⟨(R Z2081 u103 103),Z5824,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z6866 u47 47),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨Z440,Z3874,(R (R (R Z7731 u47 47) u64 64) u128 128),Z440⟩,⟨Z1330,(R Z5147 u103 103),Z1330,Z1330⟩,⟨Z2274,Z6022,Z2274,Z2274⟩,⟨(R u121 Z2935 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4248,(R (R Z7851 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1518,Z5292,Z1518,Z1518⟩,⟨(R (R Z2478 u47 47) u64 64),Z6334,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3102,Z7159,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7412,Z35⟩,⟨(R u68 Z1012 68),Z4625,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R Z5737 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2698,(R Z6690 u47 47),Z2698,Z2698⟩⟩,⟨⟨Z281,Z3756,(R Z7561 u47 47),Z281⟩,⟨Z1186,Z4701,Z1186,Z1186⟩,⟨(R u42 Z2147 42),Z5840,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2810 53),Z6901,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3970,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),Z5174,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6094,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u57 Z2951 57),(R Z7024 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4291,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5308,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6406,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7189,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z7457,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4644,Z1082,Z1082⟩,⟨(R u38 Z1947 38),Z5789,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2718,(R Z6738 u94 94),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R (R Z7632 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1221,Z4724,Z1221,Z1221⟩,⟨(R Z2215 u47 47),Z5856,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2875,Z6926,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z590 68),Z4174,(R (R Z7793 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5190,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u38 Z2350 38),(R (R Z6166 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u57 Z3002 57),Z7071,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z885,Z4310,Z885,Z885⟩,⟨Z1741,Z5390,Z1741,Z1741⟩,⟨Z2599,(R (R Z6490 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3327,(R (R Z7247 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7491 u94 94),(R u68 Z163 68)⟩,⟨Z1125,Z4662,Z1125,Z1125⟩,⟨(R u38 Z2032 38),Z5806,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2741 117),Z6801,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3832,(R Z7691 u94 94),Z387⟩,⟨Z1288,Z5072,Z1288,Z1288⟩,⟨Z2239,Z5872,Z2239,Z2239⟩,⟨(R u57 Z2914 57),Z6946,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4228,(R Z7824 u47 47),(R u78 Z689 78)⟩,⟨(R u96 Z1433 96),(R Z5265 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2433,Z6278,Z2433,Z2433⟩,⟨Z3072,Z7122,Z3072,Z3072⟩⟩,⟨⟨Z916,(R Z4540 u103 103),Z916,Z916⟩,⟨(R Z1814 u103 103),Z5406,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2645,Z2645⟩,⟨Z3385,(R (R Z7289 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7367 u47 47),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4606,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5725 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,(R Z6662 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z212 65),Z3718,(R Z7543 u47 47),(R u65 Z212 65)⟩,⟨Z1162,Z4686,Z1162,Z1162⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5828,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6874,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3878,(R Z7736 u94 94),(R u78 Z478 78)⟩,⟨(R Z1337 u94 94),Z5162,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2285,Z6034,Z2285,Z2285⟩,⟨(R u121 Z2939 121),Z7003,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4270 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u29 Z1568 29),Z5296,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2482,(R (R Z6348 u64 64) u128 128),Z2482,Z2482⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,Z7428,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5741 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2703,(R (R Z6700 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u15 Z301 15),Z3761,Z7576,(R u15 Z301 15)⟩,⟨Z1198,Z4705,Z1198,Z1198⟩,⟨(R u42 Z2157 42),Z5844,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u53 Z2820 53),Z6908,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4127,(R (R Z7763 u47 47) u94 94),(R u4 Z561 4)⟩,⟨(R u91 Z1386 91),Z5178,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2326,Z6102,Z2326,Z2326⟩,⟨(R u57 Z2955 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5312,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6434,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7196,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3593,Z7464,(R u4 Z150 4)⟩,⟨Z1091,Z4648,Z1091,Z1091⟩,⟨Z1978,Z5793,Z1978,Z1978⟩,⟨(R u53 Z2725 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3803,Z7655,(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),Z4729,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z5860,Z2220,Z2220⟩,⟨(R Z2883 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4180,Z7799,(R u29 (R u15 Z611 15) 29)⟩,⟨(R Z1420 u32 32),Z5200,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u38 Z2356 38),Z6206,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u121 Z3026 121),(R (R Z7081 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z894,(R Z4522 u103 103),Z894,Z894⟩,⟨(R (R Z1763 u102 102) u106 106),Z5394,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2606,Z6506,Z2606,Z2606⟩,⟨Z3341,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R Z7502 u94 94),(R u68 Z167 68)⟩,⟨Z1129,Z4667,Z1129,Z1129⟩,⟨(R u38 Z2041 38),Z5812,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u117 Z2745 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3839,Z7700,(R u1 Z396 1)⟩,⟨Z1300,Z5082,Z1300,Z1300⟩,⟨(R u42 Z2243 42),Z5970,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2920 57),Z6953,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4234,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R u78 Z699 78) u94 94)⟩,⟨(R u29 Z1449 29),Z5278,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R Z2450 u79 79),(R (R Z6292 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3076,(R Z7131 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R Z938 u27 27),(R Z4545 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨Z2659,Z6581,Z2659,Z2659⟩,⟨Z3417,Z7298,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R Z7304 u47 47),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),(R Z4550 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),Z5415,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6622,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3684,(R (R Z7521 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1135,Z4674,Z1135,Z1135⟩,⟨Z2055,Z5817,Z2055,Z2055⟩,⟨(R u117 Z2752 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R (R Z7711 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1312,Z5087,Z1312,Z1312⟩,⟨(R u42 Z2255 42),(R Z5990 u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z2928 57),Z6976,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4240,(R (R Z7839 u64 64) u128 128),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5284,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2465,(R Z6310 u94 94),Z2465,Z2465⟩,⟨Z3092,Z7143,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4613,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,(R Z5730 u103 103),Z1865,Z1865⟩,⟨Z2690,Z6674,Z2690,Z2690⟩⟩,⟨⟨Z225,Z3730,Z7553,Z225⟩,⟨Z1176,Z4692,Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2786 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3883,(R Z7744 u94 94),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),Z5167,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2292 u106 106),Z6065,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2944 121),Z7012,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4284,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1588 96),Z5301,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2491,(R Z6364 u94 94),Z2491,Z2491⟩,⟨(R (R Z3181 u61 61) u64 64),Z7179,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R (R Z7443 u64 64) u128 128),Z88⟩,⟨(R u117 Z1056 117),Z4637,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1935 38),(R Z5746 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2709,Z6717,Z2709,Z2709⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3778,(R (R (R Z7596 u64 64) u94 94) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),Z4716,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2162 42),Z5849,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u117 Z2836 117),Z6913,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4161,(R (R Z7781 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),Z5183,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z6130 u94 94),Z2342,Z2342⟩,⟨(R u121 Z2977 121),Z7037,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z859,Z4303,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5371 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6456 u94 94),Z2560,Z2560⟩,⟨(R Z3259 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3601,(R (R Z7478 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1100,Z4653,Z1100,Z1100⟩,⟨(R Z1998 u47 47),Z5798,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2732 53),Z6785,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,(R (R Z7677 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5062 u103 103),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2230,Z5865,Z2230,Z2230⟩,⟨Z2904,Z6937,Z2904,Z2904⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4190,(R (R Z7807 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5207,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2377,Z6226,Z2377,Z2377⟩,⟨(R u121 Z3037 121),(R Z7092 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z903,(R Z4530 u103 103),Z903,Z903⟩,⟨Z1782,Z5399,Z1782,Z1782⟩,⟨Z2611,(R (R Z6532 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3357,(R (R Z7264 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7337,(R u1 Z15 1)⟩,⟨(R u91 Z961 91),Z4593,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1837 4),(R Z5718 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2669,Z6638,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3692,(R (R Z7528 u47 47) u94 94),(R u1 Z176 1)⟩,⟨Z1151,Z4679,Z1151,Z1151⟩,⟨(R (R Z2078 u102 102) u103 103),Z5821,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z6858,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R (R Z7726 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1322,(R Z5144 u103 103),Z1322,Z1322⟩,⟨Z2261,Z6006,Z2261,Z2261⟩,⟨(R u121 Z2932 121),(R Z6992 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4245,(R (R Z7845 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u29 Z1505 29),Z5289,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6326,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3099 u128 128),Z7150,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7403,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4617,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),(R Z5734 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2694,(R (R Z6685 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z262 78),Z3738,(R Z7558 u47 47),(R u78 Z262 78)⟩,⟨Z1180,Z4697,Z1180,Z1180⟩,⟨(R u42 Z2138 42),Z5837,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 Z2807 53),Z6887,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z3910,(R Z7754 u94 94),Z546⟩,⟨(R u91 Z1375 91),Z5171,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2302,Z6082,Z2302,Z2302⟩,⟨(R u57 Z2948 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4288,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1640 96),Z5305,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2503 u128 128),Z6394,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3205 u128 128),Z7184,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z4641,Z1076,Z1076⟩,⟨(R u38 Z1942 38),(R Z5750 u103 103),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2715,(R (R Z6730 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R (R Z7622 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z4721,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z5853,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2857 u103 103),Z6919,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z586 68),Z4169,Z7787,(R u68 Z586 68)⟩,⟨Z1409,Z5187,Z1409,Z1409⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩,⟨⟨Z877,Z4307,Z877,Z877⟩,⟨(R u42 (R u38 Z1723 38) 42),Z5387,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2582,Z6478,Z2582,Z2582⟩,⟨Z3319,(R (R Z7237 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R (R Z7485 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1115,Z4658,Z1115,Z1115⟩,⟨(R Z2003 u47 47),Z5803,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2738 117),(R Z6796 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3829,(R (R Z7687 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z5069,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z5869,Z2236,Z2236⟩,⟨(R Z2909 u128 128),Z6942,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4217,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R u91 Z1430 91),(R Z5262 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6242,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7110,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z913,(R Z4536 u103 103),Z913,Z913⟩,⟨Z1794,Z5403,Z1794,Z1794⟩,⟨Z2634,(R Z6549 u94 94),Z2634,Z2634⟩,⟨Z3376,(R (R Z7282 u64 64) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R (R Z7359 u47 47) u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4603,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R Z5722 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,(R (R Z6652 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3712,Z7540,(R u65 Z206 65)⟩,⟨Z1158,Z4683,Z1158,Z1158⟩,⟨(R Z2082 u102 102),Z5825,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2760 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3875,(R (R Z7732 u64 64) u128 128),(R u42 Z456 42)⟩,⟨Z1334,Z5158,Z1334,Z1334⟩,⟨Z2275,(R (R Z6026 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2936 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4249,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5293,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6338 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3103 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7420 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4626,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5738 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,Z6694,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z289 15),Z3758,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1189,Z4702,Z1189,Z1189⟩,⟨(R u42 Z2149 42),Z5841,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 Z2817 53),Z6902,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4122,(R Z7759 u94 94),(R u4 Z555 4)⟩,⟨(R u91 Z1381 91),Z5175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2320 u61 61),(R (R Z6097 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4292,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5309,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6413,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3211,(R Z7192 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,(R Z7458 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4645,Z1087,Z1087⟩,⟨(R u38 Z1948 38),Z5790,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2721 53),Z6742,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3791,Z7641,(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),Z4725,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z5857,Z2216,Z2216⟩,⟨Z2878,Z6927,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),Z4176,(R Z7794 u47 47),(R u68 Z592 68)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5191,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2351,(R (R Z6168 u64 64) u128 128),Z2351,Z2351⟩,⟨(R u57 Z3010 57),(R Z7072 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z888,Z4311,Z888,Z888⟩,⟨(R (R Z1760 u102 102) u106 106),Z5391,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2600,(R (R Z6492 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3331,(R Z7248 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,Z7495,(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z4664,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2033 38),Z5807,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2742 117),Z6802,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R Z7692 u94 94),(R u1 Z389 1)⟩,⟨Z1291,(R Z5077 u103 103),Z1291,Z1291⟩,⟨Z2240,Z5954,Z2240,Z2240⟩,⟨(R u57 Z2916 57),Z6948,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4230,(R (R Z7826 u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R u96 Z1438 96),(R Z5266 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2439,(R Z6284 u47 47),Z2439,Z2439⟩,⟨(R Z3073 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z917,(R Z4541 u103 103),Z917,Z917⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2646,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2646,Z2646⟩,⟨Z3412,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7369 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4607,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z5726 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z6666,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7544,(R u65 Z213 65)⟩,⟨Z1163,Z4687,Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z5829,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3879,(R Z7739 u94 94),(R Z490 u106 106)⟩,⟨Z1338,Z5163,Z1338,Z1338⟩,⟨Z2287,Z6038,Z2287,Z2287⟩,⟨(R u121 Z2940 121),Z7004,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4272 u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5297,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2484,Z6350,Z2484,Z2484⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z4632,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u38 Z1926 38),(R Z5742 u103 103),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2704,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z304,Z3762,(R (R Z7577 u64 64) u128 128),Z304⟩,⟨(R Z1203 u32 32),Z4706,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2158 42),Z5845,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u53 Z2821 53),Z6909,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4128,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z563 4)⟩,⟨(R u91 Z1387 91),Z5179,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,Z6110,Z2330,Z2330⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7031 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5365 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7197,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3594,(R (R Z7467 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1092,Z4649,Z1092,Z1092⟩,⟨Z1981,Z5794,Z1981,Z1981⟩,⟨(R u53 Z2726 53),Z6760,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3805,(R (R Z7659 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),Z4730,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z5861,Z2221,Z2221⟩,⟨Z2892,Z6932,Z2892,Z2892⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),Z4182,(R Z7800 u47 47),(R u29 (R u15 Z613 15) 29)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5201,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6210,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u121 Z3027 121),Z7086,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z895,(R Z4524 u103 103),Z895,Z895⟩,⟨(R (R Z1764 u102 102) u106 106),Z5395,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2607,Z6510,Z2607,Z2607⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,(R (R Z7511 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1130,Z4668,Z1130,Z1130⟩,⟨(R u38 Z2042 38),Z5813,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2747 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,Z7701,(R u1 Z398 1)⟩,⟨Z1302,Z5083,Z1302,Z1302⟩,⟨(R u42 Z2245 42),Z5974,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2921 57),Z6957,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4236,(R (R Z7832 u64 64) u128 128),(R u78 Z700 78)⟩,⟨(R u29 Z1450 29),Z5279,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6294,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3078 u64 64),(R Z7133 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z940,(R Z4546 u103 103),Z940,Z940⟩,⟨(R u4 Z1822 4),Z5411,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z6582,Z2660,Z2660⟩,⟨Z3418,Z7299,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40256 ok40256)
