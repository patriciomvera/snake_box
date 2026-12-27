import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s11204 : Store4 := (node (node (node (node (node (lf 90117) (lf 7047028807) (lf 1022408384273760268) (lf 90117)) (node (lf 5435957261) (lf 122610379350227) (lf 124809335210040) (lf 5435957261)) (node (lf 34636831121423) (lf 1126030763894587562) (lf 8560009903114404757516) (lf 34636831121423)) (node (lf 26941189316623) (lf 3195173) (lf 990879889286758426) (lf 26941189316623))) (node (node (lf 1155205) (lf 13758980291) (lf 1022413882368851988) (lf 1155205)) (node (lf 1220755) (lf 14967070879) (lf 1022435875957178438) (lf 1220755)) (node (lf 12013838499) (lf 2023651) (lf 999883789201260558) (lf 12013838499)) (node (lf 103915996995733) (lf 3391835) (lf 120957016981536) (lf 103915996995733))) (node (node (lf 900812294652559492) (lf 1071978771065159878) (lf 1022407286104293408) (lf 900812294652559492)) (node (lf 1761439) (lf 15101206689) (lf 639588117061419020) (lf 1761439)) (node (lf 7046766631) (lf 136904835801273) (lf 693635710636474388) (lf 7046766631)) (node (lf 1515701) (lf 1474588) (lf 120960238354494) (lf 1515701))) (node (node (lf 774698310208405636) (lf 122610110881991) (lf 1022435873675477028) (lf 774698310208405636)) (node (lf 32437673631771) (lf 136905372803301) (lf 846761401736445964) (lf 32437673631771)) (node (lf 15637881001) (lf 139654621692128) (lf 747678906165018644) (lf 15637881001)) (node (lf 1548465) (lf 1966260) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1138821) (lf 7047094345) (lf 1022425976460066828) (lf 1138821)) (node (lf 9731956877) (lf 122610245066907) (lf 124809066807384) (lf 9731956877)) (node (lf 14966595743) (lf 17114718439) (lf 999895883695128588) (lf 14966595743)) (node (lf 96218744414351) (lf 3244337) (lf 990888685379911706) (lf 96218744414351))) (node (node (lf 122887) (lf 114912724082829) (lf 1022431474555158548) (lf 122887)) (node (lf 1269907) (lf 9371954918371161194654) (lf 124809469624400) (lf 1269907)) (node (lf 125906229469349) (lf 1859795) (lf 990879888481452046) (lf 125906229469349)) (node (lf 103915996881045) (lf 3187075) (lf 6789194543922755797030) (lf 103915996881045))) (node (node (lf 1812062219) (lf 184723389874192) (lf 124807187529760) (lf 1812062219)) (node (lf 5972893717) (lf 1859747) (lf 6789068428839538032652) (lf 5972893717)) (node (lf 3825606697) (lf 2056379) (lf 999883789603913748) (lf 3825606697)) (node (lf 16711622837) (lf 1966108) (lf 14899970110) (lf 16711622837))) (node (node (lf 1171471) (lf 14967038163) (lf 1022425978204897318) (lf 1171471)) (node (lf 120409073868939) (lf 9150666052579048063144) (lf 990876589812301836) (lf 120409073868939)) (node (lf 6862972516324592599178) (lf 3260681) (lf 990893083023835156) (lf 6862972516324592599178)) (node (lf 103366442483872) (lf 2031820) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 1597579) (lf 15638012103) (lf 138003474382860) (lf 1597579)) (node (lf 10805715085) (lf 9224362949183415074970) (lf 124807723647038) (lf 10805715085)) (node (lf 14966579343) (lf 1958063) (lf 122060555780108) (lf 14966579343)) (node (lf 1369121227842846736) (lf 3178809) (lf 122060555894810) (lf 1369121227842846736))) (node (node (lf 335897) (lf 121510062301325) (lf 1022405086678351898) (lf 335897)) (node (lf 1220629) (lf 15101321433) (lf 1044959922616074328) (lf 1220629)) (node (lf 10846892702916925472774) (lf 16712130775) (lf 999895883829346318) (lf 10846892702916925472774)) (node (lf 1515699) (lf 13690437639) (lf 122056931262502) (lf 1515699))) (node (node (lf 13624254603) (lf 8855446076609772716176) (lf 124809335013408) (lf 13624254603)) (node (lf 1253525) (lf 125909249589412) (lf 7969660049559096819724) (lf 1253525)) (node (lf 11879653543) (lf 17114718431) (lf 6789122476433113088020) (lf 11879653543)) (node (lf 12685107381) (lf 16107421726) (lf 12685107381) (lf 12685107381))) (node (node (lf 783713206245908618) (lf 136904298930391) (lf 1022418282294476848) (lf 783713206245908618)) (node (lf 981886983751221386) (lf 1958115) (lf 6493974566855176880140) (lf 981886983751221386)) (node (lf 103915728511117) (lf 3244301) (lf 122060555845652) (lf 103915728511117)) (node (lf 125907840344261) (lf 16644833376) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 106501) (lf 14564335817) (lf 1022401787740766228) (lf 106501)) (node (lf 14027202705) (lf 123160135155916) (lf 124809335308356) (lf 14027202705)) (node (lf 1008894837821472912) (lf 16175145137) (lf 990873291411587086) (lf 1008894837821472912)) (node (lf 1482931) (lf 3391803) (lf 7969822190140798730272) (lf 1482931))) (node (node (lf 1646737) (lf 990906280989769868) (lf 1022431474957811738) (lf 1646737)) (node (lf 98966248267908) (lf 15101305049) (lf 5460875833932270125068) (lf 98966248267908)) (node (lf 1035923583082487970) (lf 2023639) (lf 6125012668180596998164) (lf 1035923583082487970)) (node (lf 135252279705766) (lf 136351924568071) (lf 999917876343930928) (lf 135252279705766))) (node (node (lf 13624369291) (lf 14698569923) (lf 1022408385884373028) (lf 13624369291)) (node (lf 12416393365) (lf 9076870068535266394310) (lf 5903651734897633214476) (lf 12416393365)) (node (lf 12416524453) (lf 16712081633) (lf 7969714097152671875092) (lf 12416524453)) (node (lf 69823216705567) (lf 15033794656) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 3288473615) (lf 1117015867454570648) (lf 1044959919931719728) (lf 3288473615)) (node (lf 18143888187405) (lf 1859755) (lf 7674566187574735667212) (lf 18143888187405)) (node (lf 846773498580123788) (lf 3277077) (lf 846764701210902554) (lf 846773498580123788)) (node (lf 15503777987) (lf 1022398488668962828) (lf 15503777987) (lf 15503777987))))) (node (node (node (node (lf 155655) (lf 5436416069) (lf 1022418279878557708) (lf 155655)) (node (lf 3288604689) (lf 122610379350219) (lf 1044959920468590648) (lf 3288604689)) (node (lf 34636696870927) (lf 16175194343) (lf 747674508118507532) (lf 34636696870927)) (node (lf 34637904994319) (lf 3309861) (lf 999887088541499418) (lf 34637904994319))) (node (node (lf 1220741) (lf 14698520779) (lf 124807187431444) (lf 1220741)) (node (lf 10403094675) (lf 140202699612319) (lf 124809335324742) (lf 10403094675)) (node (lf 11476983971) (lf 2023635) (lf 6125039686479826386958) (lf 11476983971)) (node (lf 103916265447589) (lf 3318163) (lf 122056528609312) (lf 103916265447589))) (node (node (lf 1138699) (lf 1071971074081079438) (lf 1022408385615937568) (lf 1138699)) (node (lf 117658348617874) (lf 1876195) (lf 990869992742436876) (lf 117658348617874)) (node (lf 3288670245) (lf 1121531562716496056) (lf 7674539170375017906196) (lf 3288670245)) (node (lf 16711622837) (lf 15302295580) (lf 122059749982270) (lf 16711622837))) (node (node (lf 918813498284261508) (lf 14967054551) (lf 124809335046180) (lf 918813498284261508)) (node (lf 120407194820755) (lf 136904835899593) (lf 693631312589963276) (lf 120407194820755)) (node (lf 11745468587) (lf 3416479) (lf 990888684977258516) (lf 11745468587)) (node (lf 1548449) (lf 2031796) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1204357) (lf 7047159881) (lf 1022431474018287628) (lf 1204357)) (node (lf 10805715087) (lf 122610245001371) (lf 15235514556) (lf 10805715087)) (node (lf 122606352326799) (lf 1958119) (lf 990893082486964236) (lf 122606352326799)) (node (lf 792729753094504590) (lf 3260721) (lf 990893083426488346) (lf 792729753094504590))) (node (node (lf 319495) (lf 121509793849485) (lf 1022435872601735188) (lf 319495)) (node (lf 1728659) (lf 1843297) (lf 1044959922079203408) (lf 1728659)) (node (lf 125906229502117) (lf 1859763) (lf 999887087736193038) (lf 125906229502117)) (node (lf 846777897163571364) (lf 3219847) (lf 999895885439959078) (lf 846777897163571364))) (node (node (lf 9597722763) (lf 16174948557) (lf 1022424878290599968) (lf 9597722763)) (node (lf 3825475609) (lf 128108474179749) (lf 846758103201513484) (lf 3825475609)) (node (lf 7046832169) (lf 3129471) (lf 8559982885914686996500) (lf 7046832169)) (node (lf 172627486793754) (lf 2031644) (lf 122060556337232) (lf 172627486793754))) (node (node (lf 81604190059559036492267526) (lf 135804653068487) (lf 1022431475763118118) (lf 81604190059559036492267526)) (node (lf 837756402512576650) (lf 8855486620552901755048) (lf 999883789067042828) (lf 837756402512576650)) (node (lf 97318390292621) (lf 3293449) (lf 999900282278576148) (lf 97318390292621)) (node (lf 13356277955) (lf 15302606938) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1597587) (lf 14027399365) (lf 1022405085873045518) (lf 1597587)) (node (lf 11879456909) (lf 9224371956382669815962) (lf 1022425980218163268) (lf 11879456909)) (node (lf 999887088878043278) (lf 16175194321) (lf 5903624714399380570126) (lf 999887088878043278)) (node (lf 1369121227842846736) (lf 3227961) (lf 7674638256163890004000) (lf 1369121227842846736))) (node (node (lf 79791760605869320014184452) (lf 121509793800333) (lf 1022413882771505178) (lf 79791760605869320014184452)) (node (lf 10182728842672787832836) (lf 123710025179297) (lf 15235530972) (lf 10182728842672787832836)) (node (lf 10847144904496058220550) (lf 2040055) (lf 122055320649742) (lf 10847144904496058220550)) (node (lf 1515687) (lf 16643227655) (lf 8560118009296671146032) (lf 1515687))) (node (node (lf 10403045515) (lf 14698602707) (lf 138003474546720) (lf 10403045515)) (node (lf 1319065) (lf 57731273252903) (lf 990873291277369356) (lf 1319065)) (node (lf 12416524455) (lf 1148555360443678942) (lf 846764700808249364) (lf 12416524455)) (node (lf 12685058221) (lf 16644292638) (lf 12685058221) (lf 12685058221))) (node (node (lf 1187857) (lf 136903762043081) (lf 1022424879364341808) (lf 1187857)) (node (lf 18143888236565) (lf 2056431) (lf 6789122472035066576908) (lf 18143888236565)) (node (lf 103915460010125) (lf 3162383) (lf 6125039693076896153626) (lf 103915460010125)) (node (lf 8412634141899923931268) (lf 2031844) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 172037) (lf 15638077641) (lf 1022405086275698708) (lf 172037)) (node (lf 7674638256168252850316) (lf 15034196172) (lf 124809469526084) (lf 7674638256168252850316)) (node (lf 2617548835) (lf 132506789224625) (lf 5903651735997144842254) (lf 2617548835)) (node (lf 12550840499) (lf 3350935) (lf 990893083829141536) (lf 12550840499))) (node (node (lf 1384601) (lf 990904631520952460) (lf 1022435873004388378) (lf 1384601)) (node (lf 1302681) (lf 15101305041) (lf 5903597691702104670220) (lf 1302681)) (node (lf 2751782949) (lf 16712016089) (lf 6493947549655459119124) (lf 2751782949)) (node (lf 1515577) (lf 2031749) (lf 999913478834225208) (lf 1515577))) (node (node (lf 9887580933094851559428) (lf 14698569875) (lf 1022418281489170468) (lf 9887580933094851559428)) (node (lf 14563877013) (lf 9076870068535266394278) (lf 6125012663782550487052) (lf 14563877013)) (node (lf 15637749925) (lf 2040049) (lf 990879888884105236) (lf 15637749925)) (node (lf 12685090993) (lf 1966252) (lf 12685090993) (lf 12685090993))) (node (node (lf 5435957263) (lf 9150593986187843141784) (lf 1022424879901212728) (lf 5435957263)) (node (lf 1302559) (lf 2056395) (lf 7969714092754625363980) (lf 1302559)) (node (lf 846771849111306380) (lf 3293461) (lf 720660606935629850) (lf 846771849111306380)) (node (lf 1035945575462789314) (lf 1022401787203895308) (lf 1035945575462789314) (lf 1035945575462789314))))) (node (node (node (node (lf 155659) (lf 7047028805) (lf 124807187365900) (lf 155659)) (node (lf 5436088337) (lf 122610379350171) (lf 124807724630084) (lf 5436088337)) (node (lf 10805829787) (lf 1974511) (lf 7674638245168773726220) (lf 10805829787)) (node (lf 34637770711055) (lf 3211559) (lf 8560009910810986151962) (lf 34637770711055))) (node (node (lf 1351813) (lf 13758980235) (lf 1022424877485293588) (lf 1351813)) (node (lf 12013707411) (lf 14967038111) (lf 1022435876628267088) (lf 12013707411)) (node (lf 1315073083908046852) (lf 2056419) (lf 6493974567954688507918) (lf 1315073083908046852)) (node (lf 103916265447573) (lf 3285391) (lf 122060555943968) (lf 103916265447573))) (node (node (lf 1006739467) (lf 1071978771065159822) (lf 1022413883174158368) (lf 1006739467)) (node (lf 2214797333) (lf 1892579) (lf 6124985642184786214924) (lf 2214797333)) (node (lf 3825541157) (lf 2089211) (lf 7969687075554907602964) (lf 3825541157)) (node (lf 2039993) (lf 16107601948) (lf 120960775290942) (lf 2039993))) (node (node (lf 918828891447050372) (lf 14564384967) (lf 1044959919126413348) (lf 918828891447050372)) (node (lf 120407194820747) (lf 136904835899561) (lf 7674539165976971395084) (lf 120407194820747)) (node (lf 12550758563) (lf 3211529) (lf 999895884231999508) (lf 12550758563)) (node (lf 1515681) (lf 131956429193312) (lf 1515681) (lf 1515681)))) (node (node (node (lf 1204363) (lf 13490512069) (lf 1022435872064864268) (lf 1204363)) (node (lf 11879456911) (lf 9224371956933029675210) (lf 16846127292) (lf 11879456911)) (node (lf 10671579279) (lf 2089199) (lf 999900281741705228) (lf 10671579279)) (node (lf 1071953480082866318) (lf 3309873) (lf 120958896783386) (lf 1071953480082866318))) (node (node (lf 581639) (lf 121510062301381) (lf 124809334915092) (lf 581639)) (node (lf 12013756563) (lf 53332287299617) (lf 124809335472216) (lf 12013756563)) (node (lf 8412490009117514285188) (lf 1126035161941164210) (lf 999890386271125518) (lf 8412490009117514285188)) (node (lf 846777897163571348) (lf 3416479) (lf 8560081975002093977638) (lf 846777897163571348))) (node (node (lf 10403029131) (lf 14027432081) (lf 1022431475360464928) (lf 10403029131)) (node (lf 5972959257) (lf 127558718603460) (lf 666609714825691148) (lf 5972959257)) (node (lf 7046897705) (lf 25636626494) (lf 6125039689778361270292) (lf 7046897705)) (node (lf 1126003273486450858) (lf 125359358738460) (lf 122060556402776) (lf 1126003273486450858))) (node (node (lf 9961376916589078724614) (lf 14967038151) (lf 124809335062566) (lf 9961376916589078724614)) (node (lf 981886983952621714) (lf 9150634525732254580904) (lf 8559982881516640485388) (lf 981886983952621714)) (node (lf 103915728511141) (lf 3326217) (lf 120958896734228) (lf 103915728511141)) (node (lf 14161584323) (lf 16107913306) (lf 14161584323) (lf 14161584323)))) (node (node (node (lf 1597603) (lf 14564270277) (lf 1022424877082640398) (lf 1597603)) (node (lf 14026940557) (lf 123160135155916) (lf 1022431477776384068) (lf 14026940557)) (node (lf 10625473221738958618640) (lf 16175194289) (lf 6124985643284297842702) (lf 10625473221738958618640)) (node (lf 167129056083984) (lf 3277113) (lf 990888685782564896) (lf 167129056083984))) (node (node (lf 1253521) (lf 990906280989769924) (lf 124807187480602) (lf 1253521)) (node (lf 83572884127876) (lf 15101321377) (lf 16846143708) (lf 83572884127876)) (node (lf 10847144907794660253702) (lf 2089207) (lf 999913476015652878) (lf 10847144907794660253702)) (node (lf 2023609) (lf 136351119163399) (lf 122057602351152) (lf 2023609))) (node (node (lf 11476787339) (lf 14430134467) (lf 124809469231136) (lf 11476787339)) (node (lf 1515673) (lf 135805324288199) (lf 999880490532110348) (lf 1515673)) (node (lf 15637749927) (lf 2089209) (lf 720657308400746516) (lf 15637749927)) (node (lf 103916332548268) (lf 15302295724) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 1140973581) (lf 1117015867454570696) (lf 1022435874480783408) (lf 1140973581)) (node (lf 18143888236557) (lf 1958059) (lf 846764700271378444) (lf 18143888236557)) (node (lf 846773498580123812) (lf 3293455) (lf 6493974574551758274586) (lf 846773498580123812)) (node (lf 1026930679425286276) (lf 2031856) (lf 1026930679425286276) (lf 1026930679425286276)))) (node (node (node (lf 303109) (lf 15638143177) (lf 1022407285298987028) (lf 303109)) (node (lf 1204243) (lf 14967070935) (lf 1044959921273897028) (lf 1204243)) (node (lf 11208532131) (lf 1085498367650955440) (lf 6125012664882062114830) (lf 11208532131)) (node (lf 1532083) (lf 3244369) (lf 999900283083882528) (lf 1532083))) (node (node (lf 1646745) (lf 14966988943) (lf 124809334964250) (lf 1646745)) (node (lf 1761433) (lf 123709890896033) (lf 6124958620587021942796) (lf 1761433)) (node (lf 3288670247) (lf 16712016057) (lf 6789095454835348815892) (lf 3288670247)) (node (lf 171527639466008) (lf 139654620758023) (lf 999917876880801848) (lf 171527639466008))) (node (node (lf 1206980094371930116) (lf 981902380672499858) (lf 1022424878559035428) (lf 1206980094371930116)) (node (lf 14563942553) (lf 132506789404901) (lf 6493947545257412608012) (lf 14563942553)) (node (lf 12416589993) (lf 2040033) (lf 999887088138846228) (lf 12416589993)) (node (lf 12685090977) (lf 16644866220) (lf 12685090977) (lf 12685090977))) (node (node (lf 2214731789) (lf 1117015867454455960) (lf 1022431476971077688) (lf 2214731789)) (node (lf 18144022454287) (lf 2056363) (lf 990879888347234316) (lf 18144022454287)) (node (lf 1433647) (lf 3211553) (lf 7674566195271317061658) (lf 1433647)) (node (lf 1646665) (lf 1022405085738827788) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 286739) (lf 5973352521) (lf 1022424876948422668) (lf 286739)) (node (lf 5436219409) (lf 121510733439131) (lf 124808529936464) (lf 5436219409)) (node (lf 10805829775) (lf 16175194287) (lf 990888684440387596) (lf 10805829775)) (node (lf 97318524477583) (lf 3178801) (lf 747682204699901978) (lf 97318524477583))) (node (node (lf 1613957) (lf 1794251) (lf 1022425976996937748) (lf 1613957)) (node (lf 14161191059) (lf 17114587295) (lf 124809335406672) (lf 14161191059)) (node (lf 125906229436579) (lf 2056403) (lf 7674566188674247294990) (lf 125906229436579)) (node (lf 101716973625493) (lf 3252619) (lf 8560118002699601379364) (lf 101716973625493))) (node (node (lf 1812045835) (lf 1513262256791027728) (lf 1022418281220735008) (lf 1812045835)) (node (lf 3825410069) (lf 1859779) (lf 6493920523659648335884) (lf 3825410069)) (node (lf 7046766629) (lf 2056411) (lf 990876590349172756) (lf 7046766629)) (node (lf 16711622825) (lf 15033171996) (lf 122060286918718) (lf 16711622825))) (node (node (lf 918828891648401540) (lf 122609976631495) (lf 1022424878693253158) (lf 918828891648401540)) (node (lf 120409073868947) (lf 9150666052579048063176) (lf 7969687071156861091852) (lf 120409073868947)) (node (lf 12550758539) (lf 3227913) (lf 7969822183543728963604) (lf 12550758539)) (node (lf 1450145) (lf 16107651130) (lf 1450145) (lf 1450145)))) (node (node (node (lf 1335435) (lf 14564270279) (lf 124809334849548) (lf 1335435)) (node (lf 14026940559) (lf 9224371956933029675162) (lf 127558584074344) (lf 14026940559)) (node (lf 14966579355) (lf 17114718383) (lf 120955674804236) (lf 14966579355)) (node (lf 1071953480082833550) (lf 3326257) (lf 122056125956122) (lf 1071953480082833550))) (node (node (lf 335889) (lf 114912724033677) (lf 138003474448404) (lf 335889)) (node (lf 14161240211) (lf 15101321437) (lf 124809469689944) (lf 14161240211)) (node (lf 8412526037914533249156) (lf 16712130791) (lf 7674638246268285353998) (lf 8412526037914533249156)) (node (lf 828761849185206420) (lf 3408255) (lf 8560118003799113007142) (lf 828761849185206420))) (node (node (lf 11476770955) (lf 132505178579089) (lf 1022435873407041568) (lf 11476770955)) (node (lf 5973155865) (lf 127558718603428) (lf 7674512144379207122956) (lf 5973155865)) (node (lf 11342766245) (lf 17114783967) (lf 6493974571253223391252) (lf 11342766245)) (node (lf 1126002723126591642) (lf 16644866076) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 96217938927759) (lf 16577716439) (lf 1044959919260631078) (lf 96217938927759)) (node (lf 981886983952621706) (lf 9150666052579047833768) (lf 6125039685380314759180) (lf 981886983952621706)) (node (lf 97318390243469) (lf 3195149) (lf 120956211675156) (lf 97318390243469)) (node (lf 1613893) (lf 16644784218) (lf 1613893) (lf 1613893)))) (node (node (node (lf 873787397950750852) (lf 15638012101) (lf 1022431474152505358) (lf 873787397950750852)) (node (lf 14027071633) (lf 15034196186) (lf 1022435875822960708) (lf 14027071633)) (node (lf 10625756950164750401552) (lf 16175145169) (lf 666610814337318926) (lf 10625756950164750401552)) (node (lf 132503030833297) (lf 3309881) (lf 999895885037305888) (lf 132503030833297))) (node (node (lf 1384593) (lf 936861435992506508) (lf 1022424877887946778) (lf 1384593)) (node (lf 98966046916740) (lf 123709890961617) (lf 127558584336488) (lf 98966046916740)) (node (lf 15503515811) (lf 2023655) (lf 999917874062229518) (lf 15503515811)) (node (lf 2023591) (lf 1474693) (lf 999913478297354288) (lf 2023591))) (node (node (lf 11476885643) (lf 14430134419) (lf 1044959918857977888) (lf 11476885643)) (node (lf 1777817) (lf 128108608413863) (lf 8559955859918876213260) (lf 1777817)) (node (lf 11879653541) (lf 2089201) (lf 7674566191972782178324) (lf 11879653541)) (node (lf 69823216705583) (lf 14631141466) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 2214731791) (lf 1008925627905540248) (lf 124809335144496) (lf 2214731791)) (node (lf 15944730714125) (lf 1859787) (lf 720652910354235404) (lf 15944730714125)) (node (lf 792728653582860428) (lf 3195157) (lf 6789122479731647971354) (lf 792728653582860428)) (node (lf 1026932878448541828) (lf 17047617662) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 565253) (lf 1679563) (lf 1022408384810631188) (lf 565253)) (node (lf 1812111379) (lf 122610245099679) (lf 1022431477910601798) (lf 1812111379)) (node (lf 11476967587) (lf 2056439) (lf 693632412101591054) (lf 11476967587)) (node (lf 1466515) (lf 3342673) (lf 120958896832544) (lf 1466515))) (node (node (lf 1646761) (lf 14966907023) (lf 138003474497562) (lf 1646761)) (node (lf 1302675) (lf 15101304993) (lf 6493893502061884063756) (lf 1302675)) (node (lf 3825541159) (lf 16711884985) (lf 846761402273316884) (lf 3825541159)) (node (lf 171527639466008) (lf 16107536412) (lf 14899970236) (lf 171527639466008))) (node (node (lf 112709673787531) (lf 14564384979) (lf 1022431475628900388) (lf 112709673787531)) (node (lf 14564139161) (lf 136904835916005) (lf 6789095450437302304780) (lf 14564139161)) (node (lf 15637815465) (lf 1974497) (lf 8560009907512451268628) (lf 15637815465)) (node (lf 1548473) (lf 14631207002) (lf 1548473) (lf 1548473))) (node (node (lf 3288473613) (lf 2834523) (lf 1022435875017654328) (lf 3288473613)) (node (lf 34636831121435) (lf 1663147) (lf 999887087601975308) (lf 34636831121435)) (node (lf 34637904994343) (lf 3244321) (lf 7969714100451206758426) (lf 34637904994343)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071))))))
set_option maxRecDepth 524288 in
private def p11204 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37a31ac09500cd18ce0a680cf06cd178e04980ae82bf025411885e280d704b400a85e480b3057c035405780b2015c180425b860a17520c7c25b01ce005a0c5c18f05ea062a0fac2c7058600f40fa40af809a173a056c0af01590116022863284c30614130463380ea016a005c00b01b608640204631871a091a159c10902310a16142829484c30b4c09a40dd841e037413082b304ed18be14282968c5b03dc30b462b842e07d2166c21103f504be166812e8c5308cc031406d808a01d4036437d86fa045a313c04b0112018a1ccc0a3073117b601685ec8c47002402040a5814a008a2f3c10f0c45174e1b785e68577086c15d85d28c4b058417642d186160b42027c04f00a20c02311c2630ae1179610b85e48ae3035c2b846218112173a30fc09f0165187600a81f90271186e09f81bc84d3035c13180c2815709a405580c2875b05140de439981b6008a04cc039073101ae04c83ac80930124035417585f20b0c164817b00c600dc049812f02e9184602985da887710ec156843882f70be40bd44ab855a11fa22cc077082d05ee0bd85e102f10ebe0e181588407184424e820309550c6622c83af08c90b9e18c82e68c330334062842a886b02240258070880b10d407a84048c2f011c02d45e185860b242f04615835a184e06880a10045122615d80e4890f121c156848888b3051c0a084588c23082410284948847108c07984348c1f01f4042840a8bcf0ddc2f3460d846607da2fdc40501f2108a0d3c1a702b112be25582ad096112a610785fa88ab115425482ad095d182e21582ad0851182622580f3086d181e22680f3087118161b9806a82b30b0c1648158832b020c0ca460388a2180625382ad095917fe16182c902b604ba2fec2c3058e07d22fdc2c5058e09840fd422d845a084c0f943cf85860f3a2f7c40f01f210b2072c0950bdd038e07280e30bb505660ac812e8bf30b0c162803d00760baa186c30d054e0a4a0e6c2cd0399025e0f581f48123025c04845f781a6030a1d4c367075104de09b8016825704ac0e981aa8beb02bc12e42df85be0d0a1bdc345066a17a2172c23504760b3404a82e505c60102188c1850261058e02580890b9e018c038821f0622058a115c22b06010d8e05981bd06c60dea1cec085073a091a2f9c17d00e117c607c80b28bdf08c412845ed84020d9a2f5c1990bbd08a61148300815b02b419645e983320cb2090c121025d179e059800500b506d60518022836306d40d8832c8bcb0b2c0fa45e3809a018a1b6c36d06f517860ab812e8bbf0ccc0dc45dd80f201dc2c945d9809201b22bcc08500f614922bac20709550e7e106839e82df05bc096434d869206741a6457381b602e22b8c0a9018515be0cc81ac8a9f06640e181aa82c7058c180426784ce090a167c12b059d0246048823683b300dc01d811881c30764070451b83be0d0a1d2c04f0b9d066e0e8819a83e307c4166438382c20baa1b5c36b0706064a1d1c0a901d50e860af82ea832b0dac1c18194873f07ac0fd405d803201721cdc2c30a35096e1a3825a824b0074092405b8032016a035c02900d501b6014806c826700ac0994131805604c209ac02b026902ce00d80b287170e941c5438d87360e7a1c1c3a307190db61d1838280670db4019436b86d600ca1b2c36500650bbe12583a080c3024c03042e98586177214fc347053d029e1a380a683370d240cd42db829e176216cc16105dd0a4e1a282e8825b00940964291868e0a4a05ac34705210196010806480c700840314023804602d205bc023016d019e01080668173008c05c42cf85860b3a168c2c505b5095e16282d8825f009409741f3804e07ca0fbc02703ed07d601381f484ab0b0c1684167850a03b20b2c2f902ce0594196825504ae005a28dc2c905f204bc0bb450f8a1e15bc07c85a089d303cc07c84e887430c1410f8244817b0ccc0dc83a1017a071c02045118ae203e428845138a3612ec07b851287570ccc1d5454d81ee10c227ac5750a9e03dc27844ef8ae613bc07b854c89c3138427a80f70af1138607980f909c111be0118025074f06641d343af827611ba02ec033075e01721d5c1c503710e9e0e281ae86cf0e9c1b3803286ef0eac1bb43af86de0d921d4c37f022d0dd61c683a306e906fe0c981bf07260e221b9c3a906e50dbe1d5836e832f0d1c14b40ef832e010206fc0df008103b6077800d01d90c1e183818c874306e405480d501850e5e04c8040851f0a3c0194393874e0e4a1b1c3a3072d0d2e05d804084ff09fc1a54227844e177a13fc3af06c60e8413f4279807200f408c427584ea00f413c41cf8692073a2efc305060117760aa814f059d089616282c9027108861128221002d176e16382c9002d0a7e129829f05250da60df8033072a0a3e1d28368833f067c055832c839b00940a7811d025d0186010817100c1029e129828e814b029c052832c8337066c0e645d9823a04b22ebc12302d1175610f830084d705240de426784d6099c19645d3862e09422e8c1730b9d0bbe10d833d062e0bba2e7c02100c10e061d58380875b086c02040b7814202da1ccc03504ed0d4e07180e5002d096e12d8292859b0b0c166434d86720cb2146c1c90359072e1a38253053a089c14640e181c20d340e583af075a0e6212dc25904b6005a174c33506a50b9e173803f05d1) (ReplayFast.packedGroup 6 0x4941fe80810262037c06380c9088e023422740df81be110407784430056115c0a3801d004e0d941b786110c5a10c2098c12501be009c17882f9063a05dc30883fd0a9a0efa092c6270466114206fc0df011e0c8416d8343024a05b4224412585e20c741fa40df82b2068c22440698006023c001806905e20bdc06f411585860b1c0fb84a704660114205409d85860b1418d83a080f7000c17882f700f6027411680df8162090a06ec2a3052d02c6161809680f702c4001810900f502c605880028167078c24540b185860b1c30684b2813f0b0c163821303e5027632a85fc804302a4010408f842617f203dc5fd056a09e2038c2c3058e18aa02cc5fd007a008a001c0030c261092024c1d30b9d00a617b83a2804b060c1c3400984620a6a003c03b0369000e24d8025000e000c00486090c5e1262012c499055e126a004c009057e1262004c02500120c84195804903b200a40dc404989220094239800908f6031c190832b01f606e41358059020e0e4421b841506e601e40c1804880b300a408281d880530bc417c82250ca6034c0c64025800e000c012840701f2037a012c1e7000e000c06e8608800f002423d80b10292051423985e108b9000e02c8495001211ec063801b011e01ec1bc80710006105401483650702009422e80b3000e0492010c2c9058e0084323402580b21254038801b011e002423d80c700061054014836506de01ec1bc82c9058e0094059809d000a027c00b8437009a016c203400380f60de4004847b018e000c22e80250c22187c21b400380f60de402c849500e2023c004847b018e006c0598003000e0d941c0812481bf079c225407b80b201ec06f40ef82a2061c11240df8036016424a808f001211ec063828f000600241b1847a811f07f410381ff04ca125a02cc0590896078c242405980b201dc0774059801211ec0638115001211ec058805908ba1784239814906fe0e4c06381bc80b30dfc1c980c7075900261628059011e11cc0f2844b018a0024098837f01be0b6424e41318106045608a8491020203be24d823d0829037e0478473029607942258083018a0b9c00d820106cd0026004805901f2101c0af849881bb037c2424009886e027c004837701ba112c304866280b3006c02c81b308ce01ec047847303ca112c0628491027a00ac0bf836a81bb0774242408f83b6121203dc49500e3021c03d808108e610542038665090901660fe8058801306cc004405985860b1424a82070406125c1a086248013119c24d8491070a0b0c162800900620314064844b092e037408482690926003402c849d06820874312405984c20b4c20a8135011617ca004c491070a006c0778009093a016408d845d02b2068c2424059862204cc20a82d3047e124a004c08f09220354015838502c204ec22e811b062204c420a817d02fe044403884730012012c311840703fa01641b2413b82c20b0c1648025075e010427e81fd092a0d940408087080e05bc23940ef827a050423982050939023e06a82c3058a00e4047813b027a050422e8473093a03bc1c1408f80e600e4248802b070a0b0c16283650402127431283af0682117424b811b040e0c4424a808f08290b9e01581b308cd081616182c5067a0b9a02cc08100b21252100c1fd040a0804132c26509251786195816d035a1782332c04b00c1198e06280b28cc303e41ff45758aea082c10484a48aeb15d4258422d85860b1c1164205840a082c24b454d8a9a106607c80f50831197e0aa81388a9b153420d465d8656185232dc15d037108be1908317068507ce11781f281df0b0c164802502ae03bc0964265858a0b1c13281fa831b063408c465983a604b232bc2c3058a00e401b82ea82db0b0c164816d02ae04b20c6c2f105f2041c0c6465585ee0b0c1638213047308e40fb461181521842329c08b031913f610d865083d7087c11781eb048506fe0a481be81fb03f42994291868e13f414842bb812a0aea328c2c505860bb2327c15b0259193602780608c9706740e081d10355191e02680168c770d1c31d40d18332070409386150c26074c068834a82a7053c0a94353843e191a14fc11f02d1088e1118353053d178e1118290874708dc14d42158482083e10781fa80a7014c1d1417186660d0a068c0d10371037e0b885e2811b0854013808d01bd192610f824b0469144628885a48c8308341cf86408c8f092c1204303860a090a16ec30305b9094e17e818c814f094c14880a704460a6a322c05701e1095e19b82568253015c0754127833207040dc40d1824e06ba050c0d10141049e09481270271176e182824b0639039e07480e70bb5190e151829285bb0b7418e4637849618da320c24b0c7f087c11b41658672059231ec04f00c913f617b832c84af0c2c12b434b82ba06ba089c0f709f901be089806f069518ee129832c8b1703cc2c54639861e0a4a31bc21f047118ce02780628c6318c401945898b2a158c0798588815f025405742e985d204e20a9c03b02a6008c0d740c3809a0192050c0a101850d8e063836282cb0d240b24621841618ca130c14104c11816063861e8be303142f845eb828a04920e1c1c30bd505be0ab816e8bbb01ec2ee4579810e15e21c3c079032618141c3420d8096188204bc20d012d0b6e10a85fc82bb009416d412b8332070409540df82ba)) (q (ReplayFast.packedGroup 6 0x852066c0cd016d0636079843e828715b42cf80f30b1901b62ec806d09b101d60a1807482cb063407a80f3099105860b08543034e15f20b0c161034e03d4267416182ca155a02ec05d09e9050e041816080f3050c03c4045833a01120d8c607085106960d28594831f0d2c0934187830e06c42a5405d831e017407a84c6836303e427641a781e603e4272415982b214620d2c50701f2158a0d1c2f70469027e08e809e833b13a42a380f509a5063e02e853a831b137c07c853c830f03cc07a84d681d715341fe841907f203cc1fd40ad895204ea031c23500c5015e1a280ad00ae191415180ea82db157c28080f70b09059607b84f882b303e4261412f833206ba090c12f0242056203bc165010601da0b2c077010e01fc27c41438106059203cc165010e01e209ec14b0286052409e85a682b30b24196413d839a04f2042c2ad0b7102060a6815880630324018407780ee01f4042850480ef13c4040859280eb01dc292807509e105ae055837a82cb17742bc852e80ef01f403b84be80b30164128407980f2149a0b0c07900fe12ea0acc20b06d105460bf81830a29051e06b827a82830aac1a38297096904fe17b8236827b04fc0a0814b027a16ba0a0c13f0b5205042d9413f827e05340a485ac81cf0674073403389c200ca066c2c5066e17a2064c0c9019a033c2a8414585e60bec121413b85ee0bc41214137833e17da09ac5410af603e4271413381ee03d42aa41318616090a092c155008100fe01f803b04ed045e09283dd022e075408dc6130235045e1ee811707a904961ee83d503860574325411b838605741d34117838605742a7411582b605840d7411386720cdc1cf410785c20b3a078c04d01d503be0e081e880b7016c11140e780b60592037c05b00dd038e02d813681bf016c0c740d980b6038a06ac05b05c9034e02d839a817b016c05e40b980b6088200bc05b002d010602d804081630d241a380ec813f0c3c1848138813b016c10c8396812f086c04f408f81a60aca045c1990c2900ae08d802a80f7035405581b0807b006401e4071838e177a034c05b01ce18ea009c011002603c202ec0f901e6137202dc3bb08de0eda02cc21f0475011e2ac84fb01ee15fa022c55b02261602019c4cb0aa603d429f40318196159a017c339033218ea015c5eb06da1812013c16b0749007614d85e3052d001610d809c8007000c16d800305860b1c315806905860b2402380050056009c258801d0296051c23a816f006600c2013c00300b20b0c163860d000a009c0a0802b008e000c02c822d00d2011423582ad005d01160d98046806717ec0b68661083900c61d783ce805f00c401781b3083e100407c8032804f0014023802702b2068c24740338ba60df2015c005008e069c013c1b306310076258814708c100163098005011e128400e80690006016411684a5010a12c416182c70c3210ac00d85ed06fe07dc1198033081900760018059045a011c03481df090d00160018059045a01a402e8069004e011c0018059045a15d4047802b019a0b0c163801d00360d941b7837703ee000c02c822d00d20ab4119840b01f2016c00285f0803b01a401382ad008e000c02c822d0aea023c01580cd03760b0c163860b0c1a036405c801d081600f61b2836f00e1009e02c8003045a15d4023808f004d00ce03480f9022d009e0158069019a06ec001822d004e0b0c16385fd03ee00f4119860f003a0d94019836f071a091c2058071017210e407c8045016101c607a8616803b006c00e801900f60fe2015c1b300550176039808b0c1e012c31440478006016402e804700d2037c116857505860b1c0fb809704661024206840b005a0ab4042861307f2006c318405d80e2052c0a6814708e2017422d4071890605240a2847908ca017630985e0808f011c03483210686037c0018059045a15d4038806900fa006400182c300ba03d404b822d0bfa00f405c8631005a184c21340b9885206d421c405d80ba01a2038c04700d201f400c83210686037c0018059045a15d407c805d87660ea2023c06901be000c02c822d0aea0b0c25780710c16011c23f805d012e128202ec14d00d203e403e802d00b9011e034800300b208b425780710c1603e403e801901be009c156847d029a011c047849f0bda0dc408a80b18c22105a047c0b10005011e03480f900060164116807d0876011c058849e808f011c00c85ed06e2016a038c06900fa006406f800300b208b416185fd012e00f40da843b008e03d402d837100e217b425082ad093d01c6038814d09550166001808f00b1027e16182c50ca208bc175407b87fe069c201405980060b0c163805905ee08e2038c14d028e11f40d3845e80b301a4001809f00b20214253405980e212dc161800300b2025c251802d085a006c256809f094e01a430c80710aea18041ce85ed0c42050424081b308d9018621e80f30859016607780b900b206942454059820e01c4001809f05e20cac16182c900c20c740b7805903550186038807a80b301840068058820f02e4077c1f5000500ae016802b08d1037e06680cb08fd022e042845880f70c841a183f480d3000c034807b03ea022c17882f70586041c08c82c1056a025c120407b80f601a2046c35b05d501c6038800280d301a400182c3058e104c315808f0c26115c22682090836) (ReplayFast.packedGroup 6 0x184c07a400f8002077c10580a103a60c8419582c3031d00060f1861300020a9c0124001804a0004150829680030d840f0822100020064012800f03be08341058199035e176c182864903d61792007c20d0186019c0328635001e0d840398035006e00e410581df060e08242c480c1033207fc13d81af043a05ec09681bf05ba04e40534025800200941a2804306a21752021c025044200641058067006a05aa012c001004a0a5c1b0820b068e084a012c36100020094021818d04b5010e105801903a202a407840258442006410683610186019c032863500a20094154826d0605009601a80ab01690066021802501ba0d840ef81e10416010c0238299004a0004088809b04b60c7c05d8019024d011e0238043004a00040f0828305020d1c07d820b00ba06e403b811102ca05242f481b70192034c0df80cb00d9011e3178043814600961058025008604a41b04043804a065c1ab80250002010c12d82988087082c0128001050217a41378146804b000410581d1008a03b414481df03c200941bd8360804b0114103802501da0a2c05881b900ee014c0d2850f02a2060c0df40258bce00c2000c20b04420bf417a80010c9a02541d2863d007200dc01281a10352010c11981bb04aa0cb41a780cd06c20bb40e64043804a088400083a5006a0bd417e863d012a083417f823500ae0292012c2210002082c01282f505fa19340e881df033208340c9832302250096110800105ea0bf431e8095009e0bfc1058235004a0d841a785e9024e067c0f68123002d009617e82f500021934110809505fe18f411a804f039a077c012811f0596069a012c12f041500060f086130262015406e80550182077c02a822104160744098862f0332044410581af023e01740b2814903fe0d8409980fb05ea01d4000807d008e00940c581b7032500960a481690086009428982ad02c20c5c0b6808107720ed40eb83bc8263184c02a80a3821e011202ac2f505fa082c0e8822100aa19341068095074a18f401a8167034206a405181c9037608cc1968255069e00dc01c82ff06c2073417682d50261072617e81c9042e0d3c052421785fe0bd417e82670551072617f82fd042e02d20c9c2fd03760cb20b3c22100aa0e9401a82f505fa0834326820b03a201ec055811385fe0bd417e81990bd206dc0d7818b0391015e089824280ab184c10581d100aa015c105812983760dea02bc2f5008a0d3c02b40558c26082c0e8812902ce0bd411083610266077c0f0816500ba05241118055019205fc112819307120e4c30d803104c601f2112c23d00ed088e094829704160744094816703c201d402e81df02ca05241b082f505fa0a042f4826f00fa00c40db826b01a60e541c58192825304d417a82fd04160744094422183a6082a10bc3230149084e017814683770a0414b40af800607bc06180af0345051e11382a880fb01f40a340f38bf6112205ec5ef08a1029e05e80a702fe060c07985228147028c078418788421114079843281eb0a5c030404781ea011a0b6c18702d901b6289806d030206ea080c2d70cbd03e618980948037084c2b54019849618fc08085da8003006c00c8001099a12e401284c68193032427740f581f2134407a854481f303e407984e68193032426280f50a71032607c80f309b500c601880c9042d087606480c6842f1664063c0c70196156210ac4050891084e2ce80f90a19009e04980270455082e1f1835b07c107c617181f08413166c2c58568840f15a42cd80f90a15005600a81fa840b0d7c0fcc35d07e9038e19b825705a207e407142018c260e9a009c0130be907f610081fd07e908061af81fe83fb0d740ff411b838a07f408d41ff861a07fa0dec2ef0c8206f20ffc3f106b60d841ec81c507ca07f60e9808a83eb0cbc16f416582ca07d20aec15d025d0186030845083ef108c22441358c260112099c135026613dc07984cc81b30ca419080d883eb154427980f70aed05660ac859683e7086406bc0d704ed036619580d9052106160c181850b55073e0e781d4827f000c0f7813e83b70c841a14125866617a2080c217024903f608080ff01f904062c781010a41073617a831c812b025431a83a5045104a605481288103033c04041cb8382022a0e4c301009e0a7a0bdc5c50b820ab42d0417582ea01340bd41c78b4a172c15685cc83730c4c180409b849e026a0d9c43f08a603d420841598aca03e4284415182b214a2041c0830aba13fc07b858281a7034c0a8817f030612f20a8c1b30981034e05380f7017b02f40bf81830a3902f628f81810b0d029e0a885610302145a041c0830a9203d426a408381f203cc275407d843a086418e4069810601f4284405b838e016c0dc82f906560cc403481ce80b7071c0e581c7053a07240e9829b037207840e382c9058e029c02d802104e60be419580d302ee00dc0a780bc83930a6c13181d5039206e40e3832b05860b241638273014e016c1cc81af02ba04b401b80bc838f06e414b8263096506e61aa835b0372097c1a641b987ee0f241f380e101820f420c4c0a7052d03160bb81d480630314018405580aa0622056c0ad037106f61828352813f053c04f403d80fa00f20c6c42f031a114a0ddc375032106e617b82f1048906ce0c08502831306242eb41a782e6174401b812c833b0b1c16282f705e2))) (q (q (ReplayFast.packedGroup 6 0x760768009840a0074004803b052e16942c880ff0b91002600e83470076184c004805080330a5c0c64003805a08140014009801200ec00c8055008900ee01683d2803700ec00d81bf02b1001e003820a801706f400540038006002a013c027001500ce31b800a805b0d6c00540298496002a010c02d0306012c295400b80160fdc1aa83f4801709fc005803d003e0f82005c03d001607e41f083d1000e06640e0802906aa00fc05081af00420f22014c3e707ee0384028400b8416002c01483db0256046c1b04021813e00ca00ec1e30b7e062400e83270646008202ac01d064e03ec00c81890142020a019c0330525014e09381c10116184c0e9815c80a30f241ad83ca809f07d4174404b8a6a0ab429b40498096012201ac0350b2d0136179825280970614296817f0a6101262d885b5030214ca023c10d00a5010e0ad82cb00d500ce00081cb041500b601985a2805700b42ce400783a200ac0508006807f0cd4093403d87ae0fac1ef83ef020e0fb201dc0690b2e01fc27f4035810a16da016c02d0b7500ce2e382ad0b8500be028827c802b084408082d7002900b615685bc8057039c0cd40298c860a8c31c833506120342007c1c3023a0802001c003001d009e00180f8804b000c0924023800617a2010c003026d007e001802e8033000c0b1400d8006067a005c2ab03f9002600480fd0b06040c295400981fa168a003c1c10add001606780c68007000c16183f28007000c002848a800700140038003057a002410c835b01ca079c17c81790031001e00181e700160cec003400b838a00240ed800306ba0d6c32b85f90232002c25940098006071415f81db06b6002414b400b858a0b1c08582a5059a04ea004c657000617e408c810901b1001e178831d001500160f18003801a07141958007004606ac002802101b6055c04e82c3059205bc00f833b001206d400181ef04060bdc11d8451096e1204207843d019605341d8803c804702dc010401f800a008400f81c5001a001c06d832b05860b242b981ab02de055c04e80288043071400685e1065606bc015401f800a0ae415884b2801b001c0f4833f0009002e00483c8800f0784002800d004207cc003800303de080c00582c5058e0014006820f003e11442518477096e00b40a5833f0902032c0ca402180120d641e4400b800a002c006c27100b5002e01080050ae6036c011800d0572026401f800b0536012409f402183c2001419d8021056e016c012803f004d00960028021056e08640e282f9065606bc1ad848902ee073c0ea862f004a0a5a010c1e10042001c1958027029e01c2013c00303de0c84194832505860b2432c8120804307140038009065606bc178831d0789001e19d8005804200140e281db06ba002400381b50076025c01a4007804207140ed8005000e009a010c1c500420cac0d6802b80120b0c1e14027800a009c02384548043009c00281c503b60d7400181ef0056180c04b822f043600dc0108058805718bc14d829708aa08c4027402786ba002416183cc800b00240e281db000a009c04b815502b6120421e846308da184c015842c804f00141ae80090069001630981c503b600241958005035a17fc0214005838a076c17c8033012e0014013815b02ee07140ed832b022a0be419581ce80670d7400181ef05ee0e8c0e281db05860b240198009038a010e19581af078100d630183c680330b0c08b400980320cfc004865d041500260f18019009a012c021804b006a0d74004848a80a3016c13b404d806a012c07981f702be122a025c01906ba00d410c805b01ad010e1cc8214806b184c021803506ba000c0f782f7009602f411b80d90531010e1ae80430097082c00c832b05860b24025804d067e06b40d381ae80970064105832106560b0c0fb833f035e05cc32d403580320d7401a805b01e600840fb40358032067400c835d000607bc195833f008600d402d81f7035a18bc0d18175015d010e00181ef05ee02f40758237050900d600c835d000607bc17b8035009a010c01a804786ba18ba01ac1b103ee006419f800303de00d4101832b015a10d4044804b0cca05f42e88187035e021c09e8191071e0e3412440438132018a01ac33b003100ce0b9864e800f001c04b40198c260062013c231057500660138019008e076c0828042803300cc01a835d000607bc19082f706520cac148804703b6082c08a8097046e0a5400c404783ca009a01ac02706ba00d431780b2806b0d7401980350536006201ac35d004e000c0f782f70122023a019c02706560b0c164803503b6082c08a81af006606b2021c35d05860b1413c81d9011900d60ee828d0415009e01a84b3008603cc1908035004e011c1ae82970a36013e17c832b058a001416c8097022a056c01280c4808f010c1ae8029800607bc01440438042009a01ac035017a0084030403586ba18bc013c1f701d60cac16182c9004e076c1058115035e00ce0b9812c804f077c0fb402585ee0b2416380e901bd006621e840f01ee10b2007c001004a009c00780010066043c30980190285009e019810f0002009a019c001004a0004105861300f615ba013c6130065006618a8018804b0d1c14b848c8033024c0138632801f0004077820a8003078c00780c1001e082c0e88001053a03b400c400f8002003c150810f0033) (ReplayFast.packedGroup 3 0x2e40178171009e010c03780d5050e004a008c14103f9000601080c103fa0aac10581e3000202ec05f810f002200541a38297036500560128015050204d200ac025043e097419980188023082c0cc80c103fa0aac000810f017e044405d8333075600840f081e30442005c10f80110b9e00e401b824d002a0094015801983da0a5c06a8052802b01340a280150c3a038c0fd4011855600440158613003100ae12e8024802f0ccc0cc8347004a014c0a9800f04b207c400b805f0081008601683e8800b00ac0028221037e008410680510c26043404140058c260012003c0fb000d00fe0e8820a807b002402880f10a21)) (q (ReplayFast.packedGroup 2 0x40a081e3000203040fe82ab001e09d400281c7004208840138032800b077c06081fd0556003c13a8001004207840f182210022083411880790009004601481e103be078c03b8005800a00d2007c001004203040fe82ab041600440128199017e02ec19983ab007e077c0f182210402014c0a9800f03e2) (q (ReplayFast.packedGroup 1 0x7840ef822100160024061820b003a007c00486130ae2011c0db80310092006a002c03b000e082c0f1801d001202c4011800d0c260a1c01e400183fa) (ReplayFast.packedGroup 0 0x510416072c0f180030002001419b803b000e078c00e820b003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11204 : (runProg 5 (evenMask 217) (s11204,get4 s11204 0) p11204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h75 h78 h91 h95 h96 h103 h106 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u58 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u55 := (R u54 (R u53 Z2721 53) 54)
  have u37 := (R u54 (R u53 Z2724 53) 54)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u62 (R u54 (R u53 Z2755 53) 54) 62)
  have u50 := (R u62 (R u54 (R u53 Z2758 53) 54) 62)
  have u38 := (R u62 (R u54 (R u53 Z2761 53) 54) 62)
  have u22 := (R u62 (R u54 (R u53 Z2762 53) 54) 62)
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have good : Claims4 f s11204 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u4 Z1828 4),Z5978,(R u1 Z4 1)⟩,⟨(R u4 Z347 4),Z2322,(R Z6518 u46 46),(R u4 Z347 4)⟩,⟨Z713,(R (R u117 Z2752 117) u118 118),Z6791,Z713⟩,⟨Z1135,Z3489,(R Z7303 u46 46),Z1135⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u117 Z1903 117),Z6122,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u75 (R u65 Z415 65) 75),(R u103 Z2442 103),Z6634,(R u75 (R u65 Z415 65) 75)⟩,⟨(R u65 Z845 65),(R u121 Z2936 121),(R Z6929 u47 47),(R u65 Z845 65)⟩,⟨Z1320,Z3735,(R (R Z7457 u46 46) u95 95),Z1320⟩⟩,⟨⟨(R u68 (R Z174 u67 67) 68),(R u103 Z2024 103),Z6294,(R u68 (R Z174 u67 67) 68)⟩,⟨(R u91 (R u75 Z538 75) 91),(R u128 Z2500 128),(R Z6722 u95 95),(R u91 (R u75 Z538 75) 91)⟩,⟨(R u4 Z980 4),Z3098,(R Z7059 u95 95),(R u4 Z980 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R (R Z4789 u26 26) u42 42) u78 78) u106 106),(R (R Z7783 u46 46) u95 95),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R Z275 u78 78),Z2220,Z6382,(R Z275 u78 78)⟩,⟨Z602,Z2703,(R Z6769 u30 30),Z602⟩,⟨(R u68 Z1016 68),(R u128 (R Z3311 u126 126) 128),(R Z7098 u95 95),(R u68 Z1016 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R (R Z5378 u26 26) u42 42) u56 56) u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u4 Z1837 4),Z6002,(R u65 Z20 65)⟩,⟨(R u68 Z361 68),Z2334,(R Z6550 u30 30),(R u68 Z361 68)⟩,⟨(R u75 Z738 75),(R u117 Z2843 117),(R Z6826 u47 47),(R u75 Z738 75)⟩,⟨Z1167,Z3547,(R Z7339 u46 46),Z1167⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1954,Z6146,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u75 (R u65 Z424 65) 75),Z2450,(R Z6662 u47 47),(R u75 (R u65 Z424 65) 75)⟩,⟨Z905,(R u121 Z2942 121),(R Z6942 u46 46),Z905⟩,⟨Z1331,Z3866,Z7567,Z1331⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z6310 u30 30),(R u1 Z186 1)⟩,⟨(R u4 Z561 4),(R u121 (R u117 Z2551 117) 121),Z6737,(R u4 Z561 4)⟩,⟨(R u4 Z987 4),(R u121 (R u117 Z3149 117) 121),(R Z7065 u47 47),(R u4 Z987 4)⟩,⟨(R u96 Z1433 96),(R (R (R (R Z4864 u42 42) u56 56) u78 78) u106 106),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u96 Z1433 96)⟩⟩,⟨⟨Z281,(R u75 Z2228 75),Z6422,Z281⟩,⟨Z645,Z2714,(R Z6775 u46 46),Z645⟩,⟨Z1070,Z3355,(R Z7124 u46 46),Z1070⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R (R (R Z5669 u38 38) u42 42) u60 60) u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u68 Z1854 68),(R Z6016 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z371 68),Z2346,(R Z6570 u95 95),(R u68 Z371 68)⟩,⟨(R u75 Z749 75),(R u117 (R u103 Z2848 103) 117),(R (R Z6878 u46 46) u47 47),(R u75 Z749 75)⟩,⟨(R (R Z1203 u22 22) u32 32),Z3581,(R (R Z7392 u46 46) u47 47),(R (R Z1203 u22 22) u32 32)⟩⟩,⟨⟨(R u4 Z155 4),Z1965,Z6234,(R u4 Z155 4)⟩,⟨Z440,(R u128 Z2486 128),Z6682,Z440⟩,⟨(R Z938 u27 27),(R u121 Z3028 121),(R Z6979 u47 47),(R Z938 u27 27)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z4003 u38 38) u78 78),(R (R Z7602 u47 47) u95 95),(R u91 (R u75 Z1370 75) 91)⟩⟩,⟨⟨(R u65 Z208 65),Z2082,(R Z6334 u46 46),(R u65 Z208 65)⟩,⟨(R u75 (R u68 Z574 68) 75),(R (R Z2611 u118 118) u122 122),Z6743,(R u75 (R u68 Z574 68) 75)⟩,⟨(R u68 Z1002 68),(R u128 Z3245 128),Z7071,(R u68 Z1002 68)⟩,⟨(R u96 Z1527 96),(R (R (R Z5017 u42 42) u56 56) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R Z328 u67 67),Z2274,Z6450,(R Z328 u67 67)⟩,⟨(R Z650 u78 78),(R u117 Z2742 117),Z6781,(R Z650 u78 78)⟩,⟨Z1116,Z3375,(R (R Z7167 u46 46) u47 47),Z1116⟩,⟨Z1750,(R (R (R Z5771 u42 42) u60 60) u106 106),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u68 Z1862 68),Z6106,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z379 68),(R (R Z2398 u78 78) u126 126),(R Z6614 u46 46),(R u68 Z379 68)⟩,⟨(R Z806 u78 78),(R u128 Z2903 128),(R Z6897 u46 46),(R Z806 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3591,Z7439,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z1974 u118 118),Z6270,(R u68 Z170 68)⟩,⟨(R (R Z492 u78 78) u106 106),(R u128 Z2492 128),Z6713,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z966 u67 67),(R u121 (R u91 Z3041 91) 121),Z7055,(R Z966 u67 67)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4411 u60 60),(R Z7679 u47 47),(R (R u91 Z1389 91) u95 95)⟩⟩,⟨⟨(R u65 Z219 65),(R u121 Z2126 121),Z6350,(R u65 Z219 65)⟩,⟨(R u68 Z586 68),Z2660,Z6764,(R u68 Z586 68)⟩,⟨(R u68 Z1010 68),(R u128 Z3307 128),Z7077,(R u68 Z1010 68)⟩,⟨Z1569,(R (R (R Z5150 u22 22) u42 42) u106 106),Z1569,Z1569⟩⟩,⟨⟨(R u4 Z340 4),(R Z2291 u106 106),Z6486,(R u4 Z340 4)⟩,⟨Z663,(R u117 Z2748 117),Z6787,Z663⟩,⟨(R Z1126 u118 118),Z3417,(R Z7297 u30 30),(R Z1126 u118 118)⟩,⟨(R u103 Z1803 103),Z5958,(R u103 Z1803 103),(R u103 Z1803 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u4 Z1831 4),Z5986,(R u1 Z9 1)⟩,⟨(R u4 Z351 4),Z2323,Z6526,(R u4 Z351 4)⟩,⟨Z719,(R u117 Z2833 117),(R Z6809 u95 95),Z719⟩,⟨Z1137,Z3495,(R Z7304 u47 47),Z1137⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u117 Z1905 117),(R Z6130 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z418 65),Z2443,(R Z6638 u46 46),(R u65 Z418 65)⟩,⟨(R u65 Z849 65),(R u121 Z2937 121),Z6933,(R u65 Z849 65)⟩,⟨Z1325,Z3756,(R (R Z7458 u47 47) u95 95),Z1325⟩⟩,⟨⟨Z175,(R u103 Z2026 103),Z6298,Z175⟩,⟨(R u75 (R Z541 u67 67) 75),(R u121 (R u117 Z2538 117) 121),(R Z6727 u46 46),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u4 Z982 4),(R Z3102 u122 122),Z7062,(R u4 Z982 4)⟩,⟨(R u91 Z1424 91),(R (R (R Z4793 u26 26) u50 50) u78 78),(R (R Z7784 u47 47) u95 95),(R u91 Z1424 91)⟩⟩,⟨⟨(R Z276 u78 78),(R u75 Z2222 75),(R Z6386 u46 46),(R Z276 u78 78)⟩,⟨Z638,Z2706,(R Z6770 u95 95),Z638⟩,⟨(R u117 Z1053 117),Z3331,(R Z7114 u46 46),(R u117 Z1053 117)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R (R Z5379 u26 26) u42 42) u60 60) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u4 Z1838 4),Z6006,(R u65 Z21 65)⟩,⟨(R u68 Z365 68),Z2336,(R (R Z6554 u30 30) u46 46),(R u68 Z365 68)⟩,⟨Z740,(R u117 (R u103 Z2844 103) 117),(R Z6835 u46 46),Z740⟩,⟨(R Z1176 u95 95),Z3548,(R Z7349 u46 46),(R Z1176 u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1959,Z6150,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u75 (R u65 Z428 65) 75),Z2454,Z6666,(R u75 (R u65 Z428 65) 75)⟩,⟨Z908,(R u121 Z2943 121),(R Z6943 u47 47),Z908⟩,⟨(R Z1336 u122 122),Z3868,(R Z7575 u47 47),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z202 65),(R u103 Z2059 103),Z6318,(R u65 Z202 65)⟩,⟨(R u4 Z563 4),Z2602,(R Z6738 u30 30),(R u4 Z563 4)⟩,⟨(R u4 Z989 4),(R (R (R (R (R Z3232 u47 47) u55 55) u59 59) u61 61) u64 64),Z7066,(R u4 Z989 4)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R (R Z4865 u42 42) u60 60) u78 78) u106 106),(R (R Z7837 u46 46) u47 47),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z302,Z2232,Z6426,Z302⟩,⟨(R Z646 u78 78),Z2715,(R Z6776 u47 47),(R Z646 u78 78)⟩,⟨Z1105,Z3357,(R Z7125 u47 47),Z1105⟩,⟨(R u65 Z1689 65),(R (R (R Z5762 u42 42) u50 50) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u68 Z1857 68),Z6042,(R u65 Z32 65)⟩,⟨(R u68 Z372 68),Z2347,Z6602,(R u68 Z372 68)⟩,⟨(R Z755 u95 95),(R u128 Z2893 128),Z6886,(R Z755 u95 95)⟩,⟨(R (R Z1207 u32 32) u56 56),Z3583,Z7428,(R (R Z1207 u32 32) u56 56)⟩⟩,⟨⟨(R u4 Z158 4),Z1968,Z6246,(R u4 Z158 4)⟩,⟨(R Z462 u42 42),Z2487,(R (R Z6690 u46 46) u47 47),(R Z462 u42 42)⟩,⟨(R Z941 u27 27),(R u121 (R u91 Z3029 91) 121),(R (R Z7006 u47 47) u95 95),(R Z941 u27 27)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z4039 u60 60) u78 78),Z7641,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨(R u65 Z212 65),(R u121 Z2121 121),(R Z6336 u46 46),(R u65 Z212 65)⟩,⟨(R u75 (R u68 Z577 68) 75),Z2623,(R Z6744 u46 46),(R u75 (R u68 Z577 68) 75)⟩,⟨(R u68 Z1004 68),(R Z3263 u95 95),(R Z7072 u30 30),(R u68 Z1004 68)⟩,⟨(R u96 Z1537 96),(R (R (R Z5018 u42 42) u60 60) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z334,Z2276,Z6462,Z334⟩,⟨Z653,(R u117 Z2743 117),Z6782,Z653⟩,⟨Z1119,Z3382,Z7294,Z1119⟩,⟨Z1761,(R (R (R (R Z5776 u42 42) u50 50) u60 60) u106 106),Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u68 Z1863 68),Z6110,(R u4 (R u1 Z37 1) 4)⟩,⟨Z384,(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6618 u47 47),Z384⟩,⟨(R u1 Z814 1),Z2904,Z6917,(R u1 Z814 1)⟩,⟨(R u121 Z1268 121),Z3613,(R Z7440 u46 46),(R u121 Z1268 121)⟩⟩,⟨⟨(R u68 Z171 68),(R Z1975 u118 118),Z6274,(R u68 Z171 68)⟩,⟨(R u91 (R u75 Z525 75) 91),(R u128 Z2494 128),Z6716,(R u91 (R u75 Z525 75) 91)⟩,⟨(R u4 Z973 4),(R u128 Z3095 128),Z7056,(R u4 Z973 4)⟩,⟨Z1394,(R (R (R Z4578 u42 42) u60 60) u106 106),(R Z7720 u47 47),Z1394⟩⟩,⟨⟨(R Z250 u38 38),(R u121 Z2128 121),Z6358,(R Z250 u38 38)⟩,⟨(R u68 Z587 68),Z2661,Z6766,(R u68 Z587 68)⟩,⟨(R u68 Z1012 68),(R u128 (R u96 Z3308 96) 128),(R Z7078 u46 46),(R u68 Z1012 68)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z5153 u22 22) u42 42) u56 56) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u4 Z341 4),Z2293,Z6502,(R u4 Z341 4)⟩,⟨Z705,(R u117 Z2749 117),Z6788,Z705⟩,⟨(R Z1127 u118 118),Z3418,(R Z7298 u95 95),(R Z1127 u118 118)⟩,⟨(R Z1815 u67 67),Z5966,(R Z1815 u67 67),(R Z1815 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u4 Z1834 4),(R Z5990 u30 30),(R u1 Z12 1)⟩,⟨(R u4 Z352 4),Z2325,(R Z6538 u30 30),(R u4 Z352 4)⟩,⟨(R u75 Z732 75),(R u117 (R u103 Z2835 103) 117),Z6823,(R u75 Z732 75)⟩,⟨Z1146,Z3500,Z7305,Z1146⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u117 Z1907 117),Z6138,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z421 65),(R u103 Z2445 103),Z6654,(R u65 Z421 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R u121 Z2939 121),Z6934,(R (R Z885 u22 22) u26 26)⟩,⟨Z1326,Z3823,(R (R Z7483 u46 46) u47 47),Z1326⟩⟩,⟨⟨(R u1 Z176 1),(R u103 Z2027 103),Z6302,(R u1 Z176 1)⟩,⟨(R u4 Z557 4),(R u121 (R u117 Z2544 117) 121),Z6735,(R u4 Z557 4)⟩,⟨(R u4 Z984 4),(R u121 (R u117 Z3142 117) 121),Z7063,(R u4 Z984 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R (R Z4795 u26 26) u56 56) u78 78),(R (R Z7787 u46 46) u95 95),(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨(R Z279 u78 78),(R u75 Z2224 75),Z6394,(R Z279 u78 78)⟩,⟨Z640,Z2707,Z6773,Z640⟩,⟨(R u117 Z1067 117),Z3352,(R Z7115 u47 47),(R u117 Z1067 117)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5399 u26 26) u56 56),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u68 Z1848 68),Z6010,(R u65 Z28 65)⟩,⟨(R u68 Z366 68),Z2342,(R (R Z6556 u30 30) u46 46),(R u68 Z366 68)⟩,⟨(R u75 Z742 75),(R u117 (R u103 Z2846 103) 117),(R Z6836 u47 47),(R u75 Z742 75)⟩,⟨(R Z1179 u95 95),Z3550,(R (R Z7358 u30 30) u46 46),(R Z1179 u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1961,(R Z6154 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z430 65),Z2472,(R Z6674 u46 46),(R u65 Z430 65)⟩,⟨Z913,(R (R u121 Z2945 121) u122 122),(R Z6968 u47 47),Z913⟩,⟨(R Z1337 u122 122),Z3875,Z7576,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),(R u103 Z2060 103),Z6326,(R u65 Z206 65)⟩,⟨(R u4 Z564 4),(R (R Z2607 u118 118) u122 122),(R Z6739 u95 95),(R u4 Z564 4)⟩,⟨(R u4 Z990 4),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z7069,(R u4 Z990 4)⟩,⟨(R Z1495 u95 95),(R (R Z4883 u50 50) u78 78),(R (R Z7843 u46 46) u47 47),(R Z1495 u95 95)⟩⟩,⟨⟨(R Z303 u39 39),(R u75 Z2233 75),(R Z6434 u46 46),(R Z303 u39 39)⟩,⟨(R Z648 u78 78),Z2716,Z6777,(R Z648 u78 78)⟩,⟨Z1113,Z3359,(R (R Z7133 u30 30) u46 46),Z1113⟩,⟨(R u65 Z1694 65),(R (R (R Z5764 u42 42) u56 56) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u68 Z1859 68),Z6070,(R u65 Z33 65)⟩,⟨(R u68 Z373 68),(R (R Z2396 u78 78) u106 106),Z6606,(R u68 Z373 68)⟩,⟨(R Z779 u32 32),(R u128 Z2894 128),Z6888,(R Z779 u32 32)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z3585,(R Z7430 u46 46),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩⟩,⟨⟨(R u68 Z168 68),(R Z1971 u118 118),(R Z6254 u30 30),(R u68 Z168 68)⟩,⟨(R (R Z488 u78 78) u106 106),(R u128 Z2490 128),(R (R Z6692 u46 46) u47 47),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z942 u27 27),(R u121 (R u91 Z3038 91) 121),(R Z7024 u47 47),(R Z942 u27 27)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R Z4243 u60 60),(R (R Z7657 u47 47) u95 95),(R u91 (R u75 Z1377 75) 91)⟩⟩,⟨⟨(R u65 Z213 65),(R u121 Z2123 121),(R Z6338 u47 47),(R u65 Z213 65)⟩,⟨(R u75 (R u68 Z580 68) 75),Z2647,(R Z6745 u47 47),(R u75 (R u68 Z580 68) 75)⟩,⟨(R u68 Z1006 68),(R u128 (R u96 Z3297 96) 128),(R Z7073 u95 95),(R u68 Z1006 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R (R Z5082 u22 22) u26 26) u50 50),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩⟩,⟨⟨(R u4 Z335 4),(R Z2289 u106 106),Z6474,(R u4 Z335 4)⟩,⟨Z654,(R u117 Z2745 117),(R Z6783 u30 30),Z654⟩,⟨(R Z1124 u118 118),Z3388,Z7295,(R Z1124 u118 118)⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5783 u42 42) u56 56) u60 60) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u68 Z1864 68),Z6114,(R u4 (R u1 Z38 1) 4)⟩,⟨Z387,(R u103 Z2438 103),Z6622,Z387⟩,⟨(R u65 Z840 65),(R Z2908 u118 118),Z6919,(R u65 Z840 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3691,(R Z7441 u47 47),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u68 Z172 68),(R u103 Z2012 103),(R Z6278 u46 46),(R u68 Z172 68)⟩,⟨(R u91 (R u75 Z529 75) 91),Z2495,Z6718,(R u91 (R u75 Z529 75) 91)⟩,⟨(R u4 Z976 4),(R u128 Z3096 128),Z7057,(R u4 Z976 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z4727 u60 60),(R Z7724 u47 47),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩⟩,⟨⟨(R (R Z254 u22 22) u38 38),(R Z2131 u106 106),Z6370,(R (R Z254 u22 22) u38 38)⟩,⟨(R u68 Z590 68),Z2693,Z6767,(R u68 Z590 68)⟩,⟨(R u68 Z1013 68),(R u128 (R u96 Z3309 96) 128),(R Z7079 u47 47),(R u68 Z1013 68)⟩,⟨(R u96 Z1644 96),(R (R (R Z5180 u22 22) u50 50) u60 60),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u4 Z345 4),(R Z2294 u106 106),Z6510,(R u4 Z345 4)⟩,⟨Z707,(R u117 Z2750 117),(R Z6789 u46 46),Z707⟩,⟨Z1129,Z3470,Z7301,Z1129⟩,⟨Z1818,Z5970,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u4 Z1836 4),Z5998,(R u1 Z15 1)⟩,⟨(R u4 Z353 4),Z2328,(R Z6546 u30 30),(R u4 Z353 4)⟩,⟨(R u75 Z736 75),(R u117 Z2836 117),(R Z6825 u46 46),(R u75 Z736 75)⟩,⟨Z1161,Z3545,(R Z7323 u95 95),Z1161⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u117 (R u103 Z1911 103) 117),Z6142,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z422 65),(R u103 Z2447 103),(R Z6658 u46 46),(R u65 Z422 65)⟩,⟨Z899,(R u121 Z2940 121),Z6940,Z899⟩,⟨Z1328,Z3854,Z7520,Z1328⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z2052 u38 38) u39 39),Z6306,(R u1 Z180 1)⟩,⟨(R u4 Z560 4),(R u121 (R u117 Z2550 117) 121),Z6736,(R u4 Z560 4)⟩,⟨(R u4 Z986 4),(R u121 (R u117 Z3148 117) 121),(R Z7064 u46 46),(R u4 Z986 4)⟩,⟨(R u91 Z1429 91),(R (R (R Z4861 u42 42) u78 78) u106 106),(R (R Z7788 u47 47) u95 95),(R u91 Z1429 91)⟩⟩,⟨⟨(R Z280 u78 78),Z2226,Z6418,(R Z280 u78 78)⟩,⟨Z644,Z2713,Z6774,Z644⟩,⟨(R u117 Z1069 117),Z3353,Z7123,(R u117 Z1069 117)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5547 u42 42) u56 56) u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u68 Z1853 68),(R Z6014 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z367 68),Z2344,(R Z6562 u30 30),(R u68 Z367 68)⟩,⟨(R u75 Z744 75),(R u117 Z2847 117),(R (R Z6852 u46 46) u95 95),(R u75 Z744 75)⟩,⟨(R Z1180 u95 95),Z3551,(R (R Z7367 u47 47) u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u4 Z153 4),Z1963,(R Z6156 u46 46),(R u4 Z153 4)⟩,⟨(R u65 Z431 65),(R u128 Z2483 128),(R Z6678 u47 47),(R u65 Z431 65)⟩,⟨Z914,(R u121 Z3027 121),Z6976,Z914⟩,⟨(R Z1338 u122 122),Z3882,Z7586,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z2072,Z6330,(R u65 Z207 65)⟩,⟨(R u4 Z566 4),(R (R Z2608 u118 118) u122 122),Z6742,(R u4 Z566 4)⟩,⟨(R u68 Z999 68),(R u128 Z3243 128),Z7070,(R u68 Z999 68)⟩,⟨(R Z1499 u95 95),(R (R (R Z4891 u50 50) u60 60) u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z315,(R u75 Z2234 75),Z6442,Z315⟩,⟨(R Z649 u78 78),Z2717,Z6780,(R Z649 u78 78)⟩,⟨Z1114,Z3373,(R (R Z7141 u46 46) u95 95),Z1114⟩,⟨Z1712,(R (R (R Z5765 u42 42) u60 60) u106 106),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u68 Z1860 68),Z6078,(R (R u65 Z34 65) u67 67)⟩,⟨(R u68 Z378 68),(R (R (R Z2397 u78 78) u106 106) u126 126),Z6610,(R u68 Z378 68)⟩,⟨(R Z784 u32 32),(R u128 Z2902 128),(R Z6892 u95 95),(R Z784 u32 32)⟩,⟨Z1224,Z3586,(R Z7431 u47 47),Z1224⟩⟩,⟨⟨(R u68 Z169 68),(R Z1973 u118 118),Z6262,(R u68 Z169 68)⟩,⟨(R (R Z491 u78 78) u106 106),Z2491,(R Z6694 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z958 91),(R u121 (R u91 Z3040 91) 121),(R Z7028 u47 47),(R u91 Z958 91)⟩,⟨(R u91 (R u75 Z1387 75) 91),(R (R (R Z4274 u26 26) u42 42) u106 106),(R Z7675 u47 47),(R u91 (R u75 Z1387 75) 91)⟩⟩,⟨⟨(R u65 Z218 65),(R u121 Z2125 121),Z6342,(R u65 Z218 65)⟩,⟨(R u75 (R u68 Z581 68) 75),Z2649,Z6746,(R u75 (R u68 Z581 68) 75)⟩,⟨(R u68 Z1008 68),(R u128 (R u96 Z3299 96) 128),Z7076,(R u68 Z1008 68)⟩,⟨Z1568,(R (R (R Z5149 u22 22) u42 42) u106 106),Z1568,Z1568⟩⟩,⟨⟨(R u4 Z339 4),(R Z2290 u106 106),(R Z6478 u46 46),(R u4 Z339 4)⟩,⟨Z657,(R u117 Z2747 117),(R Z6784 u95 95),Z657⟩,⟨(R Z1125 u118 118),Z3413,Z7296,(R Z1125 u118 118)⟩,⟨(R Z1763 u106 106),(R (R (R Z5785 u42 42) u56 56) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u117 (R u103 Z1900 103) 117),Z6118,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z392 1),Z2440,Z6630,(R u1 Z392 1)⟩,⟨(R u65 Z843 65),(R u121 Z2935 121),(R Z6923 u95 95),(R u65 Z843 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3696,(R (R Z7449 u30 30) u46 46),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u68 Z173 68),(R u103 Z2021 103),(R Z6280 u46 46),(R u68 Z173 68)⟩,⟨(R u91 (R u75 Z531 75) 91),(R u128 Z2496 128),Z6719,(R u91 (R u75 Z531 75) 91)⟩,⟨(R u4 Z978 4),(R u128 Z3097 128),(R Z7058 u30 30),(R u4 Z978 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z4764 u22 22) u56 56) u78 78),(R (R (R Z7763 u30 30) u46 46) u47 47),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩⟩,⟨⟨Z258,(R u75 Z2219 75),Z6378,Z258⟩,⟨(R u68 Z592 68),Z2694,Z6768,(R u68 Z592 68)⟩,⟨(R u68 Z1015 68),(R u128 (R u96 Z3310 96) 128),Z7080,(R u68 Z1015 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5374 u26 26) u42 42) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R (R (R Z2316 u37 37) u41 41) u46 46) u47 47) u61 61),Z6514,(R u4 Z346 4)⟩,⟨Z708,(R u117 Z2751 117),(R Z6790 u47 47),Z708⟩,⟨Z1134,Z3471,Z7302,Z1134⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11204 ok11204)
