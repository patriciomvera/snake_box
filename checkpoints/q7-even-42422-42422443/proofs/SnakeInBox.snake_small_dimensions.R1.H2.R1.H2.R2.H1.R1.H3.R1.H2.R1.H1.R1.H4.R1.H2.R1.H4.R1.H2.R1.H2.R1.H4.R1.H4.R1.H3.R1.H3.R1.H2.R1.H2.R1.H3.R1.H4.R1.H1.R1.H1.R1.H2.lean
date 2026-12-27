import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 999917874599149656) (lf 90117)) (node (lf 3959775267) (lf 7600842279266732589100) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 1035941170838798414) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488242360368) (lf 7674485122781442850828) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739467) (lf 1144008872412823596) (lf 8560181050895361425440) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1116987273641852972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1144050653250650224) (lf 14698569875) (lf 14698569875)) (node (lf 136905641107641) (lf 7231790287708884205582) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 1135009369000722437) (lf 999903582692818992) (lf 12013707411)) (node (lf 1531963) (lf 1135009369000722486) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 96767090384944) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227913) (lf 936826793993306126) (lf 3227913) (lf 3227913))) (node (node (lf 157236471267342) (lf 119854284357637) (lf 8191246189211708604484) (lf 157236471267342)) (node (lf 918844288368394372) (lf 1144016568389910586) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355079848104) (lf 828759095103651888) (lf 136355079848104) (lf 136355079848104)) (node (lf 3342661) (lf 972865490509299744) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3416479) (lf 8191147086930162090010) (lf 1597575)) (node (lf 33538124849165) (lf 1135001672419295276) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197523471) (lf 1117012562409111638) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007251) (lf 140747555831820) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 1116988374160179246) (lf 8191147092427720228900) (lf 9887797105876965343236)) (node (lf 97318524526761) (lf 8043618181331607306286) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 1022431474018287628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 82472902295566) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 112159112429644) (lf 140749300269104) (lf 1253401)) (node (lf 9224227824150619963546) (lf 6711590966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140751985574048) (lf 17181728918) (lf 140751985574048) (lf 140751985574048)) (node (lf 3359007) (lf 6789122476433113088020) (lf 3359007) (lf 3359007))) (node (node (lf 6778331173) (lf 8926396516) (lf 8560289158177139441734) (lf 6778331173)) (node (lf 5436416071) (lf 1116994970223247418) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 104465953480760) (lf 1958115) (lf 1958115)) (node (lf 3359063) (lf 140748629655590) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 139647037456389) (lf 6936714450018637217824) (lf 1613957)) (node (lf 103915460010125) (lf 8486421102795223040044) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491791) (lf 1144050653250650198) (lf 131406606491791) (lf 131406606491791)) (node (lf 1024117) (lf 7674593209172499939340) (lf 1024117) (lf 1024117))) (node (node (lf 783705509597364358) (lf 8926298166) (lf 1153035864822644772) (lf 783705509597364358)) (node (lf 3825623077) (lf 95665028513838) (lf 3825623077) (lf 3825623077)) (node (lf 1794139) (lf 1022420479036063758) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 1153011674090078222) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 113258623959118) (lf 8560172056890246201400) (lf 1269787)) (node (lf 16980091067) (lf 1117019159478976566) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 1022413883174158368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 7231970434992514236436) (lf 3359023) (lf 3359023))) (node (node (lf 127005338427555) (lf 126452897808486) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1135019264605601868) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 1044959920737026108) (lf 7315693645) (lf 7315693645)) (node (lf 3195229) (lf 101165136838712) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1187975) (lf 94564711235589) (lf 1153022670414479392) (lf 1187975)) (node (lf 11142328842871013457934) (lf 1135001672419557420) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226540187664) (lf 1117019159478976612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114800375) (lf 855787292689137676) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731956877) (lf 927843786745823290) (lf 8191291208715307974694) (lf 9731956877)) (node (lf 1515577) (lf 9298194936729743179822) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716428) (lf 1022413882368851988) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9445881521099733975230) (lf 828740402936217614) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805747853) (lf 8926298198) (lf 882808887232200764) (lf 10805747853)) (node (lf 175925887434784) (lf 9298077849736501100602) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454243881) (lf 1022420480512458788) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 882790199426842650) (lf 3359035) (lf 3359035))) (node (node (lf 7046897705) (lf 138547525812336) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1135019264605814860) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 124808529150032) (lf 8523735119) (lf 8523735119)) (node (lf 3506535) (lf 122058542596190) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 155655) (lf 3539315) (lf 17181098076) (lf 155655)) (node (lf 12550774955) (lf 8486285994806401679404) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 1144027563506303054) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 855765302456254476) (lf 958547) (lf 958547))) (node (node (lf 9597722763) (lf 927837185984806917) (lf 1153035864554209312) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 9372062976718496792620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 1022398488668962828) (lf 16443449541) (lf 16443449541)) (node (lf 136904835801273) (lf 693636815516811278) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 882802290162434096) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 112156897542198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967054497) (lf 103364160151612) (lf 14967054497) (lf 14967054497)) (node (lf 3178765) (lf 1044913185855602702) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 1117012563281772634) (lf 1153035866970128452) (lf 270353)) (node (lf 56630687948871) (lf 9150566947541339553850) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 124807321878576) (lf 909411) (lf 909411)) (node (lf 3440973) (lf 140748227002400) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 3539325) (lf 828747000005984282) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 837764094462738476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929432590) (lf 7517012054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023603) (lf 6789122472035066576908) (lf 2023603) (lf 2023603))) (node (node (lf 11610988683) (lf 1135002772669693998) (lf 7231952429390097743908) (lf 11610988683)) (node (lf 797232803100295312) (lf 9150422825756193669166) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 140752723214348) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 6789095451536813932558) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825475609) (lf 1117004865827602439) (lf 855787295641927736) (lf 3825475609)) (node (lf 499771) (lf 138546787303478) (lf 499771) (lf 499771)) (node (lf 1892579) (lf 1022413882771505178) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789))) (node (node (lf 774711505958748292) (lf 136348368306276) (lf 1153040265822011472) (lf 774711505958748292)) (node (lf 5973286981) (lf 9372062984415078187066) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 891809493309505584) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 94566925910060) (lf 1153011675298037792) (lf 581639)) (node (lf 6936768500368374268044) (lf 9371864818334892130348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 1117012562409193562) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072821) (lf 7674638245168773726220) (lf 2072821) (lf 2072821))) (node (node (lf 927837190347636870) (lf 7516635143) (lf 7305703377987562766374) (lf 927837190347636870)) (node (lf 3825508373) (lf 8486484154289517969454) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357961242) (lf 936826794463068174) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 1153012773601722382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 113258758275150) (lf 1153030368606601272) (lf 12550627475)) (node (lf 12819316910) (lf 138546787516470) (lf 12819316910) (lf 12819316910)) (node (lf 135805189808295) (lf 124807321747488) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522863) (lf 1153029266679037972) (lf 3522863) (lf 3522863))) (node (node (lf 1035923583082487942) (lf 1135033558256893957) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 981896876469731404) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 127558584090728) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 104466222334012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 94565516541957) (lf 8560136014899087638560) (lf 1187973)) (node (lf 97318524510351) (lf 981879284283686956) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 138546787516516) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 999903580276899852) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 102263641784378) (lf 855785096081768496) (lf 10805715085)) (node (lf 8120639543) (lf 1144009971320356910) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451415) (lf 1022424877485293588) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067261) (lf 1153024868229808142) (lf 17249067261) (lf 17249067261))) (node (node (lf 846764701211852940) (lf 9060614230) (lf 1153035866433257532) (lf 846764701211852940)) (node (lf 4765294659) (lf 927843784531230778) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 124805576359972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506491) (lf 999883789738688538) (lf 3506491) (lf 3506491))) (node (node (lf 15637749927) (lf 1135043453861691397) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 9372081008709192351820) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 140754334384208) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 999906879482871876) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 6789122479731647971354) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 9371729710346070769708) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 1135020364117442638) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 720658413146865676) (lf 974899) (lf 974899))) (node (node (lf 10403045515) (lf 981880385204600878) (lf 1153049058693939232) (lf 10403045515)) (node (lf 3288719401) (lf 95664222945326) (lf 3288719401) (lf 3288719401)) (node (lf 134154915823812) (lf 1022407284762116108) (lf 134154915823812) (lf 134154915823812)) (node (lf 9187586568371679461560) (lf 792716007319142414) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220629) (lf 927853682484691020) (lf 1153030368069730352) (lf 1220629)) (node (lf 105016045559963) (lf 1144026463994478646) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755921) (lf 124807858536518) (lf 17248755921) (lf 17248755921)) (node (lf 3326221) (lf 720658413683736596) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1135026961187028999) (lf 7969930297422576746566) (lf 2617548835)) (node (lf 127007486173379) (lf 102262098395194) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 936845487771353136) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 90170020560932) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1153024869035114522) (lf 1089541)) (node (lf 103915460059301) (lf 837764096207568940) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 126451354222678) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 720652912367501324) (lf 1859763) (lf 1859763))) (node (node (lf 13758505101) (lf 113258623778870) (lf 1153022670682914852) (lf 13758505101)) (node (lf 1466419) (lf 918829989012013102) (lf 1466419) (lf 1466419)) (node (lf 1549304248486395928) (lf 1022401787338113038) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141304224653501) (lf 855771899660337166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416393367) (lf 1144026463994478597) (lf 8191201146618365050936) (lf 12416393367)) (node (lf 8389107771) (lf 1135026961187029046) (lf 8389107771) (lf 8389107771)) (node (lf 57731139018789) (lf 124807321698330) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 7674638249566820237332) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 138547391594596) (lf 1153043564356943952) (lf 1368103)) (node (lf 7047159881) (lf 927853680941187148) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 140752723574840) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 1044931880640380976) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 918828887084204039) (lf 1153018272367902752) (lf 1630343)) (node (lf 8707709974640019669132) (lf 927836088755142700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 9371981937213971415130) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 1153018271025725452) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473615) (lf 138546787041285) (lf 855785095410679846) (lf 3288473615)) (node (lf 11363716799950966112276) (lf 9371927869829187059758) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1126021967331868874) (lf 1044959917650018318) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358887647) (lf 7674638246268285353998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14698373275) (lf 1135020364721520718) (lf 8191327247407931654200) (lf 14698373275)) (node (lf 17047216302) (lf 1144052852273938486) (lf 17047216302) (lf 17047216302)) (node (lf 9076843046387410583718) (lf 1022435873407041568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 8191327227616722354196) (lf 3473717) (lf 3473717))) (node (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 1035940071327170636) (lf 6107521035) (lf 6107521035)) (node (lf 138554371571884) (lf 140752723673156) (lf 138554371571884) (lf 138554371571884)) (node (lf 3424613) (lf 103364160094268) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253521) (lf 1116987273641295877) (lf 999903581619077152) (lf 1253521)) (node (lf 131404458762415) (lf 1035922479141126188) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1144052852273938532) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 8191291194421656813580) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14027071633) (lf 1035930175722176517) (lf 8560118009296671146032) (lf 14027071633)) (node (lf 991289) (lf 918836583665713206) (lf 991289) (lf 991289)) (node (lf 8523604059) (lf 124804502618132) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 103364428988556) (lf 138547391594582) (lf 1153043563014766652) (lf 103364428988556)) (node (lf 14161600707) (lf 9298086856935755857978) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205487591464) (lf 1022418281623388198) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408193) (lf 747685509140365344) (lf 3408193) (lf 3408193))) (node (node (lf 12416589993) (lf 1144050653854679160) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 1117005965339312206) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 127558583386204) (lf 16040714415) (lf 16040714415)) (node (lf 3539307) (lf 108861718233158) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 6789194537325686030362) (lf 1597573)) (node (lf 26941055131661) (lf 981879282806997036) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 9372081009808703979598) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 104463672115212) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624369291) (lf 1035923580867362862) (lf 855780697229885476) (lf 13624369291)) (node (lf 7583703085) (lf 1135002771930923054) (lf 7583703085) (lf 7583703085)) (node (lf 134154513055892) (lf 846753702403866636) (lf 134154513055892) (lf 134154513055892)) (node (lf 1040507) (lf 882787999866716174) (lf 1040507) (lf 1040507))) (node (node (lf 83573018345606) (lf 981896877879017548) (lf 1153035865627951152) (lf 83573018345606)) (node (lf 105015911276699) (lf 113257214492726) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752388292816) (lf 124809469149278) (lf 140752388292816) (lf 140752388292816)) (node (lf 3195157) (lf 999881590581215252) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 126450683117573) (lf 1153035867104346182) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1035930176393625658) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941731) (lf 140752723509296) (lf 1941731) (lf 1941731)) (node (lf 3244369) (lf 104464745938982) (lf 3244369) (lf 3244369)))) (node (node (node (lf 565253) (lf 102263641554949) (lf 1153035864151556122) (lf 565253)) (node (lf 97318390243469) (lf 7600977387255553949740) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 136347495825494) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 7231862344203410636812) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 119852807667717) (lf 1153029267752779812) (lf 5301739535)) (node (lf 3691405347) (lf 9298086850338686091310) (lf 3691405347) (lf 3691405347)) (node (lf 16711885001) (lf 792711606386950158) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975676) (lf 8560009904213916385294) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563877013) (lf 113258758062158) (lf 104465953423416) (lf 14563877013)) (node (lf 8389107757) (lf 136347495727158) (lf 8389107757) (lf 8389107757)) (node (lf 107598678076771388835266596) (lf 1044959918455324698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 7674674278363839266836) (lf 3440941) (lf 3440941))) (node (node (lf 88859811084653856798556166) (lf 139647037456484) (lf 140752387293276) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 112156897624140) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1022431477239513148) (lf 8389533805) (lf 8389533805)) (node (lf 3440987) (lf 882806692101259320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335889) (lf 927836090298646572) (lf 7674674284960909033504) (lf 335889)) (node (lf 26941189349391) (lf 981879282807259180) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 9298276025712291807322) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800631) (lf 7674674273965792755724) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 139646432886789) (lf 891817190964641830) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 1135002771931299886) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956382669815962) (lf 1022401787740766228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310257855) (lf 6936804512115580141582) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684894363) (lf 1144027564110495822) (lf 1153043562746331192) (lf 12684894363)) (node (lf 4094042145) (lf 918836585276473402) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 140752723378208) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 720660612841209882) (lf 3424567) (lf 3424567))) (node (node (lf 3825541157) (lf 136347495825415) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1144026463994675276) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 1022439174492110918) (lf 7584210991) (lf 7584210991)) (node (lf 3359079) (lf 108864403062854) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646745) (lf 1135001673023848492) (lf 882793494069411872) (lf 1646745)) (node (lf 105015105872015) (lf 1144008871808630828) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 9298276032309361573990) (lf 1794259) (lf 1794259)) (node (lf 141303956299961) (lf 1153043559793541132) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1812111379) (lf 102263507779642) (lf 8560136023695180660784) (lf 1812111379)) (node (lf 16644513944) (lf 102261292744758) (lf 16644513944) (lf 16644513944)) (node (lf 8523604047) (lf 124804905746458) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1153029266276384782) (lf 3547567) (lf 3547567))) (node (node (lf 6375612431) (lf 139646903238742) (lf 122058542137436) (lf 6375612431)) (node (lf 11953940559313576148996) (lf 1035930175722405946) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080093864) (lf 1022431475763118118) (lf 136355080093864) (lf 136355080093864)) (node (lf 3547567) (lf 104464343285792) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 1144052852877934716) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 981897975981359182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992464) (lf 140753059471464) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3441009) (lf 114359276372048) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 140751985098840) (lf 286725)) (node (lf 3959775243) (lf 783720898934194220) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 113257214672974) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 8559928838321111941132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812045835) (lf 95666437537838) (lf 936836689597956128) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 1135001672419770412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1144052852273938544) (lf 14564352197) (lf 14564352197)) (node (lf 141303956185305) (lf 7674512145478718750734) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 1135009369000722439) (lf 140750240481328) (lf 14161191059)) (node (lf 11585104750433446281258) (lf 1144016568389681206) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139652943790286) (lf 124806382141488) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260681) (lf 1153035863346249742) (lf 3260681) (lf 3260681))) (node (node (lf 157236471218190) (lf 119855693824090) (lf 8560181070686570725444) (lf 157236471218190)) (node (lf 1630279) (lf 981886980059775034) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 87970997305376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1153018271965249562) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 1144008871808253996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 1135026961187029078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 6789095450437302304780) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 1135002771930857477) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 97318524526737) (lf 837765194913890350) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104422856315822162) (lf 124803965747212) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056411) (lf 999881590178562062) (lf 2056411) (lf 2056411))) (node (node (lf 2214797333) (lf 112157702848519) (lf 8560289146082511536176) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 126450683002934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 17181925526) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 6936696429023057936404) (lf 3408159) (lf 3408159))) (node (node (lf 6778363941) (lf 7517011975) (lf 1153043563685855302) (lf 6778363941)) (node (lf 5973286983) (lf 1135009369001164858) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 124807321944120) (lf 2056431) (lf 2056431)) (node (lf 3408215) (lf 828759098526203952) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 783720902088310828) (lf 855774099891585056) (lf 1105927)) (node (lf 130304812884133) (lf 918828889500385324) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 1144052852273938518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958565) (lf 6789194529629104635916) (lf 958565) (lf 958565))) (node (node (lf 927820697673220230) (lf 126452897726518) (lf 140748494962724) (lf 927820697673220230)) (node (lf 4094058533) (lf 1116988373153267758) (lf 4094058533) (lf 4094058533)) (node (lf 52233044189267) (lf 104463134908430) (lf 52233044189267) (lf 52233044189267)) (node (lf 1720444884832141422) (lf 6494001589552452780046) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3959644179) (lf 113258758176846) (lf 1153029269094957112) (lf 3959644179)) (node (lf 16980091053) (lf 1135033558256894006) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 1022418281220735008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 8560136008302017871892) (lf 3408175) (lf 3408175))) (node (node (lf 783718705347707014) (lf 1117019159478976517) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1144026463994560588) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 114361960783952) (lf 7315693613) (lf 7315693613)) (node (lf 3244381) (lf 999900282413105208) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1253511) (lf 94566926286892) (lf 7231970441589584003104) (lf 1253511)) (node (lf 11142328842871013425166) (lf 1144008871808516140) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396716465226405969936) (lf 1135033558256894052) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712130791) (lf 1153024868095590412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715087) (lf 927843786880041018) (lf 1153035864956862502) (lf 10805715087)) (node (lf 466999) (lf 9371981913024715604014) (lf 466999) (lf 466999)) (node (lf 191323345494092) (lf 1022418280415428628) (lf 191323345494092) (lf 191323345494092)) (node (lf 9445881521099197104318) (lf 8191183109130111352846) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684894357) (lf 9060515926) (lf 1153029269363392572) (lf 12684894357)) (node (lf 175925887369248) (lf 9371864826031473524794) (lf 175925887369248) (lf 175925887369248)) (node (lf 66528037642341) (lf 1022425978070679588) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 891797398681600026) (lf 3391803) (lf 3391803))) (node (node (lf 11342766245) (lf 139646433361925) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1144026463994773580) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 1022439175163199568) (lf 8523735087) (lf 8523735087)) (node (lf 3539303) (lf 127556100735080) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 1044957169407819870) (lf 548871)) (node (lf 11611234443) (lf 783720900679024684) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 1035941171509903438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 7674512144379207122956) (lf 958515) (lf 958515))) (node (node (lf 10403029131) (lf 927837189676056622) (lf 999887084515459104) (lf 10403029131)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 124804637229068) (lf 14564237461) (lf 14564237461)) (node (lf 9445854497302812360920) (lf 720658413281083406) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 8560172052492199690288) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 112157702848566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248805073) (lf 124807187447868) (lf 17248805073) (lf 17248805073)) (node (lf 3195149) (lf 1153043559927758862) (lf 3195149) (lf 3195149))) (node (node (lf 1319065) (lf 1117012563415990362) (lf 140750642446404) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 9298140900131284402234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1022425978875985968) (lf 909387) (lf 909387)) (node (lf 3457357) (lf 828752501456437284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 3359103) (lf 8191183115727181119514) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 8043618180232095678508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 136347495727190) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056419) (lf 6936696424625011425292) (lf 2056419) (lf 2056419))) (node (node (lf 13758472331) (lf 1144009971790233646) (lf 828752497564123172) (lf 13758472331)) (node (lf 97318457409680) (lf 9297996778346138517550) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882121) (lf 1022398488803180558) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675347516) (lf 855768601125404686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 7231970454783723536440) (lf 5972959257)) (node (lf 4094124077) (lf 119853479051318) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 1022418280818081818) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 8560027921910960783380) (lf 3195173) (lf 3195173))) (node (node (lf 92370051022980) (lf 136347495727111) (lf 999913472794525776) (lf 92370051022980)) (node (lf 7047028805) (lf 9372080998813587701818) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 124806918537272) (lf 1859755) (lf 1859755)) (node (lf 3539287) (lf 936845489583292464) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1171591) (lf 94567060127788) (lf 855780696961450016) (lf 1171591)) (node (lf 8707709976289488486564) (lf 927836087010312236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 1135026961187111002) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 792710506405560332) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 9060614198) (lf 8560081975002093977638) (lf 1187857)) (node (lf 4093943829) (lf 981880383795314734) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357895706) (lf 1022431474152505358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358953199) (lf 6789194530728616263694) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14698111123) (lf 1117005966212005966) (lf 936849883737489464) (lf 14698111123)) (node (lf 139650796044462) (lf 139646433361974) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 1022424878290599968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7674737328758622568468) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 1135033558861054054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 9150566957436944203852) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 1022431477776384068) (lf 16980484301) (lf 16980484301)) (node (lf 3514795) (lf 882808891124514876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 94566926385196) (lf 1153024869437767712) (lf 1253509)) (node (lf 105015240155303) (lf 9150566939844758159404) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 139646433362020) (lf 14027432137) (lf 14027432137)) (node (lf 66528305946681) (lf 1153029266142167052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 7231952435987167510576) (lf 11879456909)) (node (lf 66524279136281) (lf 9298276001523035996206) (lf 66524279136281) (lf 66524279136281)) (node (lf 6376087639) (lf 1022425976996937748) (lf 6376087639) (lf 6376087639)) (node (lf 17249067257) (lf 891817189354029070) (lf 17249067257) (lf 17249067257))) (node (node (lf 87971266199692) (lf 136348368306262) (lf 1153040264479834172) (lf 87971266199692)) (node (lf 13356277955) (lf 8486430117691059191866) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 1044959919126413348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 1044919786012475418) (lf 3522875) (lf 3522875))) (node (node (lf 11879653541) (lf 1135043454465704056) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 981897974504931406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1044959922616074328) (lf 16040911023) (lf 16040911023)) (node (lf 3359083) (lf 140750642921540) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 855771900465643546) (lf 1138821)) (node (lf 12550758563) (lf 837764092583657516) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027648652) (lf 1144027563506401358) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 738672811656380428) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 981880385338818606) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 3288719377) (lf 1035923578652377134) (lf 3288719377) (lf 3288719377)) (node (lf 118761350267028) (lf 1022408384273760268) (lf 118761350267028) (lf 118761350267028)) (node (lf 9445854497302006923448) (lf 828744804338171918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243006692703223812) (lf 112155958018053) (lf 936845485690978352) (lf 1243006692703223812)) (node (lf 103916399648923) (lf 113255469662262) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564335777) (lf 124808529625168) (lf 14564335777) (lf 14564335777)) (node (lf 3162383) (lf 828744804740825108) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1135026961925505114) (lf 936857580318883910) (lf 11208532131)) (node (lf 927851487757353094) (lf 1116994970223149114) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 614443) (lf 124806381666352) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 999889287296827428) (lf 3457359) (lf 3457359)))) (node (node (node (lf 106501) (lf 3473791) (lf 999903581216423962) (lf 106501)) (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 1117019159478976598) (lf 122609573945487) (lf 122609573945487)) (node (lf 1728691) (lf 8560009903114404757516) (lf 1728691) (lf 1728691))) (node (node (lf 13758734477) (lf 113258757996598) (lf 1153024869706203172) (lf 13758734477)) (node (lf 450611) (lf 9298077843139431333934) (lf 450611) (lf 450611)) (node (lf 1777865) (lf 1022405085873045518) (lf 1777865) (lf 1777865)) (node (lf 139104664527037) (lf 7231844330904412749838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 8560136028093227171896) (lf 14563877015)) (node (lf 68723570860077) (lf 1144034160575987766) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 1022425977399590938) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 8191147083631627206676) (lf 3309863) (lf 3309863))) (node (node (lf 30239724216359) (lf 138547525812324) (lf 1153049061915164752) (lf 30239724216359)) (node (lf 13490512069) (lf 9150512914241415659596) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 104466221916220) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342681) (lf 140749300744240) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335879) (lf 918828891043889196) (lf 6936804522011184791584) (lf 335879)) (node (lf 8707709976289488437388) (lf 9150512896649229615148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1117012562409291866) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 6936804511016068513804) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957263) (lf 138547391594550) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 11363716799950563344404) (lf 1035923578652753966) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1126021967331868826) (lf 140752723230734) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887615) (lf 8191147080333092323342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 981886983751221386) (lf 1135020364855738446) (lf 999900278654992440) (lf 981886983751221386)) (node (lf 139650796044462) (lf 7600977394952135344186) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 124805307924512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 140747421220884) (lf 3522869) (lf 3522869))) (node (node (lf 3825541159) (lf 1144040758250029158) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 112157703045196) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 1022431477910601798) (lf 7584211047) (lf 7584211047)) (node (lf 3457381) (lf 999902481436360764) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384593) (lf 1116987274514333740) (lf 140750240350240) (lf 1384593)) (node (lf 131403519221903) (lf 94565517000748) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 1117019159479058534) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 1153035863212032012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14027202705) (lf 1035930177802911802) (lf 1153022671488221232) (lf 14027202705)) (node (lf 8120639513) (lf 927843783054671926) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418639) (lf 1022439171136667668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 7674728318260832927758) (lf 3227907) (lf 3227907))) (node (node (lf 103364831641740) (lf 138546787303431) (lf 140750777466950) (lf 103364831641740)) (node (lf 8338874188302428700867) (lf 9371873833230728282170) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 124807321796646) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440961) (lf 792721505414152224) (lf 3440961) (lf 3440961))) (node (node (lf 15637815465) (lf 1144052852273938437) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 1135020364117229646) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856913457) (lf 17181728860) (lf 62129856913457) (lf 62129856913457)) (node (lf 3285391) (lf 999907978994499654) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 6936768489915630878746) (lf 1138823)) (node (lf 33538393350181) (lf 94564711317548) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 119853479051350) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 882787999732498444) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 95666438012974) (lf 7231916400593078714404) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 7527109347266800336942) (lf 7583703081) (lf 7583703081)) (node (lf 134154915709076) (lf 1022420478901846028) (lf 134154915709076) (lf 134154915709076)) (node (lf 1007707) (lf 891795199121473550) (lf 1007707) (lf 1007707))) (node (node (lf 83573018345606) (lf 112156897542149) (lf 1153040263674527792) (lf 83573018345606)) (node (lf 105015911211163) (lf 1117005965339246646) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060287901856) (lf 138003608682590) (lf 122060287901856) (lf 122060287901856)) (node (lf 3227925) (lf 1044917586855002132) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 126452763508836) (lf 8560262136579375169606) (lf 12013887651)) (node (lf 1035941177349128326) (lf 9150620990736868098106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056429) (lf 846777891659677752) (lf 2056429) (lf 2056429)) (node (lf 3260753) (lf 891803995751366694) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1155205) (lf 112159246352389) (lf 1153043560733065242) (lf 1155205)) (node (lf 103915728511117) (lf 918828887755554860) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439694991) (lf 138546787516502) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131109) (lf 7674584201973245181964) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301723147) (lf 119855693643830) (lf 7674737337554715590692) (lf 5301723147)) (node (lf 12550824099) (lf 981880382318886958) (lf 12550824099) (lf 12550824099)) (node (lf 16711884953) (lf 1022413881966198798) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 6493992582353198022670) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416458905) (lf 981897977390645326) (lf 999903583229689912) (lf 12416458905)) (node (lf 8389107757) (lf 138546787418166) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 140752723329050) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8191183112428646236180) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 126451354222597) (lf 140753058463836) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 1035940071327055948) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1022435875286089788) (lf 7584194637) (lf 7584194637)) (node (lf 3473755) (lf 891813891356016696) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598033) (lf 94566926172204) (lf 828750298540867616) (lf 598033)) (node (lf 26941189316623) (lf 94564711579692) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540220488) (lf 9372063002007264231514) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986798679) (lf 8191183108030599725068) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 139646903238710) (lf 936853187238428710) (lf 3288604689)) (node (lf 1396180759429439538) (lf 1144009971320258606) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 68725718605901) (lf 1022405086275698708) (lf 68725718605901) (lf 68725718605901)) (node (lf 140203773386943) (lf 855785093800067086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403094669) (lf 119855693643862) (lf 1153049060304551992) (lf 10403094669)) (node (lf 3825606689) (lf 8486421110491804434490) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498665) (lf 1022408385884373028) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 792718206879268890) (lf 3473719) (lf 3473719))) (node (node (lf 7046766629) (lf 136348502524016) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1035940071998275660) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143)) (node (lf 3408231) (lf 114361961201744) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646761) (lf 1135001673158066220) (lf 8560172043696106668064) (lf 1646761)) (node (lf 131403384938639) (lf 1035922479812231212) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 9372063008604333998182) (lf 1728707) (lf 1728707)) (node (lf 136905775325369) (lf 1153049057351761932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570256915) (lf 102263641997370) (lf 1153024870511509552) (lf 5570256915)) (node (lf 136351858360472) (lf 1035930175722176566) (lf 136351858360472) (lf 136351858360472)) (node (lf 14967070927) (lf 124805308399648) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 891790797719519246) (lf 3383707) (lf 3383707))) (node (node (lf 6375563279) (lf 139647037456470) (lf 140752388079710) (lf 6375563279)) (node (lf 11953940561512800755716) (lf 102262098280506) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541313192) (lf 1022435873809694758) (lf 128108541313192) (lf 128108541313192)) (node (lf 3195205) (lf 882793497961725984) (lf 3195205) (lf 3195205))) (node (node (lf 3154485291) (lf 783720896786710572) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 9150566958536455831630) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 5460875833932270125068) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3457393) (lf 999913476552638544) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 122055857782876) (lf 548869)) (node (lf 11745468587) (lf 8043564137036567134252) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1117005965339426894) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 6493920523659648335884) (lf 974965) (lf 974965))) (node (node (lf 5033271307) (lf 95666571755566) (lf 8191291205416773091360) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 1144008871808729132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352149) (lf 9372081032898448162936) (lf 14564352149) (lf 14564352149)) (node (lf 141303956185273) (lf 8559955861018387841038) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 7305793455477668479024) (lf 10403111059)) (node (lf 11585104750433446281242) (lf 112155958018102) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967054545) (lf 101165136896056) (lf 14967054545) (lf 14967054545)) (node (lf 3293449) (lf 1153040261392826382) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 119854284357639) (lf 8191291225207982391364) (lf 1318945)) (node (lf 47834058006599) (lf 8486484160886587736122) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 846773493613166640) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 999887088273571872) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 3473789) (lf 6936804518712649908250) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 7527109346167288709164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364581849158054887438) (lf 1144034160575987798) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023651) (lf 6051252709085342334988) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270128132100) (lf 1135002772535476270) (lf 1153018272636338212) (lf 9887797121270128132100)) (node (lf 797232803100295312) (lf 8486340039101441851438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104422856315822150) (lf 1022439170599796748) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2056379) (lf 1044917586452348942) (lf 2056379) (lf 2056379))) (node (node (lf 3825410069) (lf 112159246647372) (lf 1153043562209460272) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 7516897334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 1022405086678351898) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 855771900062990356) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 9060614244) (lf 1153049061244076102) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 1144016568390123578) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 104465417027632) (lf 3424599) (lf 3424599)))) (node (node (node (lf 122887) (lf 783720902222528556) (lf 7674584212968361459744) (lf 122887)) (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 1035947767908565082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 6936768482219049484300) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 7516635141) (lf 1153043561404153892) (lf 7600842263877932630150)) (node (lf 4094107685) (lf 1135002771931185198) (lf 4094107685) (lf 4094107685)) (node (lf 52233044189211) (lf 124807321600014) (lf 52233044189211) (lf 52233044189211)) (node (lf 1720444884832141406) (lf 855775198195269646) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6107127827) (lf 1035941173053407310) (lf 7674737348549831868472) (lf 6107127827)) (node (lf 138551150198956) (lf 1144040757645852726) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108608413863) (lf 846764697520144416) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 1153024868632461332) (lf 3440943) (lf 3440943))) (node (node (lf 8486285992611741450374) (lf 1117019160351539302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 981896875664425036) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 124808529952848) (lf 8389501005) (lf 8389501005)) (node (lf 3277149) (lf 1044936278686892088) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1384583) (lf 94564711235591) (lf 7674692299359418548256) (lf 1384583)) (node (lf 11142328842320922066958) (lf 981879283478380588) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027448525) (lf 1144040757645852772) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 882809989965053964) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 102260353220613) (lf 999890383050342438) (lf 11879456911)) (node (lf 8120639543) (lf 1116988373153480750) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 1022420479438716948) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1153022669206519822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894349) (lf 126452897726550) (lf 1153030368875036732) (lf 12684894349)) (node (lf 175925618933792) (lf 927843783591706682) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227529) (lf 1022431475628900388) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 936833394955386906) (lf 3440955) (lf 3440955))) (node (node (lf 11879653543) (lf 139646903238768) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 9298276018015710412876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 1044959922079203408) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 17181425814) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 140752387752030) (lf 155659)) (node (lf 11745452195) (lf 9150368781461153497132) (lf 11745452195) (lf 11745452195)) (node (lf 936861435992506508) (lf 9298194954321929224270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 11476770955) (lf 927837189810274350) (lf 1044923081460252704) (lf 11476770955)) (node (lf 3288719405) (lf 837765192095285294) (lf 3288719405) (lf 3288719405)) (node (lf 16443449493) (lf 1022401787203895308) (lf 16443449493) (lf 16443449493)) (node (lf 9445854497302812360888) (lf 738672811790598158) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161240211) (lf 1144016568994218042) (lf 1153029268558086192) (lf 14161240211)) (node (lf 105016045559987) (lf 1117004865827602486) (lf 105016045559987) (lf 105016045559987)) (node (lf 14966988961) (lf 12751913059) (lf 14966988961) (lf 14966988961)) (node (lf 3244301) (lf 1153049057485979662) (lf 3244301) (lf 3244301))) (node (node (lf 1319057) (lf 1135026961187028997) (lf 1153043563551637572) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 9371927876426256826426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 936845486160740400) (lf 909355) (lf 909355)) (node (lf 3490125) (lf 846766899965952036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1153022670011826202) (lf 1597603)) (node (lf 103915728511147) (lf 837764095402262572) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 138546787418198) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 7231844329804901122060) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835723) (lf 1144009971924451374) (lf 8191183121224739258404) (lf 112711552835723)) (node (lf 97318457376912) (lf 9371783754641110941742) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526426882073) (lf 82472902352910) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050138345532) (lf 6493974567954688507918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5973155865) (lf 1135019264605519879) (lf 7674692312553558081592) (lf 5973155865)) (node (lf 8389107771) (lf 119854284357686) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 846761398985261082) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 6789194534027151147028) (lf 3260709) (lf 3260709))) (node (node (lf 94569074278532) (lf 136348502524004) (lf 140751447752784) (lf 94569074278532)) (node (lf 5973352521) (lf 927853679196356684) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 999900278990553144) (lf 2056395) (lf 2056395)) (node (lf 3211609) (lf 96767090327600) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1237127) (lf 837764097751072812) (lf 7674638256163890004000) (lf 1237127)) (node (lf 8707655931444491223180) (lf 927836087949836332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 1144034160576069722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 8191147079233580695564) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 136348368306230) (lf 1153018272770555942) (lf 1140973581)) (node (lf 7852040213) (lf 9150566940944269787182) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825607806998102042) (lf 1022435872199081998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953183) (lf 6936768483318561112078) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550627467) (lf 1117005966346223694) (lf 8191291218610912624696) (lf 12550627467)) (node (lf 17047216314) (lf 1135043453861691446) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 1022425977802244128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 8191291198819703324692) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 9298140910026889052236) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 124807723843652) (lf 16980484269) (lf 16980484269)) (node (lf 3375461) (lf 891816090379272252) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384581) (lf 94565516541959) (lf 936853186835775520) (lf 1384581)) (node (lf 97318524477583) (lf 9298140892434703007788) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1135043453861691492) (lf 14027432081) (lf 14027432081)) (node (lf 66527500640313) (lf 7674737324360576057356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940557) (lf 102263507681338) (lf 7674674293757002055728) (lf 14026940557)) (node (lf 466985) (lf 9372062977818008420398) (lf 466985) (lf 466985)) (node (lf 69825364451407) (lf 1022431474555158548) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050873) (lf 999903580411117582) (lf 17249050873) (lf 17249050873))) (node (node (lf 103364831690900) (lf 136348502523990) (lf 140750105575484) (lf 103364831690900)) (node (lf 13624713411) (lf 927843785336537146) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 140752723410980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 140747824349210) (lf 3350935) (lf 3350935))) (node (node (lf 12416524453) (lf 1135043454599921784) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 1035941170838683726) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718415) (lf 140752723837016) (lf 17114718415) (lf 17114718415)) (node (lf 3391851) (lf 936857584211198022) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7231844337501482516506) (lf 1204357)) (node (lf 12550758539) (lf 918828887084285996) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 792716007184924684) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 95666437914670) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 7583703087) (lf 95665028251694) (lf 7583703087) (lf 7583703087)) (node (lf 134154915823764) (lf 1022413881831981068) (lf 134154915823764) (lf 134154915823764)) (node (lf 9445854496202495295672) (lf 846759202847686670) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220755) (lf 112159112216652) (lf 8191291214212866113584) (lf 1220755)) (node (lf 103916399583387) (lf 981897974504865846) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 124809066496088) (lf 17248755873) (lf 17248755873)) (node (lf 3211535) (lf 104463672180756) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1144034161046044762) (lf 8191291226307494019142) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1135009369001066554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 1044959919931719728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490127) (lf 1044925283570614308) (lf 3490127) (lf 3490127)))) (node (node (node (lf 172037) (lf 3506559) (lf 140750240301082) (lf 172037)) (node (lf 103915460059277) (lf 9297996777246626889772) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1135033558256894038) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056518695862450) (lf 6493992581253686394892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 8926183478) (lf 7674728330355460833316) (lf 7527046280383705464964)) (node (lf 483379) (lf 927837186521940014) (lf 483379) (lf 483379)) (node (lf 2040025) (lf 1022407284896333838) (lf 2040025) (lf 2040025)) (node (lf 1153060609606975724) (lf 7674566188674247294990) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780629) (lf 1144026464598868044) (lf 1153024871048380472) (lf 10805780629)) (node (lf 499757) (lf 126450683117622) (lf 499757) (lf 499757)) (node (lf 107598678076773038304280612) (lf 1022431474957811738) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 1153018271562596372) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 139646433263621) (lf 999917870841036888) (lf 56628540203047)) (node (lf 14027399367) (lf 9298086866831360507980) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 124807321976892) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 846777895082229816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335877) (lf 927836086473162757) (lf 855785095008026656) (lf 335877)) (node (lf 1433647) (lf 9298086849239174463532) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 1135026961187209306) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800679) (lf 855785093665849356) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 138546787041287) (lf 1153022670817132582) (lf 2214731789)) (node (lf 11363716799950965997588) (lf 95665028628526) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1126021967331803290) (lf 140754333843470) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358756543) (lf 8560081961807954444302) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805797013) (lf 1144027563506122757) (lf 1044936275599786040) (lf 10805797013)) (node (lf 4094107697) (lf 918836584336949306) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 1022439171941974048) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1153043560330412052) (lf 3359031) (lf 3359031))) (node (node (lf 7046766631) (lf 136347495825413) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1117004865827799116) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 1022435875957178438) (lf 8523751535) (lf 8523751535)) (node (lf 3506533) (lf 140750106050620) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646737) (lf 1116987273641295879) (lf 7305793446681575456800) (lf 1646737)) (node (lf 96218744414351) (lf 1116987273641754668) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586627) (lf 1135033558256975974) (lf 6107586627) (lf 6107586627)) (node (lf 13872496542763149099064) (lf 1153040261258608652) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7674638256168252850316) (lf 1035930177937129530) (lf 7674692308155511570480) (lf 7674638256168252850316)) (node (lf 12416516248) (lf 102260353220662) (lf 12416516248) (lf 12416516248)) (node (lf 6376054863) (lf 1044959918052671508) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 8191237152325639897102) (lf 3416479) (lf 3416479))) (node (node (lf 2214813711) (lf 138547525812310) (lf 999913479236993104) (lf 2214813711)) (node (lf 1613893) (lf 981886979388653626) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1022425978204897318) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473729) (lf 828750302433181728) (lf 3473729) (lf 3473729))) (node (node (lf 15637881001) (lf 1144052852743716988) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 1144027563506188366) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722499121) (lf 1044959923018727518) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375473) (lf 140750777139270) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 855780696558796826) (lf 1204359)) (node (lf 26941055082509) (lf 94565516623916) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1035947767908483158) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 972859992280072204) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 95666572230702) (lf 7674638258362913259556) (lf 1155085)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 124807321583628) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 936831195395260430) (lf 1007675) (lf 1007675))) (node (node (lf 10201784454) (lf 112159112331340) (lf 999895880608481328) (lf 10201784454)) (node (lf 9224227824150620029098) (lf 1135020364117164086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752388292768) (lf 127558583763048) (lf 140752388292768) (lf 140752388292768)) (node (lf 3277077) (lf 6051252713483388846100) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 126452897726564) (lf 1153040265150922822) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9298194943326812946490) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1022420481854636088) (lf 1941707) (lf 1941707)) (node (lf 3293521) (lf 999890386808455206) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1220741) (lf 9060614149) (lf 1153049058291286042) (lf 1220741)) (node (lf 130304812916909) (lf 8043699245025388494892) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439662223) (lf 139646433362006) (lf 122609439662223) (lf 122609439662223)) (node (lf 991349) (lf 8191093036038052151308) (lf 991349) (lf 991349))) (node (node (lf 5301985295) (lf 119855827861558) (lf 1153030367264423972) (lf 5301985295)) (node (lf 12550824083) (lf 95664223207470) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 1022418280012775438) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054703804) (lf 7674584203072756809742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563942553) (lf 981897977524863054) (lf 140750240546872) (lf 14563942553)) (node (lf 12685107373) (lf 139646433263670) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 1022407286104293408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 8560117993903508357140) (lf 3506477) (lf 3506477))) (node (node (lf 88859811120685952419553286) (lf 126452763590758) (lf 1153049062854688862) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 112157702930508) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 124807186972732) (lf 7584194605) (lf 7584194605)) (node (lf 3490139) (lf 936849887629803576) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 94567060389932) (lf 8191183119025716002848) (lf 598057)) (node (lf 11142049619144025096206) (lf 94565516886060) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12396576851988690042896) (lf 9372081016405773746266) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 8560117989505461846028) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 139647037456438) (lf 7674728331454972461094) (lf 5436088337)) (node (lf 1396180759429439526) (lf 1035923579323858990) (lf 1396180759429439526) (lf 1396180759429439526)) (node (lf 191321265094732) (lf 1022407285298987028) (lf 191321265094732) (lf 191321265094732)) (node (lf 9445881521099734106334) (lf 7305739393590442262542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684845205) (lf 119852807929863) (lf 936853188714823740) (lf 12684845205)) (node (lf 1441184869865881632) (lf 918836586081779770) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66528037642343) (lf 1022413883442593828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 828747003898298394) (lf 3506487) (lf 3506487))) (node (node (lf 3825606697) (lf 138546787516421) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 9150621000632472748108) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 140752723689542) (lf 7449927759) (lf 7449927759)) (node (lf 3424615) (lf 118760007712856) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7379454317793767374980) (lf 1144008871808172037) (lf 1153029267484344352) (lf 7379454317793767374980)) (node (lf 131404458745999) (lf 9150620983040286703660) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 9372081023002843512934) (lf 1728659) (lf 1728659)) (node (lf 141303956283625) (lf 675621317495652366) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 1116994971095728186) (lf 882809992380973104) (lf 10134659219)) (node (lf 136351858360472) (lf 102262098051126) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114587355) (lf 124805576835108) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 8191246159524894654478) (lf 3178761) (lf 3178761))) (node (node (lf 157236471267354) (lf 119855693725786) (lf 140753059168360) (lf 157236471267354)) (node (lf 13758931139) (lf 1116994970223034426) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 1044959919260631078) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227973) (lf 891800697216483360) (lf 3227973) (lf 3227973))) (node (node (lf 3959791659) (lf 6862972516317008347180) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 9298140911126400680014) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225344864161882050265136) (lf 5903597691702104670220) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3482023) (lf 1044949472826425424) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 127553416003676) (lf 90119)) (node (lf 11611234467) (lf 783720899873718316) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 1135020364117344334) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 6789068428839538032652) (lf 958563) (lf 958563))) (node (node (lf 1812062219) (lf 918829990421299246) (lf 8560226086891635212320) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 9298276000423524368428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14161584277) (lf 1022395190134030348) (lf 14161584277) (lf 14161584277)) (node (lf 141303956054201) (lf 1153002877996924942) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 981896874993221686) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17248805081) (lf 124806919012408) (lf 17248805081) (lf 17248805081)) (node (lf 3326217) (lf 999877188910809102) (lf 3326217) (lf 3326217))) (node (node (lf 270361) (lf 119855828041818) (lf 8560226106682844512324) (lf 270361)) (node (lf 47834057990211) (lf 981886980865081402) (lf 47834057990211) (lf 47834057990211)) (node (lf 892971) (lf 1022420481317765168) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 1044923084547358752) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 3506557) (lf 855785094605373466) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 7600896322462261133356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 126450683117654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483268) (lf 1135002771930857479) (lf 6936804524210208047140) (lf 9887797121270329483268)) (node (lf 97318457409704) (lf 837765195719196718) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104422856248672326) (lf 1044959917515800588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 140747555848206) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1117004866700378188) (lf 1153049059767681072) (lf 5972893717)) (node (lf 1548349) (lf 136347495612470) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 1022407285701640218) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 6789140490831622602772) (lf 3522847) (lf 3522847))) (node (node (lf 95119098552483) (lf 136347495727109) (lf 8560262142076933308496) (lf 95119098552483)) (node (lf 5436416069) (lf 9298276008120105762874) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 882802294054748208) (lf 3473751) (lf 3473751)))) (node (node (node (lf 319495) (lf 94561624227845) (lf 8560027928508030550048) (lf 319495)) (node (lf 130304812884109) (lf 9298077842039919706156) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 119854284439642) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 7231916387398939181068) (lf 2040053) (lf 2040053))) (node (node (lf 927837190414786694) (lf 8926396470) (lf 6789194543922755797030) (lf 927837190414786694)) (node (lf 4094107669) (lf 981880382990008366) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357961290) (lf 1022425976594284558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1720444884832075870) (lf 7674593210272011567118) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 6107389979) (lf 113258624057422) (lf 8191246182614638837816) (lf 6107389979)) (node (lf 140200551866543) (lf 136347495825462) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 1022420480244023328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 7674728321559367811092) (lf 3457327) (lf 3457327))) (node (node (lf 1035920284480454790) (lf 1117019160485757030) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 124809469476958) (lf 8389500973) (lf 8389500973)) (node (lf 3342685) (lf 140749837615160) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1646727) (lf 1035922479140667397) (lf 8191201133424225517600) (lf 1646727)) (node (lf 105015240155307) (lf 8486484153190006341676) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 136347495825508) (lf 14027448521) (lf 14027448521)) (node (lf 139654621749478) (lf 972881982512627724) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14026940559) (lf 102263507566650) (lf 1153049059096592422) (lf 14026940559)) (node (lf 3825655849) (lf 1135002771931398190) (lf 3825655849) (lf 3825655849)) (node (lf 52232909938767) (lf 124807321649172) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304359002361) (lf 8560136005003482988558) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12684796045) (lf 8926396502) (lf 8191291220809935880252) (lf 12684796045)) (node (lf 1597507) (lf 8043708259921224646714) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 1022435873675477028) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473723) (lf 84672462422042) (lf 3473723) (lf 3473723))) (node (node (lf 12416524455) (lf 139647037456496) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 140752723771472) (lf 17114718439) (lf 17114718439)) (node (lf 3228009) (lf 936856484699570244) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 140753058840680) (lf 548875)) (node (lf 12550791339) (lf 9297942734051098345516) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 1117005965339525198) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 693636815382593548) (lf 974931) (lf 974931))) (node (node (lf 13624254603) (lf 95666572017710) (lf 1153043561135718432) (lf 13624254603)) (node (lf 62125695688749) (lf 95663283421230) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443285653) (lf 1022405085738827788) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812229816) (lf 747680011045355534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7748434236364146507923) (lf 927853682350473292) (lf 8560181059691454447664) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 1135019264605519926) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248805025) (lf 124807724318788) (lf 17248805025) (lf 17248805025)) (node (lf 3260685) (lf 693636815919464468) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1135026961791287386) (lf 1153049061109858372) (lf 1335331)) (node (lf 127007486189767) (lf 1035930175722520634) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 1022431476434206768) (lf 811083) (lf 811083)) (node (lf 3408207) (lf 936838892513525796) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 8560136011600552755226) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 8486340038001930223660) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 139646433263702) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859795) (lf 7674566187574735667212) (lf 1859795) (lf 1859795))) (node (node (lf 11611021453) (lf 102263641554998) (lf 8560118002699601379364) (lf 11611021453)) (node (lf 97318323159184) (lf 918829987267182638) (lf 97318323159184) (lf 97318323159184)) (node (lf 1549287205854838808) (lf 124804637245454) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852565098911132447113276) (lf 6789122473134578204686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780631) (lf 1135019265344110668) (lf 846777891189915704) (lf 10805780631)) (node (lf 4094124077) (lf 1117012562409111606) (lf 4094124077) (lf 4094124077)) (node (lf 64328477483045) (lf 1022420479841370138) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162407) (lf 7231916391796985692180) (lf 3162407) (lf 3162407))) (node (node (lf 94569275629700) (lf 138546787418117) (lf 8560289163674697580624) (lf 94569275629700)) (node (lf 7047094345) (lf 8043708269816829296716) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 1044959920468590648) (lf 2056363) (lf 2056363)) (node (lf 3227993) (lf 999895884366594096) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 918828887084204037) (lf 8191147090228696973344) (lf 1368199)) (node (lf 8707709976289488486540) (lf 8486430109994477797420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1035947768579670106) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8560081960708442816524) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731791) (lf 136348502523958) (lf 6936804525309719674918) (lf 2214731791)) (node (lf 11363716799950966112292) (lf 9298140893534214635566) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 122610245066907) (lf 124804099964942) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953151) (lf 855780695753490446) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14698111115) (lf 1135020364117164037) (lf 1153035866164822072) (lf 14698111115)) (node (lf 139650796044462) (lf 1144050653250650166) (lf 139650796044462) (lf 139650796044462)) (node (lf 8781695141208057757862) (lf 1022431475360464928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 1153035863748902932) (lf 3424565) (lf 3424565))) (node (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 9371927886321861476428) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 1044959921273897028) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 972880883672088636) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646725) (lf 94567060602924) (lf 104464342810656) (lf 1646725)) (node (lf 105015240155279) (lf 9371927868729675431980) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 1144050653250650212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 1153030365653811212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879587985) (lf 102263641899066) (lf 8191183127821809025072) (lf 11879587985)) (node (lf 466969) (lf 9372080992216517935150) (lf 466969) (lf 466969)) (node (lf 6376087631) (lf 1022435872601735188) (lf 6376087631) (lf 6376087631)) (node (lf 141304291885304) (lf 140750240202766) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 103364831690892) (lf 138546787303429) (lf 8560289152679581302844) (lf 103364831690892)) (node (lf 13624729795) (lf 9150512904345811009594) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 738678309885607968) (lf 3375425) (lf 3375425))) (node (node (lf 15637749925) (lf 1144050653720461432) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 113257214558286) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 124809468690524) (lf 17114718383) (lf 17114718383)) (node (lf 3457387) (lf 972886381230227526) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 7674566195271317061658) (lf 1335429)) (node (lf 1417261) (lf 94563771793452) (lf 1417261) (lf 1417261)) (node (lf 52232238784587) (lf 9372062995410194464846) (lf 52232238784587) (lf 52232238784587)) (node (lf 679987) (lf 828744804203954188) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 1035923580733145134) (lf 6936768495413189017636) (lf 11476885643)) (node (lf 3288703017) (lf 1116988373153005614) (lf 3288703017) (lf 3288703017)) (node (lf 1098997070428668052) (lf 1022418279878557708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1024123) (lf 104463672131598) (lf 1024123) (lf 1024123))) (node (node (lf 1253525) (lf 112155958018055) (lf 8560226095687728234544) (lf 1253525)) (node (lf 105015911276715) (lf 113256409186358) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248690337) (lf 15234941020) (lf 17248690337) (lf 17248690337)) (node (lf 3178773) (lf 936831195797913620) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 8560226107782356140102) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1144016568390025274) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 140749300326448) (lf 1958125) (lf 1958125)) (node (lf 3211601) (lf 828753600968065062) (lf 3211601) (lf 3211601)))) (node (node (node (lf 303109) (lf 3539327) (lf 1153030366593335322) (lf 303109)) (node (lf 103915728511141) (lf 9371783753541599313964) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439695047) (lf 1144040757645852758) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 6789140486433576091660) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 9060401206) (lf 882795693092667428) (lf 1171471)) (node (lf 3959873587) (lf 927837188266770478) (lf 3959873587) (lf 3959873587)) (node (lf 1777817) (lf 1022408384407977998) (lf 1777817) (lf 1777817)) (node (lf 9445872513900345131196) (lf 8191075022739054264334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393365) (lf 113258623844430) (lf 936853188446388280) (lf 12416393365)) (node (lf 1024061) (lf 7517012022) (lf 1024061) (lf 1024061)) (node (lf 107598382910851810972958756) (lf 1022435873004388378) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375405) (lf 7231952420594004721684) (lf 3375405) (lf 3375405))) (node (node (lf 88858040197222780681601030) (lf 139646903238756) (lf 1153043564893814872) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 981896874993303628) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1022425979681292348) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 104465953898552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598021) (lf 927836090164428844) (lf 7231952427191074488352) (lf 598021)) (node (lf 26941189349415) (lf 9371873825534146887724) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 1144034160576168026) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 7231952416195958210572) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 138547525812278) (lf 1153024869840420902) (lf 3288473613)) (node (lf 1396146674501828646) (lf 1116988373153382446) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1126020317460381850) (lf 124804637294612) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204310388927) (lf 1153018271159943182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805797005) (lf 1144027563976278094) (lf 140749837140024) (lf 10805797005)) (node (lf 4094107681) (lf 8043699252721969889338) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 1044959918857977888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 1153049057888632852) (lf 3408183) (lf 3408183))) (node (node (lf 3288670245) (lf 136348368306288) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1135019264605716556) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 124807858061382) (lf 7584211023) (lf 7584211023)) (node (lf 3539301) (lf 107764891435076) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384601) (lf 1116987274648551468) (lf 7674728328156437577760) (lf 1384601)) (node (lf 105015105904783) (lf 1135001672419672108) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1144040757645934694) (lf 6107586579) (lf 6107586579)) (node (lf 141303956300009) (lf 140746884349964) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1204243) (lf 102262098051077) (lf 8191201142220318539824) (lf 1204243)) (node (lf 16644513960) (lf 981886979388424246) (lf 16644513960) (lf 16644513960)) (node (lf 8523604055) (lf 140752723279892) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 8560172033800502018062) (lf 3514795) (lf 3514795))) (node (node (lf 6375612443) (lf 139646433148933) (lf 140751448555600) (lf 6375612443)) (node (lf 11953832472922519257092) (lf 102261292974138) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093896) (lf 936839988602601510) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522881) (lf 846764700942696480) (lf 3522881) (lf 3522881))) (node (node (lf 8560118009301034123428) (lf 1144052852273938439) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 981897975176052814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 140752723886174) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408241) (lf 972891878788366416) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 7231916395095520575514) (lf 1335431)) (node (lf 33538393350157) (lf 1116987273641377836) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232104501263) (lf 119854284357718) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 999881590044344332) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 1116988374025961518) (lf 792723700545093668) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 837765193974366254) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426915254343) (lf 1022425976460066828) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072827) (lf 972859992414289934) (lf 2072827) (lf 2072827))) (node (node (lf 10134634630) (lf 112157702848517) (lf 1044931877553274928) (lf 10134634630)) (node (lf 9224227824150620029082) (lf 119852807929910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388227232) (lf 17181098083) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326229) (lf 6493974571253223391252) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 7517011973) (lf 999907975236386886) (lf 1351717)) (node (lf 4899528773) (lf 9371981919621785370682) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 846777893270290488) (lf 1941675) (lf 1941675)) (node (lf 3342673) (lf 1044926383082242086) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1351813) (lf 136348502523909) (lf 6789140497428692369440) (lf 1351813)) (node (lf 130304007577741) (lf 918828888695078956) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 1135043453861691478) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 1153011673955860492) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723237347941498886) (lf 6711328773) (lf 8191291207615796346916) (lf 81605370723237347941498886)) (node (lf 102266595197074) (lf 1035923578652639278) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711884953) (lf 846754801915494414) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8560027918612425900046) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 113256409186309) (lf 7674728341350577111096) (lf 14564139161)) (node (lf 139100906021037) (lf 126451354222646) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798918) (lf 1022408385615937568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 1153022669609173012) (lf 3522861) (lf 3522861))) (node (node (lf 127005338443943) (lf 126451354222599) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 1117004865827684428) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1022439173821022268) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 972878684648833080) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014184452) (lf 981879285692973100) (lf 8560118000500578123808) (lf 79791760605869320014184452)) (node (lf 11142328842871013457958) (lf 1116987273641639980) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 101553901283135817486237712) (lf 126451354222692) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 1153022669072302092) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 918836587625283642) (lf 1153030367398641702) (lf 5436219409)) (node (lf 1396180759362289702) (lf 9150620984139798331438) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 191323345494106) (lf 1022408384810631188) (lf 191323345494106) (lf 191323345494106)) (node (lf 9445881521099734106302) (lf 7674674275065304383502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684845197) (lf 119855827861590) (lf 140750240579644) (lf 12684845197)) (node (lf 175925887434800) (lf 9150503897146556252218) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454243913) (lf 1022418281489170468) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 104463940632602) (lf 3522871) (lf 3522871))) (node (node (lf 7046832169) (lf 138547391594608) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1117004865827897420) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727)) (node (lf 3457383) (lf 12751913052) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 1144008872278605868) (lf 8191246169420499304480) (lf 1138699)) (node (lf 7010555477762724118670) (lf 9371981911925203976236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 1135043453861691504) (lf 14698569923) (lf 14698569923)) (node (lf 141303956283577) (lf 6493920524759159963662) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 1116994971229945914) (lf 104465416552496) (lf 10403094675)) (node (lf 136351858360472) (lf 1116994970222805046) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114587343) (lf 124805711052838) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 1153030365788028942) (lf 3211529) (lf 3211529))) (node (node (lf 1288081172622163982) (lf 1035947770123173978) (lf 7674737355146901635140) (lf 1288081172622163982)) (node (lf 13758963909) (lf 1135009369000951866) (lf 13758963909) (lf 13758963909)) (node (lf 1117020816129196200) (lf 140752723427366) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 936836693490270240) (lf 3293509) (lf 3293509))) (node (node (lf 3959808043) (lf 7527055302971760164908) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9371927887421373104206) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 6493893502061884063756) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506545) (lf 140751448227920) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p34324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d424b53218d421a94137834ea63f176c29f470190161c0402f52ffa5fe017a98ec7d11026208a98dc26b03894c6625f807ca61704ec98548039042200c30c47038e06017a3d6d31902261eb438cc81b0e314c661d484b0a62f1c2c37f5315872e1132989c2db10621d664098758a623190c402c813100a18623d7c80b0f5d1c4e40c8712a4a7196c25092530a7d4c3e3cb870b90361c2a986c13d261703bc03e530981e201f2983c4bb0d1d4c1602f81a50e561bfa30ec62d0c3a1252381c70302261fcc38e5303896248fe02f923f0f614bfe97f8700a6030eb409584b108c61ebc97fc80b0f314bf64db89b900f94bee8e9835ea5f304fc03e52f783fa0ccc18352f1825a128a8e6c69f2399126e18392f10999124e249862109354bd635185ed07ba1b9431384d0a5e70dc41b58490a3c30cf48f0527d8d4217bc93e52f18ed61de43df52ef8d4219942f386dea5db1a7494a52eb8cbe0b7a924c6a324914ba634f9248a5cf1ee4972c4a70f4b204c3d252e388f213423cac7cb0f294b868c6853121891fb62ea84e90cae1fb296fc7790ed54b763ad87df8ffa1f7a415c82b0ec21b0e34c86c30c220c0a96dc4790b3a166c26852d9a41a2072927c69d249d4b5e416876123ad4b5632a85db0d814b4e07280c2a5a316a431784d6a59f0e2429f52cd8aae17ea8e5c3410d4a472a965c1f105fd4b2635386bf0ddd4b1e1e9840aa58b0efc03e51c787ae471a93ac6a5238a0c8c8e482bb057a49d2961c3410d4a172c8e652c1a47e017a8e2c6a50b62084c10a91c4a57f07bc2bf52bd88e6128a95dc6a5068e1b8a37dc6fb0e6d4ae62ea86c08fdf1fbc2ca52b78712468a95ac6970cae1b12939c6a50c660aec15e927309b1207e352881f09a54ace352815109aa134c2d8881f8c660c9237ac6f5103d4ac622885fea4c31a6c1e585c524c14abe37d881d0d554ab610785b2a5571a9410783470bde1b943148324a5134a243d252a98c4618cc24a52a78d4a083c1a385ef063a18a437252a18b9e4a82952c6a70ddd4a8e104833d254302cc12747b5905a1ed2363c6990d8d4a7e1a086a5253b192435c529b8bc21b1a900c6a524014a661b19297903e20843b852958cb21b12949c105023d4a4632484948e8311ec23e802e8557490c3a042a7855601cc153528f82a21a9426a528d8bc64a2e34c86590d854a264098830a50f0f7c1ed802ea50b1a6435492838e924a0634c86550bb61b0a2a1c5270a8549fe1e99230a4fb0d1c36f527b8a5214b40e247ed8fda1b023f5c6fb0fd616523dec595103a20b43f546f78dee1ef28fec5c509b613b434c92790d52207437d87b5105647f293cc4ed079a178434c86050c121b0490584c6a4ef20843db527587c649ce1f0802e87ab0f641ea802ea417482c3db5271867e1734125526f8b7a20ac37d87f524db0a642fd526ba4ae20c2934c52b0a5a00ba933c65709e61b023c5c7fd0f15499640f88210fed498e8e887f4a4ab16f492a85fb0e8220b43fa52318b9e48c235ec6a506821af2930c82f0dea1edc41586fb103a136c3548609098d497e2ea925d8d321b0a92dc2990bfd4966059824c8e93490c41546f98df21d223a2c5410e8a495e40987dca4ab07ec147825e85f30be42ca52538fbe1ff43d3525181660942927c2b70605493605e8182a49704cc08c46c18d321b02924c6490d69491e09f82fea48b1ed4921c82d10391d1e3fe874682370324063802300e2046a920c04f038617ac90e523f8fe61c0a91ec36b072948ee01f81e3032606aa081c04f03ca09ac0e141018206040431a5239807a04dc03e52378a8a0ee491445478a52151c2d9523580a20dbc1e98392a10348c42d986a302a541ee91a907b074e421a83ad07521020e7c83d5075874a0eac83a4437886e0dbc1c95235875e0eac83b523387660ed420552318d4a08242d95227840a489a000c00f00020dda914c04f245148be02781e700f948b61a485ef06993c8e0ad815f1e4548ae10285cf07ae16ca914c1c7005a0e5a913c5eb0505489684885f72111488e11d82aea44314a435086650c69487e1e186850afd1cae40d872aa43b078c0278193038d486e28e85190316063490cc46b00f9485e34c86590d9148561e1807ca42720144098764a42312d428e520f88f247d635184fb23e948364168760a4171bd441751c3a38613628f5c5250c86170c8f5520985c60d82903c5cd240b1a7c35e52038d3e0d0c35e5201863e0c84311859f0d7947fe35183d709ad47f634c85e1079a1b0430784c6a3f720dc1b191f98df21dda8fbc147061547d61ee84d0a3df19042e3833b0d551d8e34c91ef0df620748f387630dea20bc36286c70c0a160c35551e7860a182c8f351f3905e47c64108762a3df1a643b0882b060a184436251ed856a0c0a8f5c1a30a7147a61788360a3cf0c1c2c386aaa3cb0efc2bf51e38d321ed43db86fb0dea207441786a90b061b028f0c2090641477e34c85e303f61b0c3f6c595105e0be641087ec85ef0be403b82f6a3bb18e42e286aaa3b719448ecc63d05e219ca8ebc69b028e0c1a8eac28d0bc60d7c36191d38ede4746416882aa39f171c19c86aca39b192435e51cb82a2472626b86330645471e23c84d6a38b135c8e1c47f090200ba8e0c36f073546fe0388077055d15e60ff81fd141915de2bb807b0af1) (ReplayFast.packedGroup 6 0x1de640587828ebf1de43af47538ef21d4a39fc7790e7d1c9e3bc87268f531f2c3d4478d8f961e32392c7cb0e491fbe3fe87ee8fd31ff43fd47d1902620423a7c8130e9d1f1e40987d08edb1db43e347818eda1e023d9c76d0f651e7e3b6879e8f0b1db43c247c98f921fa23a5c7c90e951cce3e487328f83206c3e0477b90361dea378c8190de11cbe40c872e8c33202430c4707900e1862382c8010c3116563f8859480bf1c1c02f46ff8e0a017a37ec6ff00bd1bce37e805e80231bcc008476b8ed61de441b86c0a6d313c40a383050c2e1a6418385930c2216343609323905e1ede41087b709994a6e34c929a86071a74181430b8d3a0c2a182c69d06090c2634e83088d531a5c35446af8d2e1aba356c6970d59477634b91dc89971a6c26544cd8d361332263c69b098d14d629285348a6f149429b45398a4a14e297ac04b26e9492e026924aa5a7012c96952a38b9e4a8a8f0c6a523c14b8e28092f4a57717bc95d524183c6490294ec69f253948f6028923ca4e308249385293809a4a4a933c5e124cd10de0288436a46f07a491b521f83ea487a0e1c04f0385071602781c4838f013c0e341cb809e072a1cbc051072d0e6e028839a872b01441ca439380a20e4a1ccc0510731470602891c08dc31a8437046df8d421b7a371c6a10dc51b7635086dc8dcb1a8437241c9809e072226ac6a309a9134e35184d2864b1a9419244d98d461362268c6a309a1135e35184d6a5a31a8c97146b98d3e1ae20cec52d03390dce2958372818b012c06240c9809603222a9c5290aa5047e026811e823b013408e40c78096031a060c04b0181030e02580c2816b00ec05a4119809a04622a8c5290aa1153e294854e8a9b14a42a6454b8a52152a0d4c03f035106be01f81ae835700fc0d541ad807e06b21c0c04107010c76352831c863f1a9418f43218d4a0c82191c6a5064547be34b91ee8d771a7c35d46b78d3e1ada35ac69f0d6949ee0259378a38f1a5c99151278d46471a7cfc03f26d138fe35192d09a47013c93d459b9a464e642cd855524864e4a2cdd3990b3638fc9d1859d0b2e3e7a71fc0731c7e15fc893459b8b36165c33092430dba13fc9d1938380e615ea7cfc4ff27064e542214e3f80e63e7a6f4c21f043638fa691c11d1a4637a49c5539fa41e2cb26f4cb25167e17b41cc8b1909ea0e248d186db22e5348e6918de9273304749c5c3511fc937a635086610dba13fc54a8b25167e0e6458c80bd07123bfc6ee93990191348e9cf88c7023a37a4039900f03d24e2c7d08a95023a096c69153a3952a2c9459f83991632031c05e93a187123bfa378c6f100214e7e9c98555273b12d434952438cc2490a9c9d393168d348e7538d211a464e6a9cac0c1004e0e5a9c3c0db01be41626f4c57f1bd201f49c3938b823a3eca9c3c11d03924e1c6398b4727162b929c3cf9f270e4e4e59f93918ab22cda9c3c11d21cf0ba47e34f9f823a07242bf90e718e62d1c7cf8ae4a1cf07242bf9387152a456c873825b1e1a038c9c7c35b21214e1e2bf93869bd307246f4938f00e24e14949812f023e00ac011839701824e44828902302ea3b5a9c8d391244a4e342fb91991e0614f412d8adea71f04749c2d393201d37a60e49395271e01c49c293911bd2403c949812f023e424401180c1271937a62ae85f7152637a46f3825b1e064e6e060939981264e5e04a85b2a72b04747d99385272a157414a8a92a72b04748075385a70e4e4c08e8133270a17dc8a7866d23514e4e7d985f71ffd4e4687385f721c54e3e9c281331f654e36786817520794e2e0da8fa09f3f06d47cf53898aba4e1e174915aa70b449c88d866d21e52a0e54182950532283a541cae7051a2a0a9c1c44b08920dbc1cb5381872e14ac1b88634813716ac04d47ad824e00e43d6409b8b52026c934537fa0d644d41ad90faa6fb05cc0b6808b01694dee2ed8540a6f3039c2169374a43b081407380ed0506487412653778c3e18943455375812a030a9b9c04b009e0a0a9b8c4f909ee2fca9b7c5c303460892991c69b0d323172364c5df0caa1b22983c647260d4c5601383df26291a5632393228d271a4c30d8694a6db148498cc4bd26314dae32384790c694da6032801f035512e632384b90d154abe34b92aea6cf47443e6482b8a4e177c32e81b50a811d8634b882a8df71bec3b053658c7e16fc355c6970d554d8e330927c8e771ff439d5361a1663d141649134a6bf00f402084b509254d763ac8822a6b700f401f8ce51ac20b246ce51d3a3a60d829acc2e3227943460da90d0a6af00f401d816aa6ab07fc92751ed83fe47b29a9c22d0b654d4614681a32149490e323868c899311cc27484c890571aac921882a8f271ff43c9534f89d21b029a6c03d007605ca957d2af0ec14d2e41491f906bd4a0e34b92830d554ce60d19338a6930ad41675347857e18d29a2d2dd266d4d0e3198498a6830b3c3e9c7d30ffa1d4299fc03d0082124a99ec1fd0656493a99dc20504994ce632185250b860a340fd83350a6a08943e888130e714cde15982e305b11dde3bb86190ef2202299ac7470ecd484e90986188e8b177c32e81b50e8a098a999c1cf1af94c5e98b805ea66309a41378324a65f017c98b80a6a65b01a403682a4a65748343b7532988f21262993c4b50d151f763ee88130f214c963fe87d2a647)) (q (ReplayFast.packedGroup 6 0x20bc9f0927727914fb65968b3f09de4fb45a3939116494fb659684ef236e10a459f84bd164a0e248d193eb876a14629f4d277098d4f962758b24a7970ddc3c0805ea36f10a403c8b3f09ca46dc5a48b25023a4f9427f84fb16962cb496a882f24ee4f1c32293caa7cb10a403c811d27ca4f2a9f3c341069946de2148079023a46dc9e553918712177432d852727221dac79151b7964a13942148b3f097a46dc5a592d527ca119c27d8521165a498458583d306fe124c0b0840ca7cb2cfc59291b7085212f403c811d1632140c1c484790c8e12441d98ff4a7c73c8c337939f8f9620329b5c09101814bde07e8118885310a495bd2f716493bf637a880e88533bf421493aa9dfb10a459f936b164a4adc77e8b4b25aa20bc93b93e3169219149e3939ea7c72cfc96a92b7273e4f8625a926116164f7e2328518a6d710a49b58b24a7bb04149e2c13102313bf65928429167e4cc49dd8b1907322a541c480bd1dfa046c7f951738c8a4e6a214c42905c22cfc2729173168e193c9e28b4b25aa20c43e893d9166d4f1659f8b47164a4f4427f8b1907320e249c891a4a2e713942148b3f164a46dc5a592d5105e1bd49e98b2d09f62c641cc838922e62d24322939b0d6a2c2c2cb859f0b9a4f128b9c33722e645941a6833d23de28729e9c82f24ee2c9427284c10a064f2441b91f909ca0b8446588c724c212d458584650a420614403836106720cb49e951b789ca13f427f8b2d236e2c629edc1f50af54f6631d85590ce14f5e1048322a7ab068c86053d3943a4a8c57e53d183ea15fa9e7c6a9279b16fc59b53c596961394592865b0bb61b0441987df0f262c641c483c90a8610ac0d880b7017a2a5414191bf276307c417a51b78cc21774293865b07121dac79191498aaa1f8625a86470d151dae23987e10f52129a364c76b26d1199e04880c8885345243648667085201dc9d88b470afe46f48db813320194ec62148667097e4034097851ca33b16942684667885201dc59f914909fe4ec45a3857f0cce46745a4869f166e4f2c2ac811f1bf2041c08486490c69467627284ff16964b5427d8b2d24c22c2c23284b727221484097900ea29310a403b8b3f16324ec45a3857f164a0e641c49149234a19b48ce81331fe94f0e92286aea76310a425f80770af61a4a9d2c341069110a621493b1274a2d2c08e8b2509ee40329d2c5ef27761b745928627275613ac27a8b2d274a2c629d8cb3f276213ec9e153b1967e2cb49e28b4b023a2c949d893cb968e2cfc9c88577201d4ec627292d5105e49dc9d893c9969219149e3d3c7028e2bf41a086b8a78f11cc26683cb27362c2a9d8c833264a12d434985550c8e1a3c313849106ea2cdc31f93b0a78b2cfc27f93c396320e6408e8b2527830e247fa53bf8122030a9dec46507a6110a9ddc5ef2773198436e53b787ae13429dac3dd25a14ade58c8b3f164a0e6495b53b38bde1b8a9d8c5bf0a654ebe2e286a8a75b172c97444298852166c58c86c98d924e869678b4a8d9313949978627164a13ac9d28b2c8b3713d459244298b362a5459f84292742119458586c927572d1c59f8b370aee15648de53a98c724e9e2e284db2732491435446c98bbe149c27f84fb16962cb434c86c9106649845a483cb25d216d42e687ef03f628729d2c3dd09a14e862cd8a95167e2c6405e9253164a0e649d0525381ce031a8efc7930f751e462e586ba8853166c2278a95167e149c3c88b4b0caa1b242148b1924a6119458584fb165a49841e58b371692170497491df2747173450e539b8b961ad29ccc47309b64e561e584c688531b2441987930bbe02f4214838916491e462cd8a95167e19843c88b19248717b427f86dc8f232c9432d844f0bbe02f41c484290f22495c921853ea72707ac0d7538b83e615ea9bdc3cd098d4b3e27884f9259d4de60828118a62b48c450e459b8b364c549ba8b47167e04749c8900ea6eb07cc2bf536b89ee13d45a58b1926631984997c5ed0db9490e2aa9242a63f1e94250531b81ca031a98ac59b1196231c98a807d03e64e7298ac0ef261712d4290530183f61fba222c5a508894bde27a84eb259f4e7c58c51b7a2b219b48db529586d60e5a92ac34115f91bc637886f28b37232c2cd525386a245ea928c033265d126e34e849a8fdb1a643f6522380964e6a90ec2a3243947de00d9314a3db149c92951e7851e49528e1c6a32385475634b91e6a39f1a648ea47458a4e1d128e4c0dd26013c8e32d92ce905b1a948e448218d3a47da40dc52726f51b2634c86c890331a8c9b548138d4a4cc2408c69d23d9202e293931e9013013c98d480783e24c2a264c6990991200634e92f68ffb1a5c8e747fb82620bd208dc04d02351fce2e792508fe31a6494a47e782ae3c8a3ecc0eb24450c1e34e83068a671494299453f8a4e14fa0d2c03703490dde01c837686f300e41bc40a38066028a052c0330149027e019809e814300cc05040a78066029a05fc045017d06e602381b88377011c0dd41b7808e06da1bdc03906f506f602381bc822700d4089438d80920e321c5c04907151b1634c86c48a83149c2a047cf90421f3a382c82d0e091f2e41687d88f4320b43d04755905a1d52390c82d0e411cb63f9872c8e1f1fcc387479b8fe61e6a008c80b00211e0e40587e68efb202c3be473190161cc238dc80b0e35) (q (ReplayFast.packedGroup 6 0x1bd437693fd1691502e1eb9408a7cb05448ff53918b9a480a97fc32b03fa0c1a972c5f10b654b6e3e88764a4ab0c441a646bd84120c72250c2c3165a128435e92e4967f083c1a846bd8c6e186c2728647168e1af45a592db0c8e2d1c3268b370c6e178436093e5105d1af659b85bf09ca13fc3688b2516320cdc17884730ca24e443558b3f10461e943e886710aaa152c264c383094d117e97f845e89432cb427282c30a0e143c2508b4b09921af458583cb09b62d243768b470c9a1b1441792772816125423884cd0282051c92a816ca8172d1c32686c5105e47c408b811505ee046417893a326d22bf4a02c3411f694e8e19383352746473235ec2c3165a12845a5850b09ca502c1e98b250cae1af49528b490b96481419386c5105e47c49e7d36924a91af63768b49256a50244178a1d0dea10a4a0344c985862cb42508b4b09ca4f3c5a3864d09922c2c1e58b2508e6501426344c985862cb42508b4b279e2d1c32684e5164a11cc8f18b490d7a501426451e38c9a18e48f1540b85862cb42508502a79f142c27286ed16924f3c585926128034ad459253cf89ca49e458c83d3164a4ad441786f50ffa502450e5279a4f24a6c3a493ce8943141c34d84e50dd61ba427f86d5168e2d245928b190c7211cc32893a927220f345858b3f166e14942df84a106fe124c088833705e21aac411881d0e9e20143da82d5056a13340d18afd0282478450e53f1822e4bda967c5bf0c7e1aa235ec5cb028e1af457e521b812603228fec2150e8110a631f8b36858710a416193c716964b3c90d842905864f1c5a591fd165a4b9431093b71616483c3238b19168e134c2f0864d0d8220bc0a886f515fa4f4e19891dca3fb486c972842905864f1c5a5921b0c8e2d1c326863723fa4b6e58c93d31649486e21482c3278e2d2c96782c324362cb49f892db16914fc690d8b2d08520b0c9e38b4b27e22d1c326920f08f22c649db85e116161b0441786f52801486e1618429278e486c5a486b906820d348bd521b88520b0c9e38b4b27e22d1c326863923fa2c64a058b24a3fb10a416193c71696232c46385e123fa1b045858831105e1e9437a9411031a062ca03917b143a0d341a892a3054201f4259921aa823147425492bd16494fc621482c30cc64fc446588c7096a1a2c347851d0a3215d4078813b00f94b6e96d86b4a81f0f5c968540da5a2167492453c78cca179c36e42c389ca0b0c9e384ff09f62d2c5968b2525ca4f4e32b8637274e2c2c23283d328122cdc50e85bf0676068c8f78825103a4c9439d91d10a721b041ba858d081a027411453c78586139427f84fb16962cb4592865727a64f1ca05cb470cae4ea4585846507a6502450e86c50c7220bc37a9406a813173c059840ea80f171c19c86aaa3c7478c26385850b161aa43a486c0a7a7139416184ff169613ec5968b250cae10a433193f1096a1a3c9e986c4a78f2d249e394058dee20d4362540382aa12528f4d28909451de63bc8798a39715541c1854a85872c6416191e91696472c97286370c462c94933882f0dea2cdc2df91ef0d562874193833115fa08240a88322a8030cdc8ee51cb963247a45a585e10d320b0c5929267106650045a4939b16161ad459b83c90b8216742cf85cd0a4a1fbc50e81fd23962bf2a00cb1923d22d2c592926727ff20bc37a93fd966e4fee2df863f27914fe623c8490a7eb1d2435553f38bd6152a9f5c19503514c562e885b2a5cb19245a451e989fa0b0a235c36b072510de35592d906090b0e2728429165a2c9428182c30c6e191c5a3864916924ea45858b370b7e10dc9fa846b0a424f240c2882923f20cdc8f44437858610a42728b2d16320f3459285030cca179c3238b470c922d242398b370a4a4ea458586510c6e1a6c29493ef072610dc01392e5099a051c57e927d05ee2a5406482f1017a3b92972c7b90dee201441382b523de4c5457e42c38852140c2f38665165a2c942398b19079a1a6c27293eb168e19449f98b490c724ea45858b370a4a16fc25093f50586152c1c193c90e0f4b9441142c386fe1244319846b0a42124c34d855527f60b0c2668141028e2bf40b083230b621032161c5bf0a4a18e43dd87b90dee4c9440288270a6a0b0c35544a1a7de0e0c1c9837125e6488425482b109421ea438353f3a7d610a428185e70cca2cb49f993f50d724fec2a583b507664fe29fdc3c3077e4fe629093f782c6124a9fac5e70cca0edc1e2854aa7e72c94239869b27e64fbc9798392a7e72c945a3865109ca12a459b85250c764fbc1c1839309420dc43d192210562200a9f7c5e70cca154c2a581e90b014fae21485030cca2cb4592847316320f342728b37096a1a2c2aa93eb16924ba42da85cd27de1ae29f5c4290cca12d434585750aaa1a3c9f88b370bce2c942398b19079a18fc9d38b0b27e613340a38afd26c64fac54a847b08fa02f41c9811f0aa6070c01280c91d4d4fce31f85bf11961eec992853306ea124c91c846d031a14829f8c4bd0ae61a2a9f7ca1d27de13340a39254a7df1eec99293ed8c86068c29a53eba36e12529f2c6f50b7e4f2619b86aaa75707a40e151b7826e0bd22cdc381092110a69d5920f1632166c58c91b708522cfc592838923460edc9f553ab965a4f949f68b19165a46dc59f8b2527924eaa9f0c77d06f54f269988b4b25aa) (ReplayFast.packedGroup 6 0xacc3a9551189fa1b72a87c1ef035d54361598704aa17189c23d868b2a130efc1c055078baa523aa82c38924ce13cc41995038f26108aa80c147289d53fe30586050c1218dc3ac87a505b6128c17084a90d1d53f6174933d26574cac1af54fb85320d7aa7cc1fd060553de37492e8a9eb0a6488154f38326070a3f1c5d50c9a158c3f1925ca3fb18cca6f91fd06454b1e23292c6a9e30f5c1f08380a9cb539441954ef8f9e1fdaa3dd47b106153b62b1853529d219c2a75c5630a6553a63e7880ea9cf155c29954e58fd217eaa71c6270d21538632083310d55516e93186c0a46b054489347e3a4c617e216fc82b036a1f8c3af82de8d030e5c1c9923528b519ee09886810cf60464084c109020e18d2209c57b28261602206c4130b3a1032a6fc2bb04260c8aa60c39f06d2044ca608376a9bb14f40dc54db805a0e02a6cc0dd0f32117420a9492a9af001c05047858262079c17d47358f0a1cd2a6ac59f0b62103aa69c68505fd112e1b48376888b1114225530580923fca3a5c5e70dc90a7e37f874b053d1ca6023803703224c140dc872f0e521bcc2b281a4a9a31e0438854cf80f601e417a544d80ee5132a66c2ad03e207cc34954cba2d20d548a754c98e1a0282a63c3b90731531630d86270929530e2cb85a5081d50a62e79428a9831e0438f54bf824e525aa5ec557186552ee90694b98ede0d82a5bc5f723794c1601b855f0aae4c12a5ac6890afd52ce0f58250a963041492554af874a1c02a56c07b055952ae9049297295316e49e4c6412791529ea2f9002a94b1fa43ba54a38b3a16c412554a187fe101c2d9549f83ea0f143448580a93b120c2448634a8ff0384a3f549b821618d2a4cc1950355525e07c8112885f10bc1c95495810202faa49c08901c2030a361d1d1241a1b0aa48c7710ede47c48e886c2a91f1a74a4687ef0ece20cc361548d8c1a1854a45d25d291347cc181548783d606aaa42c2b305c60b3a962c0412589520e19a9481865228d2a3fc089016951f61e99408a8f71f44338547989d2478aa3bc58324b951d63298651165151ce98e8532a8e30344067904ca8df03740698eac9e5300d401c80371e5151b61d68de4a64303941379321244551aea358a87065a28caa35c33906562e9a935c655250249ac4055469821e00ba94ac3b32529519e32a928127b251963e88830967f08e40d4431f86462cfc18f54638cbe0604a30c41b094d517e097811ca8bb038c063545b8bd216caa2cc74f05a1515e2cf8322a8ab0d1c107927d0c520c92a29c31f064218a42d386dea8a31c3c38e544f856a0ca4182544d80e20ab2a25c20f0649512632686c4a88f197ca2054458c8a1a2a35bc5cd067e1ada051c0d908c64c3c05154438b8a1ab2a20c2e3287f0acc16d543d84120cf418e543b828e475619691d4a8730f142c0543785662012a1ac593061550ce1988810a863178c363542f8c8a1a3aa16c1ff104150ae1028284a85308142d9542781aa029aa12c1a3059d508e2df85c714e54c9e3309326a84317bc1a386e4a83f1bd43575209866e4822a0ec1eb0559506e1e685e508551be617486728b2b1be42ca5419823a4032a0bc089005d505632e865318e51d1605e8744a827198c2a952178bc2485aa00c65f0ca630e29e1c5c527854b7632e81b510564b7416c53ff8a4e197440253018bca4c029fec21506414f3e1e683cb17614f363e88672a74702f42f28260a743047c9498107063d4ade382881ca50b0adc97552798362154a918c5b1049d475e32f92bca36b0f3405e85e5084d439615b8304952b04cc08e47538ea61862250c1e703910b0e2d3831c837b0b0c0de84a10dd24e82250c1bd09420b0c54a847925a2134c2ce83dd0282473458c815106862bf450e92ff25be20dc94d86e916952a560de84a105862cb48728b4b0dda2d1c32686c5105e47c454a8b4705ee0bc49d19130a2f301d41c050e5837a1ba41614a95864e4f3a0ded2b703790a5e1c08492837b0b0c2508b49037a11e426993b7066e050458585c502a22bf43b18b4b0dd62d1c31c82b5086d06f616184a116922cb40de84db16160a5c5a593ff28010a5e3758b470c720a5c57e8147065a2a542c38585093611cc5924a95865a051c3558437103a185c22dd20d0f6a475c2c984cc852f2d1c31c8297064e0cf417b8a1d05e2501c41491f922760d1c54a8429851a0d7a14bd2a7152a0a5c50e82a706720a3487b42978166173c95182090fe607ac156846d031a104c0b9848b0a3506f659682c3169206f45859261052e1baca008b4a852f2d1c9d48b24837b0b0c2508b491bde2cb41f393fd096a1bac8da8b4b22f249e41a8834d163209541e985f108ca11249e68429246246ac1378279250a28741d6845b223a43943cc82970e6206f2a08c13b05f94ff65a382f705e2454a9ebc37d09214e1e27c929a91930cf49eb4243848616ca26fc12f0231128616188c511921284260850f0a1613ec27e8b19164a2d2c9338657106220dc3e891f927fa2d1ca0886a72826137c3e182f70c7a0bc49d186730ce20d7c25584ad03be4e1c380541389420b0ca0884fd27fa2d1c17b82f1274644bc9f39138a8230b0c25093fd168e2c9427e8b4b09f62c64933882f0dea2d2431c88cb118e4f34355832706622bf493ac15124e94ff659284fd169613ec58c9267105e)))) (q (q (ReplayFast.packedGroup 6 0x45caa79c1e329e5152602285488e9719943a556138b964732235c3b308d549060c99240a47b0ecc91e5525aa4a493a9d5c66527555846086809902a5582e19482952c15583e19b8295269652a2b06d3f525154d2631e9348ac174cac40851b589de46d2b04c3430d75581e2c1858729154be60f892f8ac0b17ac2a7423983d608e4157560383e61602ae5c8030eae0b62a68c5cb24091e761dc83932b96105429d845d03761ccc3ce448f81b20fbc1bd94d1014d121e243848f0c69580604494930be203029cbc1d50a6206440d2427b842209ec9cb55ff8b3a1122afec5f1088d57ee0f8944d05f957e60968700ab9f04b4ae7400b80721df4380800b06ed57de072936aabeb169c2d8844cabe74fbc2bb55f18b2e169c12555ef80420e0290ac1f32429025e04c80970b650fde2e283cb09b60fda984c12f261157b619b82f126ca3bf49ec54fd865653f2af5c14d029249a2af4c299280e499693285feabcf0a542fd4bff876a0e525facbff17ea13bc6124bff89ea13ac5ff42878d4217bc36e86250b6509fe14385a704fd09862ec8260abcb50f42e686232409578e2cf9204abc320bc8f890e4abb713dcaed55df904a4c9429c54e78b6e539aaeec0e3277d576e3f8817d0e4a20d2aecc5b929c147b61c4855923d9575e38595c4ab531bfc2b7549b872656a41cb410d821a526aaeac3f12ba7020406680a0846708cc2d955d180720e9c96055cf8cda12c2ae6c3b508620e4a0b4c10502d1567e07384310185094e1e2959e849309242cf8252ab3f04f4acf442f876a10baae5c3b9072d572606c83ef0141571e1f895c581060282ae1c47909ad57060f382f4ab7f167422655bd876e0e4aaddc47909a556e62f686e2a95f0124a5755b7802a007403e55b5832a0afaad9c013003601f2ad8c3a108321172ad7c3f3014156b61b68380ab5701241b493caab5317a42a655a792a6254498655a58246525a046c08d011e16ca004c7010012044aaa5c1e32a951c0e01a8702ab4700d409383ad0e05568611e82a6ab3f00ec074807c885b10b421a85b2ab3b17b43725585888a0f4c22194c30be25612408c3291021566e31c86aa8d8707f436154c18cb20b8c97d925c887310e421f85b284e709a413985b2845703e4a6042238446161c1155599877e1602acbc43b25e9565621e8392ab270ecc21e846aa42b03cc90a4e619caa0d5c7304d9dab26361c1ad8d9cab270d5c1ac8d82ab230244934558b8b56562aac7c04b00c20a24156557baaf6357c6ce82cb19c556360678ccaab170944abf824eab1317dc6a752038b9a187c90153338aae2f726e7c35719c5372e6e58dcf074e37926adcd5b266635aa677c12b024633baac3c0e12b0b02240605583807e00ec12855818106027aabfc52d290d55f606f80d1199552f62948c39297a30aaabdd57b19ca0b1466e557b858e0b246b04d5b83b607546ad4dcb875e0eac6e5557381aa03746504cf38b4216a4221957319e555e6abb8d9503a235f2abbc1df03aa35baabac3b72aad55ce2948cf519da338466f85f719d6106429e8c0aaae301cc03882feaadf096c668556d80f201ec17f556b8bee364aab4c529184e30cc2b18c308fc716dc3f155678a5a3c12ab2d20d0e99558e6958d2705923362ab0c4310729352e2988d4aaabf0124688555d8a5a07bc0d5555b8866524aaacc52927b64e2c74346ff8f921bfaaabc5290a560e5a9a2c65d105606d49a2555387760e02669c03d19a5553e6b58cf5059236ba91fc05f0f020dea914cdaf06b63652786c72f0de53c160f681aa9df3190c29882ce9d83350c69e82c919b53a1e6ac8db106b6366266ac1f505e9334e07f808b24d126ae294887580f201dc2bd414f8f7e4b7c182414b829e052c01747858baa193492e45498a923a9a257d23f095d19ee2cb859f0509152666a8cd30092011c77f8ec9245215142a4954f0f0a1a2c33d868c8f0b011c76487851dca334c66a80491dfe48a42a4954f02121514786923b1d82554c7828ef90cda26ac16482c503463a1c7748875090e0cf431a955583320afaaa9c0471d92334c66a80491dfe48a42a4954f0212492aaa7c0491dfe011c76492290a8a3c34323878524763b9476095571e0a1234aaa4ef99e1a3be4aa78ec0a453011c76480491dfe554c0e3802924520462aabc6472a9e3be4247955585923a1aaa9c0491dfe01ec03b839700560462aa8c47d0231553e3368531135548a603c8077245155360f381c6aa97064c0d45549835648ec0f7854caa8f0aec109831ca757154c9d5854aaa8b173c12854eb8c7653aaaa1c0e326d555061eb84d4a4e718cc93951c38b62084c10a91c2aa7f11cc266553d8fe20ba49e6d3cd10611ade32286b6a7874e6426d93c2aa774fd4360553983461d4a93cd27905b93c8e2938f22a6f718cc26791c506494916354924526f554dea03926524d919be3548efd0cdd54d6159865f0e091ca60ed8728a7c7175c293855d27c504c6098811caa671f2c40e5531904a1fa42fc552f80e20462939c4d907c649ca9a7c657269d54b62b1866eaa571d2494d5529828e3db2a93c3750a65549696f883724b9548e2ab85d324d95486a74866eaa3f4e7c29f551da4ba1634181551b8ce254663e887f8aa2f0a64112534985e24d22936c5bd24d95456a32925caa2713fc9e34753a90a) (ReplayFast.packedGroup 6 0xc94b98c6290dc95cbe41393aeae5b0d4489446198d321862b95d6072c59496e2de925aae53178c92e42119c7e084426b5727a3a21e128e7c335239d16463b285908c33162430c880525be1646418951c8b1316442c45725a8520d12b91c5c706724fd2b90c1e505494ab635085ef25595c7e14c932aa95b01d4a56522b8d4217bc915571d8a024cbab8dc2f12c1d5c661a086ba89031d94182447f82a24712155c2ab280d084623f8481042216ca214c33908515c5e1e6814709de126ab8aca730ab229eab87c2f12e1d5436329950cae27179c2a55689852a5a22b88c2952e21582e178960aae2317642ff570f866a1842b86c0e324451be632986f8acdb5a9c36a8fb6a3ff12048ff542b840a50acb36949303260932b85c35128795c2696c9610ae0b173c0599704ae0f173c059948506be067cb82c28b04995c061d79700ae071dec3cb570181b25bfe98780a0a8c3197ca308182a9c71884a7156fd875e1c02b7dc65f05b55be61d7845cadef198c2a556f58c4618a434856f38bca1fbab78c2e305a15bbe02780510aa55bb62d8824cad37174cb4d56eb80f60712b74ca69051a2b2a987d30f08b953ee19e92748a83174c2ae864f0a813c36a03929729f50ae616d82dd0572011c78681b8adcf15743278670ac87113cb2154fb867253eab72c5550d215b8e2eb85faadab149cb6a56e187ba13ec26a5347805600b49a342118422083401756df86ea027420656dd8b8614cab6dc5270bba1fbaa76c5d72db14d262f883dd0b654d061949348a0d30d541ad90688c2316f40d1856329da14d43089340adb311442fc532b86564cacb0856d78aaa5832b1ac3292c695b5632d8804ada707fc14a932b06055b462f386650a995b3e2f69272ad9b1a743dc87bf100a4b7c2c8830a9dc3454c0bd8ee0ad97051c24d56c98e025362b63c3890ed63c8ab62c4ff2b395b0e2ce85b104a149ce1e99272ad83051c1e6849aa9fb0a64a7e56bfa92605baa5dd4bb21c95af610681c103395aee01f803b04915ae60d8854c87d30fa42ff56b78fa258325ebc5bb0b6e2f5ab5ac46507a6103ab59c02b02a55ac60868152a86f194ca1b56af81d602d2b56c5c90fdd5aae1ac8e9486db0db41f256a986ae3a567e981791d295a9e7ba96a59f8605e474956a3816605cab50c3cd09994ac62eb92b0ad3f0ba4b4ec1b52cd5406e1ab901aad3715742fd569985e20b8c5a6527388ca1122190c20f0641470e8e1927306455a5e26984d50c6616c4191501ba1ee05dc80d4c6998fe31a42ac8c74ad2b158c63c44d98c4e1362b49c401081216caa25c3472895572e293865d036a572aa76c5b729d943a689490e906b24152b48c5b70ac653aca7785fa8e0b1c143e6568f8b2e1694205568d8b964b1ab45c37529d5578eaf18322ad1317642fd56878cc615329bec17301d64df2b42c05f0f3e1172b3cc6630d2159beb3c966f150956a61d795a8ad070bc41718b4eaa3f547c33856818aae31f2b3fc5b70aae548ca7793ecacfb1f2c3fa427f850209fc2f893be9dab3b5420f910eacf707cc157567985320a3457456778aba3192b3ac5eb03820674a87854cace703cc157481f903e16c426a567198b6305c2738c40acdf0a54508566d85024b4c144566b8c9e174c2ae8541273e19c2113c5bd044d59a693695192c19150e2ee83890ed6150ab33c0e5055d59963ef8542a56b13dc95a566389e21b12b30c4f10d8d4fa69a7847309d24fa4417565f85b2097cb2ec7470eb5596e14a94e4acb33b940988ea6acaf179414681fb0b295956275900caca70adc0a384732ca3484c872564f8ac65412b26c65923a2483492e858d249d592e2df863f0a6951de32686390ee21dbc37a91d128ee1aaaa82c5d92a095926b23814b09a6135424083e3005d591e23f83e109a1591601683712755590e0c2851aa43311b490c5631ac621aaab20d4e50c9a0d54b1f4595879a16549d1563f8ac658f6a3d8784a9cb17542db87850ac65392ab2c32903465844ab29348ac770ca42db962f0df65842b1cc5d5066a0a64a605637866a0a340fd936eac6b0b8c8945633865a07fc9b29631a5b2493a415c559105558be0d181fd2a2d58b619686ab103a483432c924f0b1a4fd2b15c4f1028e1b1c362858d0b16183c24d562987720e4a966c295259951f6232947cac4f190c2b1960ca90f173caa29487049d58962f1829523f61b1aa8dd51b0bf553a62e186430ac65834a7493ecac4751943c25621a6de1cfc41453f5a7ea4972a19d4e125b250cab0fc5571055584615a94f9865e53e2b06c2e50ca619c2a31c4f528c516b62d69610abd316e4b0655ab873e56aaac7c0652b1d54f6326953caa17120ca8553e38cb64f8a3b5c4ef0ed54e060289380aa4b1964a92448f874e123aaf3c5b92bd154162dc95e68d870cac361548d8bc2541216fc65d05bd16262c4948c8d9313c436451e78bb2479a9d5c5e7275558762ea928aab9f0ec4ae75309809a4c22af2c3432bc9586e0918112a9bb0754a6e54b583ea52d29ecc64f27b14c9e3759326847303ac11c56198866494ab0bc1ef2b3153ae2db94eaab171664ac54f238bba3c8aa4ac0cd29292cfe0f58b3ea8e3034ca38546f81be51baa11c5b92845485e27c92169037195440d480b8caa202a404c1e510111f660f887d8ac030384b0056158dda)) (q (ReplayFast.packedGroup 6 0x2e149078b6b173202e44788b9b0dd62e7c27c952b29511d4e05c8753173e1bac5cd88f191e2203c5cc97d12f222bea478c3d517311d4e5cc87218baa5984210c82f07ab1bd4a5440b98ea62e7405c8b85283213f45cf8b79241e2dac93397df105e1bd49e440b996f202e45cf941907aa0504bec881d0ea62e7426084e5256a140c9308b5b28fa28bc5c783858c7e501a05cd41909ca2de423983d5028213fc5b583cd099a1efc39387b90f4a1d64bec87f50ea62e74478872104aa2bec32f92bd094e060c0be946102560e1405c84212fbe2e642ff829b06b60ae2390d41907aa05045bc847309ca13fc5b583cd099a1efc393924d15490f563a98b9d28325f54411881d0f4a474439083d50a1a2de423992b5173e13fc5b58b79030a2beca2f94631ffd0f56a0c97d5103a1ed42728753173a0f545ad939916f10f56bea88250f264c943a98b9d0c820f5451788f3067605b49f88fd491e71d4c1a243d58ea62e74bef88f311ea173ca3e80b316d605ac08b8115171e0f541ba848b0a7214840cf844f243246d455282052fc10f562e788f311ea1034208844f243216c41ea91b5034e2a94bf0c2a104995f563a98b9d066e5f52befc5b917315f6627287b523a25f64266847316f15f662c583cd16d613fc5bc934f173d5066bec9419096e4034a2f851cafb35f645b584f516f15f669078b7909d62e123a9d2e90b2e1d4ca068b852fbe5f84bec8b9eafc32e145c78b990dba2de433097e0afbf2e3c5cc85d50bae2e7c5b597df16f25f865cd857709d6158c8de475397325f843a985d50bae2e7c27f8b6aafc32de432f8afa8ea72e3c29292e90b9a28bc94e83272fc22e7c3788b79170a11cc34d864303461d4c57d57e1afc213ec5c297d9a5d21734517929d064e2e6414c9661106e47e4bec835eafc3139497485cd145e4eb45ad8b9916d61b0493197dc8ce30bc431e8670afbf1984373932eafbb0a6495857db8cae4ae2becc2e315f55f5e32686c0afab4d945c757d387864f6abe8c563171d5f3e374939aaf9b1ba436e859729ed5f2e3c9842aaf93039415657c78c8a1ad2be2c3bd0082012c07292f8af670cfcbd9576f81d60aba416c3352a7111fe23f882c8ffb1ff419d81a32ede208a9d3c4eb274d4b9610792e4ae5f1bdcb9757c386ea044424c53c389ce4f0abe0c49308f60e02bdec5552f215ee619697bcaf0f0f2c3f754fdaf0e53f417497c12f715e1e33483012f6a1bbcbc357c1ac4e20343aa8653056e0b6aa7ec30b14f253f463557bf8c721be440797bda3e21bd492797bb8b0e1aaa9a4c6a326912f5e2dc8bd6a7db170c9f654b5878a52d2993c647264d1bc637486f0af4b0654782482d8682054419186232f4a20b2bdcc30b2f6f55945425787869a5e1abdac3432f6717348e657b18ab231aabd7c3272c255d865628ae107122ae2b8ec2b72ec24d52378c4fd0de21ad4b8e861b0b4a5442378c4fd0b2e1674a88862709a102ee1e484510bae109c21180b901761bc2b04c5cd2c115c4e3329712af5b1d0c13257ab889e103abd4c6dd245a1b82bd1c0792f455e9e37d8302af4b167490257a380e211babcfc5d30bf120ae967953310555de62928704a5db07fc18152b18b764ac2185c30b2f3e4bb4bbc91cd0b9a13c417497a32f3e1e1432982b714d24cf4bbb8764af470c2cbcf92ed09ca5de4bd0d2d12f2b16748e6572b876212ba185d72b2f3e194c92e878506165cacbcf87852f2a3152185c5e10b1a0c2c6085795af2a5e7e418979d8eb20adcbbdc6532ef50b3e19482ceae570cb4b95579b86d60e02a1ad1f124ee50d2bc3c6692f0d5e662ea85f8aa4f1554a935797892a12642598380a86b50d4266579589e24bb2bc9c5a508215e4631e960caf1f1a740fe85bd0fdd54b631d952caf1b1f442c8578b877a1262bc4c37509315e1e17b82e9227958ae9b491f32c555e1627b8c228de30e143785783a5be20dc3b486f708e613a436097818b161332bbfc5b105055cae32986392e555df62ae8f22aef70ba416d430b88f20f741855779856e0ba419386530b225dde3ac82daaeeb178427686c0ae570adcb955773840a0a0a1ecc0ab07b2103abb8c55d10155d9605e941aa87f0b94a1f5607ac0e4fd28f3c55d036a479ab8ed7650d69136628083dd09b25c72083c107023d57a62ea95e8ad73179c33296b8a3ff047c94991feaedf1d3c167576d8b721aa2bb5c1f124715da6020803b08215166a2c8822aecf5d1c3c257658c421342185c2b709a2135c272814106161b12bb1c1fd2a495d860da87650eb20b628e5c3c90bf2472c21156ad8212047ab32d6650f4d54862b1952129d548061a09200a4271d34168482187925ab2185d1f30615163e2c9858f24262082bafc141086d5d7615b81472d995d6e2ae853eaeb3193495c5757a4164d3abaac5d5269d5d4e29485771bf15d4615a82d2ae9f13dc251548b8bc607fca4542c18a6a0b04338574d858214d2ba5c5b105095d2690687ccae8f20bc8f89610ae8b17941e487eaade70f34b79531fa63e20c2ba1c5a7049d54768e8920d2a395d0607180c2ae7f0544464573d832a18d283ec35920f95cee3618736a39f0bc432691ceae730bc4b8f520182a24804b4b86d50d7218843118151064616c426b57378c9a5ca294bc5e10792523a214d29708515cd69069610ae67) (q (ReplayFast.packedGroup 6 0x60c2ce88df25d2136c4824c7f8a0e14142728051009612a464088e309f613fc47488eb121a11cc63f80b90bd25bbc22386630b3a23fc97491e3120932062828051009601347f88ff908363a8263fc65b09ca13fc48685db0d8220c43d2974e8f0b31fc31c85b90baa19343c2963d28c220ca63fc5b92fc6566a639c295294a5c42633c5c72fbd314e7208e5903ce070a607c659266d2a064a48947005d10a62148a8102a2303cb708c3989ee13e45f74c0f987a13d49078c12968f11942064429950214042144ae582a25b82214cae5168e10a427a86f118752f7e4ec86dc88532b940a8842897431bac36e4429968e13d40de834709ca2b044b38969238610a40c086eb174110a631c82e908520cf452e4ba18cc21b742d2928e968f06f41a384e5156e25244a381512402470c608833d14a21904bfe4ae5950213949594a8196f613d49078b6c93b3169496849d584e6488a1e7c3cf09991ea624e900c8ebb04e497b46fb8b62167cbb44265a5d6597413246ad90221becb1b44b188e65b52131c3312c5506060c08b4684bb20c40d9c759288106060c086590d5a314c27882b305c60b6c3ac88313015060e1e98465088d060664086ad18a62a045d08c3909d62d1ca00818115ca0d1c0c184ff25564a4c7f041838d5a314c2758183068e083c60781b30c521b34a3d832483671ab462984eb168e0d1c2f78473300e1ee43ac87a5094e0e0c1c48c730aa606c499b4183868e1ab462984732576515497784ff028231cc60783cd07124b9c266418199022d1c3568c53187213ac23989d913aa500417b82b305c60b6c3ad87570eba1d1c93b87250f524af425383a30706060c5ef8181030e062425887b1258206cc14882630b1a09725efc6ad18a630e42758175017a303c27f8fc328be41720c1c6ad18a613ac23984cd03060f1c1e680b7181e17b427f844c95032d1c3568c53028e320415b8bdf09ca13fc61c9401181e11cc1e6943515012f7e3568c53028e32045ef8c7f065a439496f882918cd2f7e15b86ad18a6051c18086e9278e5ea4a0a861b18724e6c23984eb17be50d41e58a818e461d5c266817d05b61efc1ab92df21c9097e2ef825e93b7195cbc149d789b64eba356d0ff18fe1ab4640906f09f6303c61c89db13ae11fc5d092af2f6a2a0287fc6ad190241bc27d8c0f0bc230e432b90ff17425fd441786f5065a319e9b28c66a1ff1ab4640906f09f6303c2f08c390cae276c4eb94fb15021904b91506fab7605043568151174230e464084f70cae1b1476cc82f23e2513a356c4fd21fe45d4add81410de231fc1eb8bdf0b8a0f7460785a509fa1ab4a3d86e5066e1904355881d241a513c8378ba115ca0c4405e8b4705ee0b8c76c547b981e1b3c61c929309ea3f828bad0ff07ba303c2d284fd2a224f1c3138c3918e6470426983892526440627a8ff2a1ff13f4968506f968e0d1ca3d8ba09cd313f4b2446ad8122030c96994930cce303c5ef8c7f01ce038c05b81410d5a13d461c46ad8d5a0d1c5a38ba1065a43943b4872503051ab635690711cd245d4880957107e20d6c89c46ad8b8a1b3427e96a118a61bdc26d882720de43fc1ac86aca7fb03049b593fc9ddb05d4776580d8bda1132c05c7f1168d60262c686c0b00f083ca1096a102820c945a382bd023e0bdc1718fb6ad43139427e96c51872314c60784732d4160163a78590b0070ed41cb450187ba140496844cf8c4e133c36e571d8cba5c72957d61123e6499a265c4ef09951ef629285bf0f7a4d92184d2af061115f6294857cac5b4c949f654898c7e58b23b0c1fd06661d84c01860b2911600e92e86050ec14d562dc86aaa66b154c2a6836f2c51097e9aa81b5266a097ac00c1ef03515ffe15d821306495ff61718428aff75aa436a8fd4af0347443da847309d25e049a757f98cae54eabfbc08b005d5fd627c86c0afe7552cbf8c55328ee1532a52d4a506c547b62ee91ecafdb0ba4bf657ef8c9e194c5a157ed8b6e158cbf656f38d3a5bcabdfc32d2f7d5fae239814709995fa62e79258a5b35fa426648018666200496c9364af3f4f1cbcf56f389de051c1e696f30ece1eecbf5942cafdb0a542ec951aafd7185c2665659817a5962bf4c7bf0e4e060ab6cc5d72db14c062929300ad6f5adc41157e7a21a14c485257e581ca09b4b9056238c9a588ca9657e3ae4e2072b6cc5632db151863f49460a11f5f8c2888513211d5f8e8d8851521094c062e19300a4df175493754658c9a5d64a32952cafc31d2436357df83f60be2becd28101715bce0ff96f2afab5b3426657d1906650c2b32d665094d5e7e2bb91bcaf2b1754363428f851e0982791c5571e455b1e32d96c6ad6352b4079c0f308dd54ce2759398aa57155cbcf44298852501aa3dc32d21c951de1dc946383de1602a1dc7bf0dee4b7c413943aa8c30d542fd54198c42186c27e919d2a214f26174947706c119be32785b90aba19ba926c5b90a8254cc35451d38c9a51ecbac4b9f904a1fa4a824b9d8aba155c6364b9b896a2e66323868e8dff1bfc2b84b8f8bda110a5c2c5d516f313dc32b86c096d7110c5adc3b7072d2bee14a92b0954b0f7428084d0945f56ec968815d2f2923d604b96b091e7474ca2448f181de0aba3a9c09102a502e605c8b990ea62e7437486ed173e2e6cbda8a2f053253945c747538ea6) (ReplayFast.packedGroup 6 0x1a0c33486410d2e0acc53f832703060c4419e82e314ae34ac6af8da91ac229e42df9365104a208c992874f27fe14cc16880fb0f59358617186411e1a478a6a4c18305c636c2662c03d0a5a14ac04880ff005d30de2d085ab050230dc6e44c7f860231de1718183069a368a297c5230a5e284456d81830a5a06b44e8452f8a5e0cf453f4c6583060b8c6d193e714fd31469c1967a986f14a429681e9038d29fe53f8db5030630dc1a6935b2b7d30de0268d0a94ff060c2cc8a7f1f3e55ec8e689f906760cc4bc1890c94ff29fc9018335065221fcadf8a3694ff0cdc4fa83292b7e2eaa4d5c5d30bf5148e12a85230a5f0d2c0c182e31b45148e2d586310a5e148c191928f135606d452bc52918ca18c40c188c914fe274617181a31abd26ae294852d04aa072c0c182e31ae1148e294852d04aa072c29182550a5237440da89d12bd514be12a81830a5e26ac1a88d491b12550c12d8cc4935709542d5863106a20c92297c5290a5a09540e5852386a235ca0c1c9ab030612c625884b526ed12c663b8df88307366402086250b4218bc318862b0b3214a4296852b0c3e0bdc34394cf0702125409b82f500ca38fc25896b52702060c0448115005d12c62948c7f0a46471c2588b4518ca31f46288c370566190c9fd84730cbe4ada258c9ab0a52533c2958395026e0bd40f88d99070231fcab38375096230f46178c430aae16dca54864328e512c62d58599096214bc6b58ddb03460e2492c8a568a5f12c42ab852f18260e246b144b1a38e31ac59e8c71189a52a41598641096114be8e3852f0aae320c5a58c5727f60acc25840a39b8236f46b08d87193636e41f8821d0bee028a63fc2f70b3231faab0d5df1ba531eeab08d4c98ef31ec29481812f6231daa36d46d07620ebc6ef546da8da37aabfec3a5074637aabfac21d24a1577e6f2853d1af1558669f853d1aad35fe6bf8df8a59f16fc31f95df259d5036294852d2a9935fe6bf853d1bb94ebe317861f0921374646e89d3036a22b26ccd5671ba2366290ec1f12ce53746317861f09221a1c17b4d99935636646358d6d9bf237442988d6c9b333664294852d03e2071c4d586250c6218ac30f940d26ee12f49c08df91ba235b46bf8ddd0a7a14c46324d4b9a96355a6ccc9ab0b4216ac2cc85290a5637e46e88d6d1b3214c44db8c6b18ca4ebc2fb8299052a4ddc6f38a7915b604fca67921d245e35fc141853d2ac23772bc1c5ab0c621664191815b2f0526ae0fa89ab05e9478e8f18c6aab7f16ac31895beae934fb4ba49610afc70f140f9857cafbf0ca45d551e58a5207d48f257d78a522a2453c8a7f26ca3bf49ec57a7991e350410e8d3caf070944440887f2bd55da66948d2b06b63492af6c64f2bd951a631785ab0c621664296852b049a059c054815f28d112c62588822adab02a412856a183ca348ab40c1630929132e1e684ca998332cc65e8357198136966b8853d1b4959de2028380acbb18bc30f8498ac3718bc30f8494abff18bc30f92cb027e04dc24a534ba6964d92adfd5eb0645352e6a58d3cab2305840aa809aab135a04638556f878a104a71fc52d0a5638faab5c5990c3e1ad2a52c5990c3e0594902547baad637c2a3ccd6d1b620b2467b546183d2348a9c1c52900ea4e0aa0ac5d32a6d5036ba98c7b8a5231ea71fc14b1c7d50060ae811502ce026a9f1c341017131ee9d785630aae31ea9d7c5292cee31ba99bc5f71b314b9e0b3824c9b3b36746a38d4306aa3502947c52d046e07ac0d452019aae56246a051ed8c4a187c25a8690a3c7068c54251c383fa0ad41ad97a726dd37366b485311b9946be317861f23570ef424a400d801a586a8cfc1052b2135266d18d8906b635226bed56f1af945d61e1857ca1ff171cacd50b18b2e57fa640c28d0532226a63fc6ed25d123be33086eb2a2123ae239947891bf171431c855d2a624eba1eec3dd18fe0184028804b00ce237cb0a86ed11d223bc47588e291df1bb432288ee91bf0f7463f80510096192446f88e3088a1444477c6b50b2e56fa46fc3dd00ce23a463f806100a2012c20a88df275a23aea06846f11d6139c78548df87ba23ec47488ff09521ba448684f319010f76025805118fe0f7446f88e3095223a485888eb09ce12d447788fe9e0f46ac783841b233d42c663f940f07b9424632b972291bf119422243dd98fe0144025804d07ba243446f88e3088a144480688e3241e23ac27488e891bf23ec46f806100ce1054237845118fe01348488ffa87bb241447d88df00c2019c2548ff1017242c41ee88e308de114487f86eb11fe18e49f188e8a1ff01440258f039e06107c8cc43dd9fe202e447d88df18fe014402584a9088a0f7428888eb2662136c47f866f8c7219ba858cff1017223ec46f8c7f00c20144027804b00ca019c7fc88e3088a0f7428888eb09b646e27fcc41508a211bc8ca90e1236214f43758ff8a12313cc4744f0ba362468c20d8f0a9ff315fc8d743dd87ba6032720c5e12fad31fe27284a918fe23ac27e890d096a390447f4c7f98fe238c2728ff8a0df068c17890b09ff312d447f84a911d223be2398e41121a3fc405c91ed11dd3fc62f386652ddd390647d8c81a8ca23ba63fcc7f0a0e1424282801d003613ec4758153096a320405c804b00ca019c47f88fb0afe15749c690909903014402585e9088e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc2d085a90b5618c42948709088e376c6758d6922ea0f9c0ab80b302ca52946998db70646156c22f8c0d01720ccc527455b980e29341998b6888bf00d41d780d3008a155c2ad845f024e37540bd85091bb11c26317861f2aea12520a2c0b70c5e187c6e980bfaaea1c4c24a4087816e1d740a28d2f010e02fc384871382c238fa384c087017e37941d283831b8a33b42d485a1016e111c294852d0e122024ab087131b4e55fc1648d648e2714a44a28041235e201a384c045016e363cabe87090262344a384cde503be00d46d3812500be1ecc6f385152b9e377a05fc62f0c3e0a9409a848b0e2a02fc29583bb07020f9cae987090e26525412a8db5070602dc0208cff1356055408a809b00ca189430f82ff0a2e1a2a4d5c5990a52360c6d796a11b4a5ad408a8945135533fe24580bf0a560eec1c083e72ba61c24389949504aa1c340668033008a01042968cff2612348c0d58d5b23da345267fc045016e01940e691ed1a2a03f44d54715817e14ac1dd838107ce574c3848713292a0954386870b019a00cc02280b70a5214b412d87151afa07140f381e3039a36bc6b591ed059237ac2458cf48e2b18bc30f83a503be1bf438a8db5008214a42968d6f19fe013404d80fd0396337a67fcdb50082335c08a809b009e33fa6b7c12126f2055466b471582220a962898494817f36d405f8c8d02f6143465240bf8c5e187c2899402810f0efc04380cd01a235bc6da8d711929021e29583bf07020f9c043870d2ba646aa043c62f0b561664296861f1af602fc04080871ade36d4646815502b212541278689300255ea05fc2a50a560efc1c083e7017e1c5438580a1235735bc6dcc6250a52187c28b85130aee4f6c3474d6f8a560efc1c08ca10b5214b4a04816502c260046b74d7b877e35c26b7cdb919da0b2c6b242a58a560efc1c0825528c235bc6bc825b1b1e07cc2d48599081e03a4a0482a49adf0954a3083bf1b6a35c46b780331926096c64a4d718a524e2a6b7d1ab04aa51841df80451ade49646b881dd23da144c6bd52598a524f6a8d5c25b235547b61d195f8a3570efc31285290c3e15ec2bb93db271607bc6c18d5d0592338424585170d1d34be294852b1a9e0eec6da8381191e0f9c0198081019a028438687090e2602fc12a8d2f28c234fc12d938b1a8134be0228d57074a34bc6a8848b19b633ec0988d43024a07843804d2f8c5e187c254849527e233ea0a2cd2f028a354a697c1450eba02dc2278d2f1c7d36fe0e38d5a9b7b29541988a269ad302dc71f4d2f8b5205940b08dbd19e245d4a04852d035a0b2c6b441458b5202dc22783a10eba14b40a28dbf1c7e055c0b281611a5e33648ba9409035a0b2c69351758c5e14ac30f91ab070138fe2d485990a56103c1c08067235e374608a89aa9b7f34946df80d3191e02041f896fe9b7f343c67d41458b520e0c2d080b7089e111c0a2862f0a560f9c30f8381077a125403380411b7e500408a89ab1a8d36fe31785a90282135c2d586310b32187c1938323240a36fc5b8814717f936fe26d833116cd05162d481410706168405b844f088e0e8406985ab0c62166430f845d0f2e1f040a28327064648146df832d16a6502419c8a269b7f13840a38b70828b034c043845d02f61e5c38580a10f821e6438d80b7089e05146df8d0b1b7652fc9f88ce49b7f18bc30f8dbf2d02323a6dfc1651aa252fc0b38cda828b16a42cc852b09160ef41c0840f09ba05146df81650a46336c08981311ba136fe6a385091b7d37460928d429b9314a494a4dc19bf24cdc6f34db58a560eecb3b4da39bc6106c6ec4d499a32345424e8d10825f04bc9bc4d0f809a04146a44ce98d0615da632c41d083e374a3aecd0f18ca33a43ae93ae9b332f340a38b609b13012ca0b4d738f5a300a662c04b19893586294852b30053526296852b00765fda65dc1e504da348a63fc26f26d531de1f880a698cb0444b2e468983ea1a248ba4c5182aa03f4026809a986f190c3208a76960716ac2cc92e694ff36bc6b582c51b81295e06780db197527462d585992da926ae01e959091bb00f4a0047ad8ab2155c0c0452399f612c60ba8cae8307012c027828881f714a407d8b45167a060c2aa8a7f064e12c45a885bf26ca20943f48523051626ac5a545238b56166407d8b3d09622d440c1855514fe0c9c9b28825264a592c0cf8523049a18fc2df853306ea18bc30f81670931148e07d8b3d09622d440c185550c7e14a45a28a23282a2d2a258c18301f62cf429692031446600462884b103463572258d20301f6288c14c8b4a830714a407d8b45167a060c2ab8b4a830703ec59e818316a2480c51184b1034635aa258d2030a5a06b20c1c0fb167a16fc31f84b1064e4d9441293252c9614cc0cf85230306553a291c3750b5216640b38df1194e10441f98b10896303ec46d88dd1b820cb4adf8b0281f7352407d8a7f18ca148c19e8c51096114be294852d03ca071a291c0fb0a46060c294852f155a53f457691ed295a4e2a297c0fb18ca29fc31785290c3e0d1415086ef096215ec34183bf092112c6377818323d903ee6328a7f030614b463f80fb18e22eac19e81ad13a22a2a07dcc65030603ec8f686ef096103ee2978555186e31dc6a48a7f067a55742aa8641064e060c1718d5f01f65f5c0d194072d6e31ba07dd55d0aaa) (ReplayFast.packedGroup 6 0x7346df407f813618bc30f8495022a045c3ae8db50a524a5422f8c8b195e021c06a80330a521d741dd92952abe14ac1c083e71b6a0104296804b01ce00bc03e807f039a0292258c0db01aa3252052c1210149117ebfe8dd50762376a090c12b1a29029637e870b0142322a04dc75d014a1c2404d8caf0dfe1fea04dc087030a14843ae86ff0ae21c2438a80a5008216842d4845f024204ac67784b11bbe359c68a804d01360ecc2238dd52802106c6dd95bf0ab6068c6de445f810e1d7437f85710e12078c052946d08be1e0ca068d5a8f071d7437f85710f06011437e870b0f5e1fec67c47afa7ba18bc30f8d131a2e5754645815b09291e0e01b80fb0976056c6934715808216a42959409070245d403381152802274493447138092011c6ba47098eba012c04d94cf014912c637682fe814b1d7437f8571014a12c237fc07b00ca026a2b8c52d035512c6b0d8087030a15c42588cc102ba32c2258d3f1096115c6b0d808703c615c4a36804508be1bfc3848d371a72349c0f0803725821ec4ae74709a8da021c2b881e32c36117c37f804502ba056c53f84bb03c24b043d883572b9e36ea37fc0451b4e36ac6d78d2b1abe076c0ad80370dfa325c38595d48ae304ac0948da8897700dc0198c9088bf05d4043439d839a348c6ad41e381ba563207dc035006e3372052c75d0096026c8d793f11a3a02941718d06814b189430f86910a5202945a087ad1671029668a866d1a0d028e6c7835b1b4d026e020862f0b3214ac30f8381092a0f6408a9268810f1d74294845f010e02940f1851501f6028c1d98715013503ee28a8517299e026a051c5150146145c04d40a3897614b4025851501f6058c0b0958b035a189430f869100821664902852b073a0eec53f81150a1e00bc9f8807f1a92028ca5e9569066e156461644bb8a2a03ec28b809b02c6038c0b0958b00f60aba0f1c08708be1d7407d85170e2503ee28a961a814b117c04385150eba021c38480870a2e117a043c45f010e1d7465980a501f6051634291e481f71d7422f8087196603ec05283bf0c5e187c0a2857d0d0612520a2c1ef1d8103ee29580a5077e0e0402580410b52166429680fb0976103a07dc52b014a122c6a883bf07020f9c2948db50e2a487c6b88c8f0af635346a18d410f06073402483a3025a1eba052c04b01f60eec07381450ae25dac2458d510a521c540a28cbb18f6078c69e8d570c4a187c6a186910cda02940d18c608ae303ec317861f0a2212520a2cdb50c5e187c0a289ab092905166da8c8f1a82035c2d5859903c60934bd38d570a521c5429583bb07020f9c6a980e71a7a076c02085a90c5e122c66280a51a4a135c6a18083026e0284917870d1a7e31ec39881910372299c12a84c52c32355207dc1e3009601042d585990a5214b40a2848b1aa203ec9008c5119f603f493480892f4e093453d954d0b3214ac63d83b307b20e0207dc1451a9e012c020852d0a5603ec06c857081f7078c65d80e5028a331402580410a5a14ac07d8571991e12ee044802f01fa33ea07dcd3f008e122c6a88d571a9e0ebc69e81db006e03ec96087b10976573c6a144bb83e246da07dcd3f0322122c6a88d57025a350c0f892390766353463d837f1a4a020c04e85a90c5e14a46a984d707e22f1c050816f098a57fc375870d064e03ec3988bdb2c4a53720a2c80719b6012c020852d0a560384044802f01ee051409281271a8635441de97c5070235049008570828b353c0f1814501be350466d8d3d05963b043ec8d46828b355c0f18d3d03b6353c1d78145009614ac2968041011200bc07b870319b50516024814483c7355c02580410b521664294852d0a56293c6a783af2ace350c0f08c0d19b655fc8ba8035024a3504900840f01be0384044802f01ee31446a881e30cd21c0c4df87ad1345078e1de8d4f1a82037c9008d57075e01042948c0709764a5403e8d4d03c6012463d86fe98a3350c6ab86250c3e12a43368691180d3036ab38d431aae293c312852d0c3e122c6628d510d2219b46038b3f251e05ba603d2010301293eab3852d149e085c0d64a4f9a86078429487151a9a0e94024852b07760e041f38db5191e02942458cdb2afe04946a087af81ae4942052c52b07760e041f38db5191e18bc30f8d51092a33146928083014a1c343d795ce88bf117c6ac49ab8916201e020804b19f6467c0b547b383ea48e23c1c52d042e6004bd3457187ce353c6ab83af0b5214a406f81df08c61e6438d878302260484092807d1a86555c0f381ed18f634f462f857103465024b8a4715886248f2384c3bf0135117ea2f8d20813716a431785990a56187c04d40bf8a5215da04dc381092a058420740878eba021c04d875d016e02fc389862f0c3e12542948415247a31942848da2854b379420d8dda817f18bc30f82a50eba36d405b804118a21d742458529082a48f41dd80b70a1a352428b8db91ba2013c6bf8964813714a420a923d1a9a106c6a78db50c5e187c04d849502d652c467d409b9b6a010467d8115022e02dc02693790135021e3ae8087017e05166e48d4c817f1d7405f8145016e18bc30f8d11009a374415241458a560eec1c0852908ca48f205fc0b70eba18bc30f80bf0eba051405b85a90a560efc1c0852d0e26502471f8ceb300205946b182cb1b6d051605b8713028a)) (q (ReplayFast.packedGroup 6 0x14b42958d888243322c02c80870242144c67d412181b201646a785151bcd03ee2d485990821021e0048375275d01fe00483752cb9016e00483750c5e187c289849080b3035402c8c8b01aa016403f95730136329c0678c871976324c0528c9f0a7a021c025919f00b5021e0048529007e266c2988c9080b7035402c8c8d00b2035403f80cf190e55cc64e826f2c3205dc652405981ba016403f81e30196371404480a280b301fc29780cf010e03ec6b08cc7001201fc04d8cd10a5a2cfc65a853100b6016465b853d024204cc2b787e50e56487410b9396826719a417b4121999a334431285290c3e1a4465e866d18c103ee0678087195e0f0400480cf010e3584663836900fe026c668852d167e32d4298803b00b6032c026813325f201f465e81e5196e14f407d877f06f103ee0c8805b00b21ccc3e481bb05ca15ba052c4310149021e043861f00120dd40258cd30c5e1262043c08900fe021c96940a58a5214ac5ff408780fe02242198087019605dc69880a384de0302043c07f0196021a04dc3c31ae1021e060826f1b8d01fe2588a57009600ec044926900120dd4317861f022a1262004c0870eba01fc24580091b6a03ec2588145024645d41f380a30e320034089809b01ee4f1464540a3810e0514091875d00fe00246da80fb096215c40518555006a0294a06957902421bf41d285111bb90296004807f010e061407d85111d0d026e07d808701363252051c08700fe03ec0c28529014602946748e86814b028c04380fb2451028e03f80090d1214446fc400d8e161c64006400981f61d7403f848b22ea16a42cc840f0dfe1c2438a80091bca365438d81dd1b5d002638a80fb014600240f081df1b05028e38a83af0145002638a85a10b3203ec3ae807f091645d42d4840f010e06142948e87001201240228507252a110ca498cc6801305143ae807f0dfe021c38a8599091645d42d4840f024603ec1f381850e26029400487af2ed11c562cc87090dfe1d7403f848b22ea16a420787150fb21e0c38dc71b00920e843d847d981f614a429681cd038e55e23d8c087028a048c0528d391a1e34723c1c7150f060e84024807f027e166407d87090dfe1d7424591750b52103c043814502460f9c1de8041016248bc2ad80a5001234a43d7cd0f1a051e0e38a807f027e166407d87090dfe1d7424591750b52103c043814502460f9c1de80410a521c6c058922f2aee002494a8d8a8e371d7403f83bd2aae376a004c035075e17dc23187990e36002238ac07f027e166407d87090eba122c8ba85a9081e0ef402085291b1e37940ef80b1245e35e40238713074a4a546e94713810e1d7403f848b0dfe16648ba85a9081e051409180a51a6a343c68947098eba01fc04383bd030a14a42bb86832ab1028e04380fb01451bfe07d808701ba036c6c74571aaea01fa0a2c75d0a524a543ae807f091645d41f3808719e233ac2b88ced01f6338406d83a10dfe118c3cb87c109c61a9c2cc85a9081e0ef4020835b19c6339c67b813f028a1a1c37780b10daa48bc67946ff81f61d7403f848b19c214a42fb8cf719d233d22b8c08701f61d7403f848b19c215c467a868906b6338a2b8c75d00fe122c8ba86ff19c611b42b846ff81f61d7403f848b19c20d6c04345718eba01fc2458db5010e061402085711956012c0b5919f19ad15c63ae807f09160ef409f8041245e337c29e8c8901f633848ba83e70b4216ac29480b72ba6096c141870d11321cc403e94dd03da064466e40fbaafe16643ae807f091645d42d480fb081e144425b84b5259651e20e7d4512b8903ee2b8815f0eba36d403f848b010e0104317863101f61c240f140fb8ae2057c3ae807f0916021c37f8cd901f605d465540fb8a5a2cfc3ae807f09161bfc66e8db519da03ec8ba83e7077a021c65d97c519be338c02381cf0252555c67583a12d911bfe2b8815f0eba01fc24580410c5e18c437f8709809602249348a95021d1bfe2b8815f01d614b459f875d1b6a01fc1de808700821bfc97c870902ea14b459f875d00fe122c0758041077a4be42b8815f2ac51c2604381230eba01fc1de8cbd1962332c65a81d92aae331c02483a101491bfe0268087195e05d467c457181d614b459f875d00fe0ef402085710dfe4be40268cfd0596342a37fc75d00fe14b459f848b2af515c63ae807f091603ac1de8087008233942b8804d25f2373a2b8c75d00fe122c66b455b8a5a55e459f8d5a8977039463f445fabae1bf2006c00d01410486a068712814b03e4381407f8eba14a403f83bf014a36d437f857a814b01fc317875d0c3e125408a8117014a0efc6b881191a050296317861f092a045408b81190eba01fc1df852b070255742cc85a9081e12ec05280871ae212c41f3852902424a5422f855b06b636a22adc529243e37b225dc529039a15ea22fc45f043a33f222fd55f24a20e8c68840a580fe1d741df85990a560e042d4840f0c5e187c24a811719161d741df8d71192a021c02680a511ba0d6464d40a5810e1d741df8d71192a039c96281f501370d6c64b407f8c5e187c24a8117022a04643ae809b077618bc30f84950a560e046da80410b5614b403f80b7014a06b47cf9401290d029604385290eba4a5422f81212abe36d4645875d1b6a12ec04380cf0a560eec1c083e70a5214b4ae9870d0e02) (q (ReplayFast.packedGroup 6 0x26c40d1854700d600fc020806d05f61bfc38490ab07e642a2384c06b007600fc03682fb0dfe38da2e0c1210a8e1fec31b87090b821ff48f7881d23a2208c3e8864d007a010424984a90e2a19cc42b920f0e25215e384869910ae17841e4926711ce25840fe83310f79215e45887088ffb1fec31b81210e2a1ff44be91ef0676068c411874f290a22ea3fec03d00760104249815102d61424add47fb8f62048429185c10e121c544ad898f0c72501c3f6c81d0f0b474495a47158a461c242e0864d0a8e1a6438a84e908e64ea44d885250c76234c362943710611c5609085230b82151c4b089710c7622d417482b309b61ff2090c5230b82151c38486bf00da01bc09086ef0b021c543f684db11d6215a38ac03b0082463c73d83f32375048629185c10a8e1c2435f80150026005c00c806d00de1c54377858110b61e149078941150204844a847858ff6260c3c2898e90b719341f3806900de105423788cd0ff61fb43f2885792c2158c4b347ed9362158c4ef47e589e61ec431b803d0082124c23c85e1007600fc2e2953b064e5b0c268850926991c5632688790e2a217c31c920f10ae178442d84f3066e54ea3aec63b0c9a5194a9684e9101e1bd44eb89708a4700f4020849309521f942e087090a4625f4b1189828a471d7401e8041092612a4324849908e217043f6852310c51d7601e8041092612a4324849908e21f9438485c10c9a1d743f689a112c21a248f497588fdb1c2431d87ed12ce13a4a9e88c68fdb18ec29287090c9a1a64a32952d09d22034a8688b48ebb1c244be87fb130618ec2ea9669117517064d4896b0a8e1c2401e803b008214942e0875d13d619243f284990302262423885d507961fb4274934f105e49dc2668523028221cc0b881fd068223f23aec96b0eba151c384801900da01bc0c085810baa236c4c4920f12960e4c1e48451291a4fcc4e248db8796136c9f445478e1200f401d803f008201b403788db124e151c4d448db8e12236c46ec91d0d7e01ac034803d007600c400c804100da01bc249840d089e144428284650b0226844b083930ade39e484791bd1eaa46348d1812301aa15b4ad548db8e1200f401d803f008201b403788db0a8f124c20685110a0a11942c0940f0a8a4b848de45458d7e15142a348db8e12193499f84a911b62034a96892091b7245438491d10f42499c487920f123219d495e48cd8076010473d918f07de46ca458c8e1061622c2436cef923d5201e174835e8ff7260c2b1897c8e1301b4037870926be27bc4f287fb100e24cc2c08865807a00ec0208493081a14442828465281e26542a291bc900f1c244f2806d26be01bc2c089ef0ff627bc035803b008201b446d82fb05ca450472e83f322a91fee035806900da01bc2b192fc8fcb11e401e80410fb3192424c47c98a4a4c4210fc21f21411c6614587188f6300f402093288f5f05ec7c24783a07e0b2c829477f85e20b8c46647098f5e00543ae85ef0dba00f402084930efe01a400985150e12030c90787828e13010401d803d092617bc3ae87af0dba144420685150dd201b4035935f05fa005408c86e50efe01a40098019007e01bcb53816b02e6054c1a2847925a22a94102859d07261c2412693ef04d60bc44b589270302271427a8ff88f5f005401e8041092614243bf801309fa1e0e0a993568eff00f402084930eba49f428394208ebb00f402087338c36189c24c472ba08a421c29890768e3753fc3dc47198b9e093238ac5bf0b8e218a389c8bb05ca2622384c8b105ca252a37fc8d305ca27aa344c96109d225f233ac91509d224622d5c5250fd61cdc9b745719dfa19d22b7d2fd09e625022a3c95b09e624ea2a2c54509d2139c4ab454592f213b449b45238686148a297c2b50662581a291c2050b9a560a258c04f009616c42d2828886f313dc27c893884f713c427c893c84eb574c20d930e84db011c02293051f3a3a8c13a827b0a46387c1bc84b12a9648dc7c9900b0a5e3ebc10e886d10ca09b42988ffb08063fa2297c0e52e4112c60228ea3260a12c47fd843181ce10c2258c3790a46387c0238f9d260a552c91b8f93201609b44d189230a6212c4bcd8fe886f3148c70f8275008e3e7498285cf246e402c1bc83b509623fec136892286f309d42e780451d464c14bcd8fe90a5e3fec07383788a5f4c140238f9d04ea48dc80585cf0a46387c13683ef1245148e0228ea304f6561a258c3b507663fec1f78fe884f70114751804704f63e7221fc3b32f3509d60228ea3008e3e7413a827b84f23f8213ac0451d4609d40738ffb01c2387c0728faf00e6011c7ce930503860724a7981970a8a3e4c126900b043a21b4136c26d0bee3eba13ad305008e3e7468d80451d4609d413d8d19087e488a13dc0c5004e009404980950a8e5bac1ca4275808a3a8c0238f9d260a346c68c827504f610e4061426d808e3e740228ea304da0794be44431876a0de6218846e83c705ac0b68247016906ee242848d0c6905161648f428243158c3c240a5814a461420d9180814b107c20e917e8137048402c807f02c2026c6a780d30289026e02c812100fe05840dd815b1a4a148c2968b3f00120dd40b0809b1a9618c40ad85ab02ce0c8c6a385990c3e48142948cbb014a31ec05c833118c506ee090807f00b205846a080d1028b32cc099c1150076) (ReplayFast.packedGroup 6 0x216e034812100da1c4c15485e5079201bc3ae83e708de004c0628411007a00ec01f80411de6380475e8e8304b23b4421383f5043a0b2c166878f283e21e2389c85b0822277c2e2943311f201a4090806d055a1c4a42fc06900de1d741f3846f00260484062803f10bd216e034806f0eba0f9c23780130242031401f845104ae216c42fc0bd1d79216e42d812100d200f403682ad052a3cc242dc12100d201b4164885b055a0a54876485b90b61044090806b00d201b415682ff052a44644d886850a62445a42dc12100d2010403682ad052a441a12bc4510b7601a4037875d07ce11bc01e803f00821a5c32082570d561aa442483f3216a0b2c7a34849807a00ec01f8e0b059638ea12cc03b00823bcc1f98e0084af11442dd85e5079201a4037875d07ce11bc01880130242031400b806d104a20743c987e90bfe17e42aa8259084a33241c197452e26095c0e28ec684b311442dd8121002e01b412c825b2e8a070c6bb475d8eba00c601889e5024201a403682ad136e00c409088ab082227d4a54881d241a204448488250e7600ec01f963710b621fa3aec85f10921d743bf8121052a227a42fc63d10921d742088121002e01b414a82f1114a52a441187d12dce225c0e188832f7a5b4242dc33d049121263ae828b024200ec01f8c8110d60924424841113be048444d803b007e50cc2da85c5049a1bec4904849867a23e23fdc5552da11d76208875d13be0484452806900da0ab42f6806b007a00ec009803f0082030427f877f24e60bfc4f5892b05e216ec87790951e5a43ac7218ecb05960fbc0bc8c728ebb1d743bfc6610dd6490a3aec3370c821a5c090806900da0ab403582ff0eba06041788d81241e231c4c1835f12ce1dcc23994368ebb0cdc09094a9105247e43ae889f05e20d7a3aec77f2c1d1ab60e196d08ceb43ec72882212149178e178915a84bf07fc12f45458c8650920a2c14522660b2c79e40a5814a3bcc77a84191de110469af8031024201a401d806d00de104437488ab136e27bc4f282ad0b02176414a85632d22219488f8e4f07e624ca208c12100d600fc036960905fe104444a889f20de210a208c1212c124cb4036806b05fe10444d4886305e20a34879441182425824996806d00d60bfc208887305e221ac14a90f2882300fc9a842fb8b8616aa018c12100d201b415680310a8a1ab4180867508220a54090806900da0ab42f186bf007e01041a5909921fa0bec3fa875d10c61fec460475d8b6e14c4b4442fb8d5a19d42f191d10d860bea356c12100d201b415680310a8a1ab433a8411052a1d7401885e310ae53044244857864e1ff632287fc8d5b00c43ae86450d5a0c9c3fec6ed0d711ab62088675052a0484034806d055a00fc356909703461044b1c88c08d5b00c4356834111d91ab62088675052a1d74090806900da0ab4018803f00824ce437697e688230484034806d055a00c433a85e30d3200ec01f804113421ab447c927110d60cd40fd85c32672068c64097e71c6a426c84b85ab0d620fac1e3841112411ab601889a1024201a403682ad0cea1ab42a2886a8ff70cacbb1475d8ff61ff43ae87fd0ff60484034806d055a00c433a803f24e2473c43547fd8ff60484034806d055a00c433a803f2cb61ff44769271239e218a3fec6750ff6596c18588c08ff719d43fd97290cae25aa3fdc03113520484034806d055a19d401f88330e761fec47e92712c6e21ca3fdc675105e47c440847e5858e3caa3aec64d006219d447c8689065e5ed443540318fca0484034803f00da00c4156875d214900c601889df052a19d23f2c03113be19d414a875d0062277c0908069007a00fc020806d055a3cd416582c906be1dd44d887e90b6e5f9c2b747b187e2441a3aec6bf26be1bba344c2b5291519d6090889b024200c445288950cea068c3444675824201a403682ad024200c445286750d135ed4421467582422254321803f05325c3c85286ed113d15161a196ba828b0b140a242fb82421ff44214031807a00ec0188019007e0104036806f0eba0bec3d8849326be151433a840d0b02113c23285110a0a423c1c991bd218a39e47aa918d0246468c0ed80d52b5519d601e8041092612a43ae82fb0f6215149af87e5124e519448e42fb85f6191c31b875d0fca00f401d803f0082124c254868926aa0c9c2a28675124e1bec8f7954510e519d6323946511b9151601d80410cea2d1c2a246898fca208c40e87d123a21fec326952d0d125d623fdc7e50baa25ac9a7898885f7191c3f2803d0082483c24984a90ff6207417d91d110ad1fee31b833726a91d763ae94a90fc91d7640e91d1007a01049af875d0ff6483c24984a905f6215e4b5926712950bee40e91d110461f443f286bf00d601a4036806f0c9a5d64a9682fa8ebb4d7c3f285d511b61a9c01e8041092612a44b5875d12c11fee40e91d102422244b9b89888fcb259c090889b0bc61fec34c865711b6260c907894713421f941e4926710d64c0441947fda51a21223fdc7fb124221ac2e789a10b7e1ff432b89668ffb1904090889b0bc650cc9fa88f9064e0824ac147fb8242226c0fd833723de0a34b1089a08e2b0cdc9fa4713867a5aea384c2b30f911bfe282840c8b834bec363456f8baa17ea2a3d10d07de3942291c5d524d90bee2b7896082434d7c09085c10a46)))) (q (q (ReplayFast.packedGroup 6 0x252e2df9365263a14e24a3c4fd281d14e601b80390c7e14e2009c01328d125060098e6888ff004c23f42118026084249dc01329f524de009937c9267004c90c492b80265922493c01324e9052e009814a9247004c9bd4921802647f248ec01326d924660099318922b004c8e2490f80264a1a3a0c0130e812426009926891fb004c917402f802600ba03ec01300f91ec647e87b122260fbc88447b187e61ec247ece4b1c920fb472348f9ad8e28f21f2c99312ea254cb6389cc843b398c10e90b2813302641f248ed8c5e5e240044879af2221e440648eb8a4a190c15988028c5b18bc313862d0c425ab2473d7e126a9003606a800c91c30cac8e148dd8d2e319a3dec6970f79234e2db96d8912316dc448488b8b86222a037c45100dd233635292e4918f16fca4448c18b4a4cd245dc4eb23ad22d631c924c90c718ec4314475867243fa051c0e501450f3e23a83ce916304dc09c8692817713d405d48ab8d3a594a2cac69b0b292296012942a913f195cba7489b841a59d244bc35b2035184631e8610912b1a6cb2b48918ba64b32445c3292c5d0b3e15a82ce910f18eca9048838c7a5c3a43fc5bd2a2d21e631e950c90e718f4a1b486b8c765902432c64d2c79218e326963e8b5b16a42d6485f807256aa42dc04f2b1d2126310950a9087004c1e281f3261900661f7800b0e1a0284003800f0031208637a91f1056a53842c383028fef11cc253941b0f261e9a3eec1751d411e56bac936729d51d7648289ed0616235a389ce3121060fbc83c46fb825604a433946af9c360fc47f346ad9fe6106c7fd46a980a2012c8428eb7083641fa2d5c465277a1114b0094c28a8f0414a97936a8a7f1e543ff445f81ca4dac06183d304e5108e019845e8823397c73d866d1ce90fd61d3803901ba04a437e42e593ba173443442cd80ea01cc2bf42a98ca2175c1c4855d04b314fc3ee842284af11e4a0195ba84a3004c8df9214849b191c24a420b874e0ebc8c141c5aebe56ea090c5d70fd21e4c22891ca815b1f443ac865305ca5e4416c85552d7101be1e485d7084501b6237806b8776124a034c2b305ca1512020d07306b644f201fc5cf041602b4126403d8c8a15542ab868b0cc602e201dc20f050100c6009807d25f207cc346401980720fbc00bc3a7279500562cb85a704a1004e2088121002e01b4018806f0aaa004c4ef89b10aae1ab44e54013807a004c48e803d002624840908887052a01bc034806d055a00c401f80410ac65f9c3758926802701bc090806900da0ab4018803f008201ac009886b1086218c14a85632fce1bac439401380de0484034806d055a00c401f80410026226c44a8c810ac65f9c375889e8027004c2ec864100760104af3844f0819004e090806900da0ab4009875d018a005400b8019007e2a044d08c81034602f475d406f807a01bc0e2892100d621ac99c89a0838b01bc01e8411014a24ac0358879267226c2035c12100d201b4156803b007e01aa052cb9f295101be090806900da0ab401e875d082200ec01f88a51136222c44386410bae54dc421806b8b9e1bec126403d80d61d74090803d1116251c2088951006252a441287e90dd6252cb27894080d70484034803b008201b4035806f055a151a037c75d007a251c0908295111501ae3ae803d128e0484445829500d2048403682ad0eba01a403783e708de446201ec12104ae226c22885d7082222942e283c900d201bc3ae83e708de00c400b803f00da0294272803d055220943c987e9084617e41c1855504b25c4c0e288970a7a424a01ec031007a00fc020806d00de42d47a382c9227e0b341fa806b25de15ea035c06b00da534a1fac031024201043ae801700da461c3568121002e0064020806d00de07141ca889721ba14f48bf42cd80821b548c440a58242095c44d845100d201bc3ae83e708de01ac01e803f008201b405290b51e8e0b2417a913e814b00c4052812104ae226c22885d7082222942e2806900de1d741f3846f002e01b415488250fd217e42aa86ac8553171432086ab0d520fcc424425982420aa2052c12104ae226c22885d7082222942e2864100d201bc3ae83e708de004c062803d0076005c00c803f008201b40e28395112e02941668259083e39c47a690bf21c20fcc1fa42598242095c44d84510bae104445285c50c8201a4037875d07ce11bc00980c5007a00fc75e8e8304b23b1c1fac2cb0d5e14f4a9842cd8822048445285c50c8200f401d803f1cda3d2c85d83f305961abc41287e90bf20aa6298889484af095c2e481fb07ea0f24018841102420aa422889df0d2e0cec8f7882510525b6c8fc89bd278e1bac0c082f119020d7a154c069024201b438982a900de1d741f3846f0026031401d82cd10be08744328e00859b17240fd8069024201b438982a90bca0f24037875d07ce11bc208803d007e3644798909d1b1a0b3416582f910421fdc41285ff0d56277a1fac069024201b438982a90bca0f24037875d07ce11bc01e803f008213942d5885b10ca095c0fd828d1b22441c798909d1b1a0b2c410882507e9095e389841110d6095c43c45ab8062104422889df10d6190419d84fd12ce4f0c4c143f5807e01a4037875d07ce11bc84e803d1e620b346c8841107ea0fcc2d586af13612196090803d0076005c01f8e0b1c763924164825b18a5) (ReplayFast.packedGroup 6 0x21563a882d2909f0dd423884908e8b0f841f1802e8e37192424844c9a5263f9201dc03b14e50b6632c842124bd097632c9440807700ec53c8a1b0cb2097492f403b8e361ba43758a7714ea29cca1186390a861324538864f0aba0b642e98a2d14360ba4427951b2d3a59ac368828b140e06c401d42d985b2286a264c5430d7e1d2c27e84c914c90b6638d86eb14ea1ba453b885510461f443ac863914e60adc32982e92c1a0b64b73855503625b4453845438a86299438d86d50dd629d435f8a1b0992213c53845438e361ba453b86eb14ea18e4a118a730daa150c355881d241a20943f495bb241e503c0a08a4d147e1144b88944f140e0d1c516471b8e8a296c38d84fd14c91dae7ff945f21111c6e50d865f10ce281c3a286bf09fe13245268a7107121c6c3b58a752efa29ca433c86710d1222615b9285028e215a43ed45f1fc921c606480c7004a01cc0e14869949a02f412a8a73054e0a5476b80c9018e3ecc011952e8943095429d81b509423b2406480c7004601c408c8fa090cf13fc3a2ca1b0e8a0ba433493c714e229cc2bb855d22b604c48074745a78e29c453a93bb266229cc5038a4d14361d142aa932690c340340989158909f1ba453b8a730c72508c2a182e90d563bf4b7344c994f2179c4308a77109e29343bf84ff14ea18e4a1185430d56296c411847309d619449d487a5147e13249de484f94f2218453b8415109e296a430c6650dd2544c9e38a4d09ca0f3452d84731436197c4308a07017a4b643fb8141028e0e0c51693ab0682537a430c65f08e61c6c93e8a75145a0ba40a382b705b6215ea1a8756909f2934277884f140e02f43538a1b0cbe1fdc1c1838914e24eac01280290192047c6568c371041213e2398a4d079a13bc38d8a750ca218e442784cd0282051c516944b05ee286c15e82e31042047c682484f8e3629d431c8a1b0f721f443d2871b14ea194423984ef094e0e0c1c48a712dae5c4a38dc473079a13bc33086eb24fa28b450d8147056e197c266871b2d990c0e15a83290605150e2a183291459150e35f8327254e281c50d833714ee1bc43748a65278e29c452d884f0cba150a42ac32d2846566a2a1c1b50a862932427ca5b14f21dfc53a884f0dd229dc53982e92c1d213e3bf8a750cbe544c53881b505d20b743ad87df0a8229ca423c63509220dd400448418dd24eb241ed5030f7520eeaf0961c907301c417a482185661a6c239880310371d5ca20480ba3b24b6ca2743e98baa07f414c832b0d860e2ca4787f507d11ffe15a87c88f975e2c24a47b59db249723c4c1f103da09223c3c33110411cfe0fe978f0ece0c1a39ec299051a2ac239ac111092912e63318573097114de30b830487f72e4c9f68a32871707f42ea82992e76089a172c5970db9023604680b484af190c0d188e1059e5cd43a641b78d365e1a001c2e50a6e095c001899f066e252a001c00300af2074a54400390ce00e4019803500061bac993805527b60efc7a48e6b12de059c886816120fa458a001c7cb23a2174c1fd805700064d3c4da8f2312d62554a3e887c800725dc8e8961d0006155c45f40579262246c2ab8003a3a2174cb0e800280ab191c25a86eb000b198434740038f964744002800300ae015432a9775269e5ca440d880b07161cd40db4539806600dc14c822287f714e42e985c507f61e1c26d878b104a5db41e587b50c12131c27884e50f1a1ffc39e89770dd61dfc99393bb0aaa5a242fc845111111cf62e283fb0f0e1ed4a9945398b8a0fec3c487c70a72267a2e4c0ed08dd14be1dd846e84af14dc32384b505ca219c2e4920f27f248f4297825709fa1cfc19b873c8faf07b417a473f8a5e095c27e84e50c821cfc4a8874d23a24b544f142578c8e12d412b473f8e7e0cdc3208839108248d494185c510751cfe25a852f08f2093490780330e7e241c4bb8955124e0e240b38e6e8e7f176c32a83370c8200dc92e88310e9e5214462452f8dd61cfc4f1883d0caa176c320852f2e4623dc49d88688e7f0cdc375873d8b7200dc32094a910461d3ca42928311b1172619b8641006e2604a5488230e9e521445c425784ae484229bc2e5066e252c4d342e590ce228c17297b510e206044b589a685cb1724376961525d217341728861109e14dc3e687d523a21e344a788550efe21f4b0e88468b93215c48f85c90dda00cc01b873d133e4a7449f87d70e7e08a40fe834111ed24fe01c91ea8e7b00cc01b829904461ce439b873d0f8e1e3429b894f23a224fc3bf89b52c3a22fa48fd615006600dc48f88570532088c39c891b0f8e14da4b7c033006e00e485c82391cd5228e45189e892d714dca779522914725bc451877f13e6219c4ee920f131a176c9a78833264a26bc29bc5b70a6d228e43388a3135e155c4ee494f806600e41e485bb08a20fe2451c9dd11a2253c4338745114625ac4f9926b071225ba4b5c6eb277625bc27e96c713191d1614a874492cf13f44b0c9d911dd256ebbf95fc92af0e2488043fb806600e41e584db07f5254601b803506625d4229bc0370072155c29b486792a2272401c864912ae481494e89990b9a219c4dd86e90ffa273c4e185d505325a424abc9570c8626624abc32712a2272401b803512ae0b4c15a93e292af0c9c4a889c9006e1d4439d97b50682219c05c81fd10fe26ea4a8c3371332)) (q (ReplayFast.packedGroup 6 0x179c910874b19ca05b418c810d057e06640cd828315060cdc7bb4ce7a8fe02d404589a099cb1ba41a28cd78d421b3c18686348d971b2ca4e40d181be03423f3c489091612d425b86e91ee608e43f392cb19ad33860f98a0699af0b2c78845318eda138a1bdcf8706f60ddc298836706d23dbc7be923b2935002e0058ce1001d33360ef81d703ba335c8574c7f8bee397201cc5f72281003e01c87010e1a0fccad7800f2795001e63380071c2a3eac7d88c7f1f4d319e6668c6699c704a43d88ce30072002c9e5870d001e33940508e4899cb04a400c8e1499c7391c211901e99c31c34a6b4cdf99be442c1cf910e99bf0eac1d2910499bb333466e8e149997335c6654cdd80323e9a66dc5f71f8921b66ce829906b218d401d913310da14c48534cd990da06b4296863499af48ec4da4ccd874e0ebc8854ccb83b207848514cc986aa418a663c3551e8133161ac8fb499833e1c2fb8f72997b0d5c1ad90f499770d6c7984cb7a0d20d5c87c48f791ee054a01bc0370a620eac91f4cb591460e023f3c7e7190d1a0621f836b0d0132ce02480471f3532c602380451d1d32b6227907b1e2231cc64f4cab995632b4657c3a701ba0fb400583a707da5362656c3571fa132ae1ab8fca993f384400c8f7a992f38b4ae39014992707640f09046991f55fc0f5973d03551e06227907b20b638a482f8c97207e415c1f8870d0a624f8202fc8bf089e2ffc83d805f0e021e043868c93194a327c64780191c493296718801920f1323e6478c9f9c5a57547594c8f8a620fb41bd48ed809e079403e42cb991e3e2c1658fb48f071e0c16382c920811f9e47686a102be08ec153947f068a17bc134944b2d264d0a0edc7e71e7a076c79347e783b2078479542c58fce3c841628f1c993b32741d78f9505923f1264ec00d19363f140ed8f8a993707640f08f94801b00d400682c91f823a4c70b95d5008a4c5a006c0351c263a347c883f1008a003437e4c97a0b638a4aea8eae9927423475c95d51c6526ee2278bff13763a2a647c2c705923e32646d6a92d49322e7b78f75058a3dda644c6d506225a941a281d903c208dc4e48ebe990f08ec153976f068a17bc0f2820f068e0a22640c3bf087e104a63fc3ef2b920064386856727c131ee0228e8a98e704940918f7487eb0fd47db49a39c860d5c722456d93461b5453b45618ada159c2b08c60891f14c4247494b8096252a633d1170756441a632c5ef11e9314e82890fb06ae43ca628c4990f9657bc03e4c3781b23eaa606cc0d23660e948cc4c0d875e0e848d240cd819a03647684c07980e035406e8e48980f389c06c904c94e729cc75680cd1c4d2ffe5ff8c0d180d2cfe59f8f72981b03640698dfc980f38bc0668eb497ff035406e80cf1c012f1e26284dc973f3e247b68b4782ea3a9a5a0c7af1e1d26ee02280351c223e1c7c18f752baa04944dd4b3f9d2205e47d74ab19e3e39fc0bc8f3294ff04a47894a798096038403e4a778f5e3d6a53ad47128de3b42539c0d5019e37fa4d1c9a31eb522ae32f88aa8c07062c0c6807c8c03180c2c1860094e30a6414a8a0494cf4d9431f947294cb0a6414a8a0c94b74bbc2bb4a5785320a545004a4f852a27fa526ca4508a2294a516c28b145928fe2f596ee945b4dfc1ac835520c1286e28a817281a3034475a4a078afe3fc403e49f5853200ea4f7cfbd06b63dfa4f5c3a123350ece02883b300f927a67c385f71efd27962b1855714f9278e0228e9a93bf034406b8dfc93bb124c23d955293a33c640bc8e7c939f11ac1c9837186e212624e5d5b302a5150e14c8542939305e480549c582f23c624e1c9a31ebd211614c8295108926fe1aa9064937b13ac50149bb93561c32115c3ed045526de82e904f06aa419a4dac9b5136e077c0e890d2936f26d486381d521e126d60e981e103ba432a4d8d0d503a243ca1fac0451c323f5c7f18fdb01020784ae4870b07e926bea5080b493570784b7e49a985d60b6a4d3c5632e9115c631c833705e215c4acd49a39ef205d474b47af93421ebc0bb8ea293433d643d78e8a933f3a4420d8fa893370494381499582c61ae24c7c98f132a39dc1f68e6a93331b9c32286610d6a165c36e85090d1e1a2c0fa813b05e926561f783f12315263e8c48e7307e646b24c6cf0b083a106477f4675874e006210ec6751bd208724c4d4cb223109960da84f5071209924c1c1b51f310dce1b9802e92fb13fcadc445b828e116a4bcc34925dd1ef61e685d70f79099605e85e525d609943ad85932f9525de0f58237055d00061f683a701b211743cc87970efa1c2c00095ae92e3188c3198490888f16a42d0844692df042426f496ba5e20d8409584a28f5f05d43d74955ac5a1d4247bc02511ed071e0cc81c692a341dc1f98e2e929f49242ce95c29297039403e493f927e382c06b8f30927f036406f8e0492630124981491f86ea5424004934692370f4c2f4844691ef008c15f48e1a3e65e520f4c04f03d201f2436c1950359087e2ce859700960144226421b843e086c1108e4c843f087c71e47d3865e21b22a2c5450fa647aa46cc2210a6200ea462d023207217dc81e41838b3e165c0c148bf807200dc0198e3890db0ad4ba496110aaa1d9c3b28693264a1d3c170886c9173415482182c91e49228e015802d057d21a6092812d1ea1219e13b927b0b65) (q (ReplayFast.packedGroup 6 0x12340098c610332017425d809b80be3dfa005c3f30015017e63d878105de017a02ec001091a121425a84b32c06045463080130a22122c20686e9096e56ec0b78345042e08f402e908f202e420c71790770e5613141f98bc480bb0664b01907b117e1b3c369805d1342039447680a705de32bc04d40a7a0ae417c81f848f1c51026e65286fd0e161dec64b83ed06f5017604d932117fd000636786e90966144400984b5143601fc0b58311068a085c0008c890fce301c02e85810aee57cc91b8073039a076c05382c7277e483c3a980f70ad6044c7d5871d06b61c3c8a5913f1cb20fcca1340a78fce085c4e293bf082a483c3a980f7014e0dbc1ad8f370cea381a1b7cf2f0cea3812053c1130e3a1c3c1b7835b0f360e9c22b80a71cad1e6e38180471f2d0dbe387879b0f62029c22e83a71c8d076e18884b30d42120c244891f06de04343a9405d980e1f9c0b58311096612dc5588cbb193a073402e89b503b6013c03e80f5012209e40648415241e1d4c07b81130e3a1e6c22e829b0f6132ee7d5835b1f7932763f38cdd06b6336a558c16b062201fc35084830912247c0868753058e1f9c64e8ab10bee3c6a64ecc9d180f036c6034c89842e05ac2598c8901220b342c095f3246e01cc0e693bf241e51f40a9843f01ee32547bf8f1118e6044c38e870f19760e9c22b80a71c5932ee3818caf808e3dc264acc0701be035c7174c89896622e42bb95f3246e2716913834886df11acb67843e80031ba40098a1b02d60c441a2807f0da612cc28884b50d4212ec11e822d17fe16ccb0188b9192a32ec9f7836f07261054b538c89195e27144e48f091dee00047014caf995e3c5a4e2c7e7075e00344e28e81003237ea65dc7e72c0612ec5ff89e9238232ec7fe820b139232240068e8499771f9c5ff85610abe5a9c4e8800d195f0b247c74cad8fce14445ff8c9d13a1325618886cf0da6325245cc8b91e2132ae5ff8577033232b47bf4c958d42120c244891f11e9324e01396b2990f0c6431a4c61ada255549104a799ed605dc80549ef888a0edc4f4491fa9e2134246cc009049232546c38d9511b23572398c7311f4922e64dd8f7e912f31cc5ff88b9193a3f6a3c1c2f12d4d1cc67f185f71fb515ae65d8f3884170e84105455f8aca15ac2af8c60859700a40a942c79efe3a740bc8ffa858b56d431a955d240106662bb8c930ac2417a0c7c1291f79038629593468027141c25a82f70332004c05980b10156503c070815b02be1ccc25b85110966063ca498a792b3a073425d936b254e054c01481ad112e057c0ad82c4831f057c646818e83c70b2c7978cc71e6d063e0af815b058d0386009819901c212dc25986e9123e063c53c81cd0a2210e449b81291955063e0cc80e10a22004c25a83e7016612cc37484b714f2524c1e985ed08861e0c48f81e302da045420a81cd009602ac058958704aa3dd416681e90aee14ec1c8802f031e3dcc6648f7f074e11743cc873103723dc248fc0b3068a4aacac3478384720a9c9558345191503864d086e9123e321c646401383321e0c28884b7096629e40e680e10026056c0af87332926567425d889784561f9c44b835b1989225e7d68caf1f4d004e0708511002610e67b281771ff508ae4f78faa80271e0ca3f80e1292633940cc86a10026225c49b4039807243aa009c04b02ce0904123823500261f9c21c8ceb06b63c4c7ae8fb91f7608ac7e040e199ca03840af8cec81c333943c184b50a22524c070816719db3dcc7ba83551eed078e67689be81c312cca3f80e10112012c350816d03c6090411a8013087257cc1664ced81be3dca672c78328fe12cc25b8a790542561a3c1cce502be3234672815f0f065a9c7bb83551ee5339e19b9698997b05e47444a75997a29d48964ce58f06247c4d04a7586b243b2436ccbd227e21b487649bfa09a26fc82c49e98bda112422283db072d1e0e3c18a7513d129fe20f914494eb08ec64649e98f0608ec11c8c8a8f075abc04586e9190e32344d041998a0e0662204c0db14e9066625a82f70332503c3c1840501621224241848b08121d2c94a89e91386057c6464a778b72158c53349e9ab0a524a48fc91f14ed1e0e2838199080a02c42448483091612d4a0786e908121d2c94a857705ee5614a498783058f5a9c78882c71eed1e0e64382cc88131024059837500121a8436986cf19ca5a4c31a816d062e23d22b6cc730e0503460688a74858b1e0c16242cd93d23dca0ccc489077a120c24584b5033212dc283856d015229fc166816d19ce0dd400492cb045e08fc1c095ad00564204b0096a92d4d339e17b8ce6859b141c53f84b50916120c1de8489033215b4350815f138658041664ceb9eb605dc7d74a7f896a122c24183bd09120664283856d06ea002435086d30d9e18d453f816d021a0c64a6d82be99d30c6415f4a7f877a1a8416649379f8605dc7ae456d8dd20bdc53f856d126e339e7d2835b21d115b6a3f815f190e5a9c1ad856c94ff0dd400486a10d9e339431a816d02160c64045815329e24b4248fc35b2d4d1f9e0918a7e83331224241848b096a1f9c28885070332339c7bc837500121224241848b0d421b3c31a8ce902da0c6448f4ce9877a0cf465a4ce78fce14444f442cd86ea002412382352b5a16ca0ccc6e905160dd400486a128fe27a467382cd0cca) (ReplayFast.packedGroup 6 0x41422b5c02d2935103e1e985cb081d157e4e48ea4891f022c05a44838c82579a22fd16f205e05ec773443988d64fba205c5990b52102a1fad49313850f667158e2706aa38a21d3c26b05590e76b5e8348872326d4659870086f7591c649423d847a4d4a1b9c12910bd0dbe94a8732862b0d6c7294313aaea111a04bc09720d90bae1f79160859b167491842cb8b2e5d0a163c5630aba2f42006c7e70019090e1db8398846308c412142c585c62c6a144d6930e6509a62e7840e847707ccb3340018a2a000211bd5b7139508ce2f78282845b336c0e3422b848a08ca105c485022a31820f6c59d2dd9071e877901902f63b2a04bc097226d000654a800083333b54891419182d608ec0b64145821a05143f290ae821b0cdc022409b8b7254c401c4045973a5a5463140398c824d52003c64329cd000625a8001000e04fc0f682fe800f141c0034013804a0b2a003c001002612d4022810d0e96063c91d819102721444259809b000e05740cc8a75247626d40cc8037022600e47d240078a22044c4da82cd000e10e401b803881371ba40f5809b129605746468f788323011400084b5021a1d2c0c780130a22286c39986e50bde1cc411b82a6831f0f1495f410d8002004c35086cf021a1234242811519b206440b7958b031e18d20ccccc1137d064635080010d9e043424684850026011408a851119b248ec0ae8237067a1a8416295b50c6a55746e59579006e0b1c1758da6831f0c64ada410d808a000400984b50a2212cc3748a1b28c605ac1888345046e044c166923b136a327411540458916004c00084b52c2e05cc0c780450026122c0b5817306ea0024244848300021a843678cd7293a0434ada418f86ea00243508977046e07ac072954b03520a9c9f5820d0bde527436782888227301c64a40018a0e0002070c55f0416465c1cf9186812f0d5c8ae40958092278a006cc731e21001e01b8c07000e319c671800d21d9000625a82f7000100e62fb835b007219d472e400d806e301c0c8839c8003003425a80010e9615dc022c5110e6100661ba80092b5a4c52006c0010e961ba42598511096e004c00c809b001a05240a681132bee0a9c4f4833d041250f41cc9547002a5b0c42d863306e5003625a8013096e144425986e90002006404d80450e96025c0068095191900363a5857702ba1ccc3f386e52b3a17bc98d8bff07ea3c54b538e9d1936063c0064097802612dc28884b30dd2000400c840d0136011435082a7068a17442f78a1b0dca045431280970c52323402597e504d20674495815281371d2c0b780e1068a02544e140458026144400c84b500021d2c2bb8199008a038408995f70135044e953942102ba1cca070d1e125560a9a022c001008a03840ae8c8a81c31d2c37484b30a2212dc009816f068a268404ac0e512960a8406080c7004e025402ec397171d011600c80010e961ba42598511096e004c25a8a1b02d632ac3998345012203944a5959d0542031200cc4b500021d2c2bb85110026122c94a8a1b02d6017400c8149067a0c54189814d054e17bc42d80e1112e274200cc48b00ba1f9c24184b30026286c48f816b06ea0024000874b096a15dc37485110d420d1410b823d045a00641f383d902a603dc22f8bff038e3ff42b0855f0226011474e41c78aee32b20c7c5770abe3f8a089c70324a2382202ec013091605ac50d80010e964a5425a85770a2201740a4833d062a0c4c0a682a70bde216c45c80e1afca4b4c0ce890f0885017625a80010e96066424184b30026122c50d891f02d615dc3748511068a08f4116801907b25ad40a980f725a631ec02e8bff1e22421c2af856c80bb26ec788401986ea002435095ad196a1b2c2d940018dd212cc2888013096a1a8425486d30d9e0004246848509160454206805d01c2071c0ae82490ba200642bb95f30a52488418c81128033057412481150d4200641a38319029a18d4484884511b1006601b81150d42318400c8ccd0ac20dec878403786de063a00cc24910da301c00c839106b6319a00cc039074e006401b8e5c8723301c65b80378bee1ec40038fa7006e006471a41c78dd210345eb811502de071c2aa8581039a10e41c88129126d0e461c883a71f4e0d6c7dc4391980e0e447dc80191c4605dc72d439da1d600647214391980e10341ad87b119c624b42b88928838f071c21c437b999a332a0e3cc070d9e1a841b781c7068e335c18685290012372ca3d839d270200641f6955f194e00dc64841c786de1b3c350834518c22c0c31a837b05d607340e389b486f7157c53c436f8252336c7d142eb980e0b1c01c801918fe390a163c35b0323301c0038ce281c3017400080e102ba33b2089cce9005a066c1c985b3241e16b2070c4b50a22017408980010916121424684b3002656ec0b78cd701c1044e2948577240103862888c95081a1b3c7bf8cc10b0215dcaf99237039a03841c88f7b074e044c7ba8e111f063e147ac8f711ede0fc426281910f3a0bac5e54113874e327a070c6a101c20e4a02ec0130a2200042458115090a123436784b3096a580c0538c6100ba044c0ae84bb1919044e21c96030226158453c4113ac06044c0edc26f0691044e06e89e90732082c3d796a71ec204a400c8e0e814f1a841a382a7067a05bcac58c8680bb000424584b50966580c2888115090a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f41e081f7000211bc03992470df915b61028232897f0decbcb44bd800200340fb851e891352c40b542c981ae30da0fbc513000200349e381f702e212f416495b9097627ba164c4b5097a000400693c703ee05c4a58929d0a26090c0b895dd027a4b2c0c68fff131a0b2495d8489066e0ca45b84489a2da122473142c9855a07ac16484891c4112f60fb84b502e252c4000929d0966144c00693c7097a4cbcadc85ed0a0227bc399804b2a8609e417b92950c064aec22181cd0ea60b3407b8cb3097e063c10e8fd5066e520225fc7e50f3a303425f80d701b2446225fc99b1f8d12f6000800d278e090c0fb84b50a264a740b894b12bba12f40c794b50492262410e898d14aa0cdc9b044bd8fca1cac244cfff131a0fc4116cbb5066e3f520fbc4b50a260614000800d278e12a419381f7051608b4974834306825f342cb8a95054e192c39986e304de4a544f78fff131a0d8c3ba87730e761f448ec8c0516de222c529422d83ee12cc000800d278e12d49ba828b064e0614a2f900f278e011494c94a883ef003425a81590a2600049e381f725d219242bb85970b3a2a5436e86270e661f2c17b92950702110c013818d018608b20fbc00d096a00049e3857703ed08f67d9823d1ffd08c61a486e283ef144c000800d278e07dc99785ed0c36189c39987cb252a56b422141f7896a01fc2898001001a4f1c35084a9048612f495d93b30bde5ea41a28a9505ee186c31382050f964dcc301818d091209e497a823103ed033606b80cc897b5174000800d278e090c25a85130952517c244c72b0fca3ecc7ff898d07e217dc2fa8bb50ae22eca116c7e51f66035c606879d118a03e42a48fff045a07744cd4439828a4d821c9c0e708dd0d9e000800d0a3d0b268ab90c305923d4a11ec98d14ad08862dc926526a9078e2b68a728217144ca6140d181de0ab41538159296502c64c7821d0f01017e20f8f0080631ebc7b64017897e12f4018400f99d63dca006c00f001a056c00b800d09161bfa00bc00f001a056c27e800d091612d42828001002e14b429485a10c4a55d411e86df1b82202402f957f1b81005e00b86d90f35005e0068485091a12d400780010d4218d400b80d114b5005e007800d090a1a84246863502ba000494e80b102161e6c2e886db002d042e0078001002a1b7c068c319021502c6007800d091a121428294b10d4200046479384813308841f790b681170fc41f68e2c80bf263c6b68d7f17a1005e31a831911e9003602f800d09fe524a006c001001e12d404c83c50a12017ca58808b07ce15dc0af80b3016213fc28284b70872281c0f4823d2a1e527c0e6839306ce3384068800d1e5232c44c4801703c5022e25a8099078a580c25a8001001e142402f808b091202d40af9571006d122625a8099078a1424007805f0002057c05784b7140e07d401b40a785ee00da04cc001001e017c3cd84b702be141428484b529624e1496580a680bf1414007805f0a1200040b9840d09fa1e6c36c8311275a12242d694090689017e25a800f0fce13f427f8c932b7a004c04c823d00be012c04887410c925e5a11ec3c52be5017e00794b1096a141427e84ff0a121f9c04c8001192656f40b98343002606b435384b709660e049c292cb012a3f1c7ff900f1fd6078402f9008813313fc00787e709fa324cade84b50a0a00043cd86db09fe13f464980990a1205cca5886a1096601fc1a2823d2be64e123f3c509001e05cc188879b8002003ca588fe48f03290451c88f91475042e08588f6801f003c27f85090a0a1e6c9f8800109161e042064731a7e2270a0cbc197038504960928fc68d5f0f4cafe456d81b6277a204c40902d90a2631282888ac3173c127440982d602cc1a243f58b2e5e4a068c40901a1082e761841b219104e67bf8e9d02ea3d92007c00f0a1213fc25a816d027205ba0edc0eb19c104e69f883f50002524c9f882f7014d00c601880650559044e137931a814f3f1c7c483572ff500de5168c52801f003c25a84b32c061e6c0b38509090a12340078001006e4bbc33280a7041500de3cd8139001e12d496581670a1213fc9f8848b0a0a000412180370d4e5ed49c982a702263f8c137856c822715847f2826f012a1b2c3878fff00bf017c7e381290fb900de1938037067a044c7f181db0adb4e347c34113808a263c01c8fc7104a0bc43ef8bb3177e2f547918bdc806f0a9ca2a8344801f1e6c9f8850909fe12d4000800f078a50e4af980730726009c0618b9e801f142425a8505000215b4462872b1b821f9c3cd93f109fe1a84245848d090a2e7c39894930db21f9408981010c6a0d04aaa82f718c226d401b824301c232cc211800f0d5d1f9e27f84b50fce0f14436858100e6030c01395bd2be521b600085090f36216e9f88b9e8fcf12d417b879b022a1214246848b000212d428284ff0a121f9ca4987e50066044c462856d1b824fc435080370e621b6431a830d2aaa0d1463082170486560407083910e191f9e00088c50ada4fc45a347e59ca239ec2fb8e728f3b1e7479a47dd81ba57441f687c509c510ee21d89d48f3b3d5c2fb8f4e8f37142427f8001152a05ac3c0d493173d1dee0ba8eee8e633e947f185f722ed1cae8d691210bee46ea387cf7b1ec205d474c4261852a098237ecfb31f120d6c7e346cb9ece1f747c1456da44a) (ReplayFast.packedGroup 6 0x3a6a1efc3df134232f47b4425f852a097a053cf89014e40321ffc0d90ce90fd62ea88e684eb0e8413a43e99d2a3dda1d3c0d918ed07960f283a687bf05043d743db8b7e299a1dec6ed24210e4e277976486df16ec1f4436789fe5b3a1a1c5e50b2909662ee825885cb0354211427581b209d2164c5d311bd08463518210858f02e42ab8b94857f05e475042a391c20c12150c34328fd0a260f7819c808301048814287876e0e5213bcff3201614f47ce423fa2e60d1211ed6e125ea13520e7c0d9039d08e68d894b7224908c6ba58210845f0144017874106d61262116ca3729fa288a046c2c7011907deb3881f709da13a45f841f797f613cc61041f1a4be498c2b7408b8e26022c4a841e9a2ce45341ab908483b70a5414c8a02831f0a8c150807c828b195c3609289094904f6aa5856b0359048eada82bf0336092a089c3190699042e3a295c281d70fb41f88e648107516c2ff40318b6e16f401d40179f0640140bb8f66801b00040068031002e03ac0ae932f26620bdc04186250c5217b4adc93f102161dd40f4410d81ce4daa085c083002e0034000803126620bdc06680eb802e0034000808327e202c60588f8881bf4e3c8ad40b19eda05dc806408da6662f52041c031002e1404245800d00024cbc30d95b926624fc49e3851313de0f7c95d826f02aa05840b189950aee23142068122806300c4000800d010602c406f800d0002023428f40b18002003404184bd011b02c4018c017000200349e384b5010602349f8810b097a4eb408993c700620574075410b802e12342458001001a4f1c04182430a26058c4ca93f1022610344c781710459038635c86bb0c360b92041c001001a005c04193f1292603840ad803081d7403c0868fd481c3020c058c161002d020e00b93f1091612d4000800d01061034289846d05ee02c49df810a8163103407d83f5275a1a840b78031018e49ec95d97248107000400684b5002e020c9f880b1078203ac2379571019a00c2058c001001a147c041c017091612d4000800d278e144c0b181552b76020c2aa818f049202c2041c4b5002e05540b1848d0002265428993f1091600349e382430e561f9446282c901c2020c7ff85f7021a43ea041c083231e0fccad7870d0e221df43b6837709ba0da426291a08247403c7ff898f0bee366419b90fa81d70f041c9405f80be464a066c15d006d005e54a8016811b0f149ba4017819a02340758001001a4f1c00b812303b64cba00bc0cd011a03ac00b8001001a4f1c35086ff265e17b430d86270c4a147c1e08145047e08bc09e41e9991a3e220a2d47f23ee02d209ec5b307b65e5a091c0cd011a005c000800d027a147c06fc3ff080e02cc15393b304ce0a1a053c1791d4d0236066800d0002023406f932f03d2037c0068001265e18942f695b9011a033425a8017028a1a84091857128fe091c0534123801a00040668017167e048c000800d002e00c206fc08d0782000400680cd096a005c0a293c70486524c2378b3f07ce15dc20284891f12077c06d80de83b7076c0f4c4050e65076e1b79584827b000400680cd002e051404683c108dd037e06f812382be5aac7c440df96821ebc4d0870f0246217c7b1408d86ce005e066800d00021a8400b80b3011a0a9c95d93b30bde099c14497a8811b0334289815700020034046813d2926000400693c7296a23141708001001a3a9c0bd8860811b005c066851302ae000400693c7096a15dc06f93c7265e0dbc2d54017819a03a40068001002e02340f882ad2776504209ed33105ed0236000800d278e005ca5a85132709005e000800d019a023409e80e902ca055c00b8239278e4a7425981db087105c64c68f031e15005e33093bb2772005c2d3862306465ea2046c001001a4f1c046932f06de03340b2800d0002023499786290c4e03a409e8157021e186c28993c713de51fcadc83df04ee17b49b98443121e528c0d38c5081f30d548ad408d819a0594074813d02ae144c25a81712926000400693c704861a8406f83c5031e02fc0f480f90bde08cc2cf8205011903e611e95f10461037e0669493000200349e382430f3a3ffc46280f91f66037c2fb81dd22b505c60669493000200349e382432576537c0e58577118a1e744da80f901bf00d404a8c0d024a3ffc06f84590e05037e4c6968501a6037c76b414581da147a068c5cd29ed033654a81f7000200349d6940f01a2033428f84b3096e3f94236816b02e60c441a2823705420d22085cb3f2d4e0d6c7c440d1800212d425f80cd896a000400693c703ee15dc289810b0dba1b8c20694d50c3618a431283bd252a5f3c9de80cd0eea034495d813d25963ffc4c6817103d60a841a281451fa905c60c286032b4e52ac45940d186920a9c46485cf01a103360fb84b5000200349e385770a2610340859295277a1b7430d97cf0c4a0f9c350872b031a0334a2e95dd25ea4aecb928170819b1f940668c0d1ffe263422e87970e165754753455f8c82088225fc2f70df90f7e2f6851313de038c060802707be2daa244c55f1f0d07de0fb8001001a12fc2444775897609bc99083492b42515a089c11327664c6a244c48903ee1bfe000800d097b147c25980f2891307dc24481f70002003425f84bc8b5b279401d457190ce488a25fd32f0c4e186cadc817302d60c4425f44bd896a)) (q (ReplayFast.packedGroup 6 0x16e02c800906ea016c20540bf8a2a144c296844a80ff016428a8df280b326c4004837500b2013c028857d00fe021c28880bf07ce03ec6ac855b06e6559c13940bf80fe016404385a100c201442d4804b0a0a1134033846e80ff016400483750816013403f80bf078a0fb468940bf80960144223800906ea102c4d8857d1bca33441f682a5122101fe02c804d1a2d0166315807f2ad60164288831680b301fcab5861f0b32481400483750c5e14ac20580870a0e02fc02c83c50b2a059cbcb4059936214a42bb800906ea372c20585a10b52355c6f28059026655d422141338a5214ac143800907da26c4294857706d102feab5850700120dd420589b10a52187c2bb8599240a37846f78df1078a0fbc65182a1199e0c4c20e80bf0482373205fc9b10a523004602855d180501fe04383770a22356405f838d010e0ddc00483750b521664294852b02664b1c1ca813308da00241ba80fb07ce144428285a90c5e13441e0852900fe12dc6698933039a0dccab388fd1bee35fc69d8d6d0ef904ce28885050b5218bc1e080090a56187cbcb844b07e632a42e481330ffd112e4d883c52ea50dce02c80091bba0dcc6d8438d810e0ddc2888df286ef021c294852b16b602fc1c6800906ea102c1bb8d571a9e0fb41e2c9b10a5202345e987ad17b50dde05f838d00120dd420580870c5e14ac30f844b2f2e12dc02c800906ee0fb497b8d1286ef16a42d084430c5e134400483751b96102c4d8852906d237946f1808d177a2ec42738bc886d326c40048529078a02346ed8df506d256c4b8183768efb1314622444b80b202fc1c68009010e141c296800906ea372c20589b10a5237e46f3808d078b26c4004852907da29045e98bdb0f321eb43be844b1bb502fe4d880be871b021c6a98059078a27ac28f95751bde16a42d08dd70886378420c8df1071a26c400686ee871b00241b489b103020e342ac8c0293d7141c6f943c5936214a4bf183c51b264f441ad8daa832305ac0c889ea94830fb423149eb80465aba296c3ed1bcd09ce00483750a5235b413942418a5a09040d649b1896a021a4adc33729050f662f8895a862b0c541ec457d80ce01942be422d845a2a223cec74109291de63ce89b0835706ac12444619eba3dd40ba8e92871b0e841c6877908c1166e9d6859a8e570ebc1d689ea8b3719242cd467d8e5619f47c044978c36125a1cad2330729271603f89c4945b1934a8a86729437172cb5a40f3ace601ec079440188020db24f4c12d1f45091e1788afe846b08d412385b293cb29940c049e395920a54627405f93c6017a162c2f10589278e20c841d1df503160e581c9004a01cc062472b82561caa4efc65926264a2a091c1010245272e90189ca93ab0bc40c049d18aba158c56944af875a12ba4e5c2090b9a0b2c16685b2939311e424a483980e620e24e2d693092526fe17182f1164d26ee14a83628453068c2e18228936f190ca9c49b58c9a0bc415a951d297126be17194ba934712747e749a1a64a0b02389c4730e25252e4a58c1e93370bc4308484788e6211a4caca6529d627d24c6c73d148526261468a5c92ef28145658acd11062b1a4a8c1db1581182e2ae82e92d3e182c96e48e78cae239a4a5ca592c722c7a484c2f1121124b625a851a925317acb7b48e78cb2239a491c65727e9247e2b1803a92130b8c59748f985822a8a47bc2e915e123d64418c0891db4e7cb73420daa0e17fc04e83c72f5507960f281f32da103d610680f48ae7530c2069295277901160228c68871f17a41c785732ded125e31384968aeb06fc2ba9686910f1944443426183fe0982473c64d164d2386326865716f9237e232851e917318e445c48d9815a1d9245cc2b7117123169338b6685831f4431e85b70ac60b043e448bfa3a25d5245cd7b90eae5dea056c2b301591cd6238873505a1225e171960e911717a4b43468f8c521a3a436c6f7104e510a312d3031ccd04862dd812084b30e2412c43178c4a0c5a42fd3650d56171c01d4847879a4c8a404c2e30566572a19fc33f240d1d863b089b68427084c15d819c8fff16846b0844c8fcf16c4b9947cb8c521a321b8cb5b252a0dc23b0c76122620d6c87b47afa77653323cec1d303ba43323cdc92309ad18c6be09290862f187c318862f108d08563c482fe821f537c18b8215021e00ba3c0c49307760a5a3bad59f004e57323b0c35906ae43ba1cfc3ab073e466a3a2ceed20650c564d1835906291cce3a093d7005d03fe07f84928613190415a83088e5704b47ba467d82523efa33bc6270921048e0918634891f19f433b8634874b11e4126413daa1e04f2144c3a523210a0e144841281db03b424740f583820a0a057c0af01e91c4e2ea975709991c16292869d056a1c148f5470f944a2d74b1c8af08e171a743ff47038b7217543b046ff8c8e4fe237ec5c70ec1188631086270d1519d637b84cc897f12fca2745e583022e94a7e8b4a8b2b00241f983ed19410b4e3b2874f0ece4c940d191eb2f860b4a2b8c64d056a5e348ec413f827e4b2a2b5c0ed135d13767fa900f0a7a3e8225fc7650e9e4d0225ec7870ee24822252c04b00a2111224cc90f0891123655b8b19268a302a21cc35b22a5108e9b391ea84e735fc4ce4271a5ea09ca133c26704e216ca15fcf83057e4012203c17b1d6110167be8f6302ea) (q (ReplayFast.packedGroup 6 0xe360c0838d0c760e3c0c082732f6d0e3e0c08b7b174a0bc42258657279a51221b3c00d03020e341b381bc871b311c5c8803b1852051c27581fd08e6126c1e58bd286cf18ec292800d06ce559400686bf058201fc52e4367970e0ce603f8b7a858329a40068a6e84370bc4516413d88ca04f49d6947d06720d9c272821b0a4212a425a880128460b041c68adb15d2220c576438d871a0cce41786f523dd0c2615394f484370d9c284833302c2124c1ba816509ca04f49d6833928fa086ca11830905810d9e19995870b450ce6199958706cd0cce09e8465067210341ba947d275a483c1998ae715b22b3c5628aef141e108cbaa433988ca13fca8985728667119420683752d6a16d409e947d054e483c160830909ca237c858954306721ffc4338299224213148114309a3de209440e932523a247ac56d8ad52fb62af2160d47d241e0f0210dc2a7141e2a0c19a90fa827b483c10d82c1042e0a9c1848ad9159e229c5738ac51506170c23983330efe2bbc2ea84e90cae5d544198831106e07c499287e90f4a47e42aa85670aae17fc57085e9071e198cb7b8335034647ac09e836312d61f7484f433395ce2b643778aeb0c1e18ec2b183752dba205454c43098612483cb0a968d0dd20dd49618aa70f2a2ab2160c21b05821ba419942c18fda0c2490786ef2d1a0dd442f88b50f2a5ecc4bb8a0309d20b023cacaa1153e13a43ca48b5955a5ecc50842c18f2a0b04bd98a0290bf2a9cbd98a0a8583195c239869b2eaa20cc41893250f2a5ecc01d82c114191e56551879515511fb610d96150665086e907846504361dfc3f6947d28460f065028a0b0076284450189bd0c7e17541e047ed8672217c56a8ae915821fb49b2485f896a1904410885f030a1394496485f8672191ca038f0d07ea20941708adb264a1fa4a918ae327da198cb7247ff958e2b2c5688abb0c7e1754491421b8d4e483c23283d30dde13fc1b38b8f0c1e51f410d87ff0672281210dc6a70dde13fc10d89bd10be219e2758ac090bf003428d8641030a208619c940705324a62307c36708ca561c206421b854e0e0c35386ef09fe17b41ba92950cca5fcc307800d0a36561c10d803b141a53ac4fd8815a64a2054b13421b843606141ba864110be2094414932523f226541b1460f94162b040c0847308ea194438345a388ca0f4c2d58449216248cc2d185a70c1e5a3a1edc3db0f5a2b742b18ade903320c43f8480195b22b9c575946515dd0f6e56b89d115a90c26907846506120f6c0fe881915b22b3c5738801065e1dfc1b38aeb2b0e10341ba94eb25ae1f3240cc3db042e0c049078465081e4eb4b09809d0dd20c9c153834f10322b44b37814702be407240cd62b04822b2a400cacf15de051c197936913b62b121edc30907b611941e982691436283a1edc309241e561c1b3947d140a284450797af2c550ccea3e8a0e861320641ed833310322004184947d14210c260a385b903fa0c22400c26310310f6e56a8147100251f45054333903211941e9877f06ce561c134840d06ea0f6c0fe833310422b5c0a38800904318e442f92d710390f6e505803b141a158c19883da9033483c23283d310320d9c3ff9587066609a45024819a41e2b4456585d50dfa51f450247ffa41e2b1c232877f06ce2b34ac3840d06ea29dc56543fd88060ff4294427f83ce09fa225c44b0fef13c427b8c1e8f371984bd442c997ea0b242788bf48efb13ac2778b128ec713ac2778bac8e8b1494321807e8e7b1554a7647138ca650fa382ca712dd11a3e39e8a4f13191a065c982e915f119ee2aa84510bae17f20dbc1ff285a18540db466f9f9a268c7e94635959e0a5462a462f98220a5455c462bae4e1fd2164c4f9059109f6929827d0b6510960bc84248c3f0434053400980125c32091c009024508d60048234891f002424742678012099a2b5c0090ad510ee004843a8c1f0024340422b801208aa2e4c00918c916ce00488668b5300244b745a1801223320ddc00903751666004927e8b2b0024956457d801248aa2bac0092691121e0048486885b00242164109801204222b8c0092851156e00494a08a5b0024911452b80122062080c009020114a600485b2898f002431a439387120e4a0e8c1d1030112662f68498895f047c226c11d004601c4061440b98f20e2461f44018802102a225cc5709d630f202cc61700b1111e23992d88817310c2758c5c871b1b14a18944907190b2627b8bea83a3315c596830b170d04b631c976d10461f4441287e90b7219bc45a82c92d365b9c02381d108b204b21f7c8ed0c9e0fba096c12d095d101e2f3812084e34c6c00480e504e11006278978487df174cbad43edad4e122433690011f0205e474f43c585d206021e0c3372ff10a867f082a11ebd0e7e5b7845116bd0e5627c84f716250e3632b8ac287170e2c1c6840720250e360bb81791d550e2e3a2907086ef188c3474373865226d20f2c07303c90da62748712862f0ca44d7430986620c22189c79b103d0a963218704854305dc7bc4287865a1d8a139c3290ae10906195838a811f023c20040f58bd603d2118c3a9073d04ce2f5857481f7136c93092b90c0a0f2c307972f098d02fe33d82308133194c4d4408787e2026203fc65f1041016e27387f680b3196cb32400980b2002402d807f017e021a03fc07f010d) (ReplayFast.packedGroup 6 0xb8c4ef429183a20a641498a3924ce20bc37a829085270a649078291147a22fc40e429183d252a4523425f9d960d5c76641e983d20d0412f82910ffa2c3458482f110c50a46bda81d104be07a414884732c72214c23f8a3c8523074432b825f24be20c415986990f9258e401d425f83d2074432b892508fe2f2427483410d8a20c423986990ffa06045e9852510e62c2a0f4c25f03d109862ea85bd065607f4120829925fe21fc1af85ff06c607641d7812905c9097e0e8865704be5ed41308bd300765d1c92f42618c8a0ad419481d10cae1644385847108e60a44521826114790a463218329056a0b4cb08426183a2195c2ea87b502821bb44a7425f8cae1924bda825f04e612a4112425f8cae2914b0892af25be2ecc41b86c509ca13a49da8bca844b0ad419485910e9e18f417887350c3107a60f48b5f16ba0bc44318b5883d319149c8870e83a302645e081e90dda2efc5de81d117860bc44318bb883d307a404c8bc10682582458287fd14762ee45df94e9177907a65de8b5501322f0419481d117861754b048a3b2ec62c120e8c09917821ba45829609147607445578225175a1dfca898bbf1776479c5de41d181322f040e881e916a9089604c8bc10dd258245de809917822abc14a86f1176e1ba451d82a703f616f46cb834283a302645e086f1176e051c374944f0ed21bdc0e88bbf0cc21dfc5d68763079a1334238808717364c9c126821b83ea46da0e8c0991782034451d8bb9134e2ef204cc21b177e2ef42dc822516aa0ad4198864103ee2f0c35380990bde10dc47781d08437086c5de4225977a07dc5e1821b177e1bac9b18b05112e2aba10dd4a910461f4410d81f717860bc4b738bbb015a2c1210dc63f177107de0fb8bbc83671904159833705c606cc355858313bd06ce32c81b3104507de16c8b0483d30d041a381e881332f045aa832d155e07fc48b8913160a0adc9278767241a1d1c3f4876f03ee02645de82950bb216e4b69825f13760984a8285ff05ce04a406795a881330cb40ff924f241a1dbc3b287d10eb20adc40386392f7e583404c829305225caa0fbcb05155e58cc5aa41e983d207dc375915e83ef0cd419b832914762f045aa86e70d6d07a60f48335066e0ca451d8bc12bca2d520f4cbbf05e20bdc89441d1828e2eda0a2c55d2d8d03ae40e9354814311cc275845a812f0ad4320833128b25762043c4b5010e06041b386e90952025c2f28b4b13ce30f423f8c6b18ae18ec37c880d0f4222ea04bc4b5010e06041b386e90a0e12a404b834105ee02840e882730c7a0e3c5bd40a1ab764ed492a8c39037a0ba489d4097af4206043fb863d2a7a06f2043c3670dd2145428385110c924e4425a84a90142021c04b83412c264734bd0803b0a4a03ac54482c114c6158c34d847310f2288a075c59d0b2e00ec2ea80eb08860e0cb118a6b044a297a075c34105ee03ac1c6946481d707dc52681e8812f28dc10d8a32810f02841b386e90a2a141c28884b7096a05140438ba90117220c5cb4087853219249c883412c264734bd083c1010e0c1c22882c9222a4b2c0f440878b3a165c858844328fe10fc0b7808b0f6212ec9659393012e3984075808705d50f065ec888317cd0c1e47a8c16828b0d9c37485070a2212d4254830707060f041a091cd2f42165c2ce81450886105c418961d2eaa499c58a44178cae1e943e891d903ee4af415143c1860e0e0c05083670a0e12d425483c1281e05142d5841710621f44470963923b22bfa20bd75511890f0625a80a111c212a41e0920f028a497c41887a50fa247645c484e925790f0647085d507821b0420b84f30289105e5b7888316d10f0614c85bd106620c43f487d10bfe47641cf430781420d9c28385110c9212cc25a84a9060e503cadd93b5145e05444e783c104362df21e0c21b16de0e7c2799194860f17540a2822504360a8eb1c8b2e844b195c9a784e908e64c7a0a2c1452c722c9a0a2c8832c722c82050c649272212d425482a3060e17541e0832b0b7a0a640fe824106de1b0ca83949100661cdc3fa808506be0d8c11285230bfe076406a812901421c3438889ab295e1e7cb7c8417079a05144ae43c18baa09cc5358a5f0652195c364430786020d9c3748649272212d411684b50c920d9c37482a327220f04183933d08462cf21e0c1fd05320cac25487670eca1cec3e883c10846476c61743c1a6de31ba183d33d169d0a8e1b386e90a0e19249c884b509524b44add93b52f420f1c0a0832705460c1c54483c114c50c1e0fe8299064e0c1c906876f2d060d7a151c5d50b121cfc151838d89ee13e452543678c924e4425a84a9275a1ae435a8327068216741b3847925a2483cae186f109ca14140a0815d0fb25e5c1ba802d035a12fc24d838d0b460a8e15a82a28b4758ec2548a89110e298a24dc49b0b462ea44418a368b475194519839f27a912fe0c084bf174a2db4178863d0bc228b225fc1810b46478c25f45a384e606021b3c6490d720d0419393ad272212d41b3438f89d254f457e438d80760e34a7e827316790e36637836f17a90d9e2548367071a0e3c01d849b2e7231bcb158c4889372e4c5cb821b8c7a175410d438f89520e3c24d8ba9146615ceb1c8afe8937220cb118a36871f0e3c211c4a92c46269c1608a63028e0f06328880a871f58ec544962b14d5)))) (q (q (ReplayFast.packedGroup 6 0x281c028804f0096013413b841d083e106474e441d80a2012c0268fed083a3a6a339c06300c2019403386eb140e3fc40268945129225342ae82ff05e23f121eec79f07ba1d743d8879512f613b43db86a90a3624b4254896d0c7219347208831105e1f4437a867312c60d5c9b247b792f617840c29661106e47e490488b68f2b1e7c1ee87b100a2012c02684e70b051d760258051009a1ec44fc84ed0b050f763cf83dd13f2264cadd87d902a212d43ae43dd8f3e1ec41ee899712be012c028804d09e6160a1eec79f0f620f7440e91d1270e25ec27a879487bb56ec0a887d907ba12d4a0787b7126a4f4c4f847b7ab761f64028804b088a0de43db47d9ab76503c01080670a36055414b47b78282054414383dc8f63012c028844512b2254c3d8893d2b760de40a08151050e238a3d8c04b00a211144ac89491272175400f975511b620bc48886f523de576401c885911c60c9c0598209290d1e863318a3e8f3f1bb4374808700960144222851b0f3e0de44ac84f512f51e7e028804d009611143cf858312711e7e3cf804b00a2111400e801b003e0084026858315011e7e0c2804b00a211143ca8959129a1e7c19382f111e51e7e028804d0cde21ac4a1479580a2012c0268582880b0144025804d080903f6030806504aa0a5407e477b8c9228bc4e4476382aa5312373c00d0cc21b9ca1747478cc21b9ca22405f80be3c1a3a1c4f909de317239fc9371ee911b605e846c8e6b262456047318dd24f1a0f2c1e505591c3e4f286b68cb7587cb3e88908a7f52a4056882289ab13f426a84d30b4a189ca8843c789fa276427e83c711de544431382f709a65a64212d2931f8d0f1e27e839d0dd6483cadd940f25a205041e385a50a7e30545f28ba703022d3487283170ece1d943ac842518f21974a2044258b761fa4a7685550f2611442eb86652e2604841c184248a7f13f4a07920f0cb62e8c5b88b611602194c29f85631729196e27e96472b760504a07920f0dd60e7415a96990e1e0c143b387e90cb62c745878b4911a62cea387c2b52fde1c3c58e8b0f16922d0c2ae853e8e1f18f4872831710161d940c284a90e9e146c16881110f01196e15a88d9060914fe2dd86712a3253b21cec329040d0b1ea4c848e84b3511c5804207866e483c5b8890512b60c9c387820717462d8422883c904b21bac5d382c70cca2dfc05c84f505510b1e19b870f09fa483c482832712b6081c12c92d10b4a2e8c3758ba716e22d841e4845112821b940148b7116fe13d415480b91182064caaa839c84b32dc45b083c91746114427e93c716fe02e427a865b058e0962236cafb0a7e109a103c46d040e2502236c57d08d9109e2eb83c908a2109a236c0b3281611b4950941d2a890c1e27c85e1017a0c1a387c33706522eac907870f16e11c8e19b97de8e1f2c0490b88310eb2511c5bf46fb8e6205b2364c243298e1a2a35bc2a701951ab6a9984db10d919d61e686748d4f13e4143420d8baa16f414c81fd0d860cac12087f5041919d6196814705d620748ea93550ed2182433a467781964e4c8244589ac260e02169c58918de0b4c11645898d8220cc2c4978f0526287a335c2eb24251866839877b2069183e8258ecf02ea40722ecc2e910c109862ea826124d9170e25497be8b470f2c1b4444d8c3619da1bdc04d1d4d03f615680ca819b04dc3eb40cb8196517c7d940cba0a23ecc0c28a95019644940bc81771dae408c8818105278a033408293c5030a00dc188875306f64b449da8493281e45e497a40f785e24c0a065c11f152a008c07b80fd020a408c0ba8ed72206032c2268433087a446488880490262047479a911b00e2030413c87792b451136082902302ea113476b40cb819603740618433223116462c88ee3229a106c8a345918b223b7420c8ede8b23107453f45838d5a3a8a13ad14d1cb63b8c13a91468a6f4fc40b944d989b2082419e87f3032a0cf410487f3254607ac05985370316180c499837f081914de19e82090fe64a8c0f580b30d4a5a8c08b8933081a0dfc2458487031e146c29086cd2e15141615e814911911366104833d0166521a25fc159254d12ee0da828d03f6597a25bc94d12da5b1c4c5409989d60262255c1510215128e2f786de89370a642d6445b85b619ac25144238bda13642678aa4882f4e8c1e687b70e850f0627f838f801a1472179c6fb05e60d82112c273095219241124367a78a5bd2084c109023d0d0e1a891e0860f109c3c997d085f71154229930284c30dbc13042eba41a051c29b845a85cb5ed401d42d386521a740fe829905f50b062dd94ec841f481c01d40ed8532285414a89ff052229240e880ed147a083c1608a25068e1324a2a42c189d611cc32f82b7028e50d4391875702fa0d6c16d420f83a20a640768a3d09d611cc50a82c1148a083c51282b70503051c42b977a841f0a641488a490582291450a82e903a2197c14a89ff0bde0a2c1078347050206c416e875f102e589c01d42c185320a443758a4881db0a6450a829114920b0451280ed05a61bac52242d391721ba452340ed85320b0451282911492003450a829d05360b9452288b9148e253c0e8929305a6055c076852085cb0a6414a89ff0522292416cc5ef11dd0b4e4288a452006388425584ad24a10b0614c829513fe0a44524815109fa4aaa149c2b50baa) (ReplayFast.packedGroup 6 0x34c13d80b503520a4425284e504150a4602180d304f602d413bc3a1036622ca05ac0b5035203f4025837b00a2013c22e9609115224bc2dd82910516489c1ec89cd12a64a04228883323321fa413b94ec85231754148895325621fd48e8928b11ad0a462ea82fb132625d4b3088310eb212da05ac1a900c2006c010806500ce0abc05a83e501960a441c0898e84f7010c06981a900c2019413d853d055e032c14c93ad10f514f6021827b2c1251f41d0895288bb0f94b0489f884f7010c06981a901fa012c028827b115a1abc20dc3a112b10f960308065055e22041c2c299019509ee02180d303520e14028804b04f60f9420a850302e109eea3e827b04150f9603080510096019415780cb108a0a643578858870b0184032940b05f60abc06582990742216217dc4fb094906a617d89e100c20144027801f009601941bd9609055e21bc0d489a50196068c14690bd2182227420d83d912910bee4f383a1129212944b492b5070a20ba069c04307423fc417d894501a60194033857f00a2013c02684dc81a70f9417d80d30742238c00e801b009a48b447781532a5224f21f2c04d1fc9034e7f8804f009a034c1f2818305f6117429e8983128914f6025804d017a3a5a22ec051009a2264447888d07123f621f2c0d31fe20d1c22e89c1113a06d400e801b003e00841f282fb150111761a380fd01a63fc422e877f0742223222ec89900c60194033857f11420bf49c440d39196034c1a380fd110910661a087fc81a7232c7f8806500ce034c36f86610afe1172069c183110a3fc44618051009617b445980bd01a63bac1c4841888bb3fc4467845d118512c642280ca830712c40c1859488bb15748be4419916e06d44b240d380a2013c02580d2880b273445481b511ad0f96025837b00a2013c86f841b21c50e86025805106f601347ff841b1fe90bee27f84a484ef106c29e90e284b7019403182fd0096013446782e32cd9034e76290d90836436a021c27700860f9420280d30302034c13b804307ca139496a88310fa20bc49ec89a481a709dc02183e5080a139496a88310fa220cc3ef865501a6096c2ae867084b725344d68f2312d9034e03280430a7609dc1f2840500ce15fc27292d510664c9441886550d32018c27d80d3131625b423982ff135a16dc2ab87c90c865d3417d40d384ee105403280430a760f9420280670afe106427292d510661fa43ef97710a82157412d969b0c0216ec1d0804d0ade034c22e87970f82138c803425b80a2013c025828b07b215bc12d88a92f6a21122b7c04b009a3a9220cc27700860f94964840589ca4b54417850f003a006c00f80210dda10644f08385150215bc4c38969071210140a08151050e23ea2b7d2d510621e9432a896908e60e2425343858dea49dc27284fb130e25a49cc892528fa26941c2886e8833106427292d510621d644ba84b7a88e235a20cc4e508424b521f2c04307ca1bac37689e713f216e44bd94a9104a1f7c3f489b90ba60144027804b11223c8c2ab88ad12b217ec14583d887cb09dc021841907ca279c4fc97b5110259fc4dc43e58a761ba427f84fd13da27842ae83e48833010c13b92a50daa13fc27e8419096e1eb44d6441980ca14ec033857f003a006c00f802108322a044c389692d8e1eb44d244198aba01347f142fb809a3f12021c04304ee139417d86eb0dda10642b789c1139a25942fbc421170915be028804f0f42198c2a985510bd215544a48953111a5414931979488330144027895913a617a4a0942fb808609dc028804f00ca019c20c8ff105f617dc4ac42fb84ee0144027856f129a17a417d854e8adf0144027801d0036007c010806500ce15bc2fb8a808adf1934272805100965d6441887d10ade246c35486708adf1394bac88330fd219cc48885bb0ade1aa62b189428adf013c025856f0a465a241458859244e2232339c051009e019403385f78bd2107e209854e883313944a289c1138e13fc4e9864d2eb220c43e886711382158c4ce43ddac7221da17dc06500ce1602125c6c30fea148a021c27700861bac37684e500c20144027806505f625a44e089e713c21e843319267055a154c2a88833105e165c2d38555264a1bd44d2964b26ca47bc0cf8327049621ba17dc2fb00a2013c1ee94a9104a20743f491d124ce274c3d08663115a15442aa950487bb0184028804b009a01944e687a1055a22a414a85f685f725ec4ba820b866e075632083f48087018c030804d00ca010c4b481d50dde0bfcbda82af12da106442e41d59fe22592021c27707ba010c4f39267105e47c40c08063009a019437797b510de0bfcb08833505e2501447d404384ee0f7420f89f124ce20cc3f482770a0e19cc02197b50ddd010e41f806300c20144027804300960134032887705fe0abc14c852313d23eac10581d505f519ce028804b009a3fdc74f841b1fdd17de4cf8faa883f09dc1ee806300c2019437782ff2f6a0abc20e926710621f44328804d05e219c47de85f71f451076026888108330bc414c8fa287bb143c272804b009a3fc436a86e909fa27344e089c712fe1a5c32889c3079a11cc0a0953f0f761ee44d0899c84ef018c028804b009a019422283dd1fe21bac33982771382271c00087d912ca0bfc4bf82f109ce3f0a13bc04b00a211141ee867300c6018403280670dd6)) (q (ReplayFast.packedGroup 6 0x53e0a382b50662053ca9f424b8baa092a0d0c63b0c9a0ca415a82f106e609ccab286892a3a0bec095876f101a06841af867101b615a414f4307866e511c9ae91dc85fb16e431c977d07121f6c92b83ef0dea1fe49aa83552d350bee15a8329300a0b3a15fc6410b8a1c52148c3ad0762465a143c5a70b3e039c296427b852a032a13bc4d5283214740aa89c88037006c26c425b803612aa129c01b0931094600d879c821f006c087423780360c4a119c01b0e65063e00d818e8217006c08540bf803602fa110c01b0c05087e00d88428423006c12841f780361eca0d4c01b1281054e00d847e8297006c10840fd803624ea069c01b125502d600d89268107006c129407d8036052a033c01b1241019600d891c80c7006c48c40618036245202bc01b121d014600d8740805f006c017404f803601f2026c5bb0e79010ea98959a80431754041401f8b6e54aa00dc0210036007c4f080d31196231c4d24021803e006c18082fb00ae034c010804325be20dc92f865712e9010e0698043089e01440278811060622a42c397990aaa58144e68557136500863fa964d11ad006e00f80d300360084026887b2c72235a026c0d30baa010c2278421170a120c42e40218036034c00f89e110de25a419992b48037007c01084b50036010c0318051009a019403089e111f625a4464833d066e18a433782f50a162e6a030c01f0036034c02b890512ea232432b82b124be235c41882e32eed015e2dc80d30baa010c2278051009e190419b822127ea026c94182950cae15544b29605111d008606986bf003e1bbc032806305fe008417182f1119d00860268fc6803f006c04386492f6a015c01080d300ce007c03088ae803f007c4259767119d019e465801f11f50086324802100ce0d04af1858912e101860698043089e1754b0e88330fd20f743f1925b109a0d04107401f86020c2c0c09639003d015e04386ed0351012e2e5820c803f21341858876803b05744e4401b81a602d400d801d0dda007c326865712d9007e02180b500360074376801f0a2e034c02584f700ad012e025806500c60bfc02696a701a61b1441791f102820bc4a27898b02a223fa02bc01d0dda0504069896d12d2257c32685d502a21ed4474401f803602d400e86ed0086145c0a080d300c6019400f846503d20f2c17f84f101a6015c1b489d504b5015e026804b0f0625b200fc4c10036018c030806500ce007c1a08236803f019c02180612c2611ba00ec043010e0184033851d02b21aec3c8821e803703f400d8975003a034c00f8969127213b4105401f803a0504069895f02a20de413b401d81a6010c232897502a6136c0fb401b81fa0504069804304f6054400d8465003a264c4f085a3125d0076069801d0bee261a00ec0d309b65e0402b8924803709ec0a880b50282034c35f801d0036007c01082c904660a1c49e9781103a52a4540428781a6499c41786f5050e0f34a548986850f034c933882f24ee010c227806300960134032953f291a0c1c4bf88930f4222f417e898b2bb60ba4b5242338d7e0b244c9823312a509ee13d80b501a60de435f834d009a3f8213dd20f00c601840328067046d08ce4239266816b08cc0a880430a16034c35f804d016909de474828712e908ce021850b00c60184026806500ce08dc7f28311009a010c285850d1faa018c7c4835706b23ecc9d88fc683070bf401b40fd81fa010c026850b201103f6025804d057e034c021851701fa46e4278837902a7483c4af40fd809a13dc80240d38086012c02680d30a16145c07e8183057d03f607e80d30086142c0a980fd0086279c23289590bae034c285844f046658544fc83370c820884af3828b052a220445685cf01663e7c99d423392f6139c119425b809a3f0a119c9f1009a018c03282ff05e23f0a0c1c0fd01a6018c0308065126a060c4cb84db13f21bb4bda89f113ce0bfc157841c8307010c0308067241e11ba0a9d40f132d03f67f880d30086019403386eb0a16145c288857f00ca018c17e804b009a0fb412d40d381a603f40a982331fe2019403182f500c20ab4027818304ee2704465889d0cba0cdc17182b30bbe06d425d90cf067a21ba13bc4b1067a09ea0c1c04f13c2235c17188a9080a0a548634153868e060a07ec23300c6007400d804d00ca0bd407e83c711ae24144c982e302a6051c7ae40fd85220c9c7f880fd1382232c47d85270c820b8cb8e889d0bde25a403f88b9130e23bc0c040fd84660a441a28043089e03f4032806305ea09dc1bd888506924d621bdc04f009615b213bc3271fe20134145827705c63f1a17dc33706522412148c23300c6007400d806505ea09ec1e3899311ae24141948153028e0b8c812427b866e01347ea42779196230c2e9855e846758240308065055e09dc028804f009613fcadc95f501c208cc9d242778086018403393ad08dd087e10f846e81a7034c021844f13ce0144027804d01fa0cdc45682770f42274c2e9809b0aaa137213bc063009a01944f882ff05e23f1a0d4c051009e008403280672f8e166c2cb84130c41034e22e89e6816b0d347f240438086034c0d4806100a2013c025806504f602d414882af07ca032c42283d904ed0a4602180d304f602d40d48291126a0bec4cb84db066e52a48b6881d067a4834a80890c85f70bec20d42918086) (q (ReplayFast.packedGroup 6 0xafe3418c810925066632384c7090a1a420cac6230c660c640ca82bd29325e94aa4807703de0464b4b86dd254e05bc28a8517092210fc221816f28ba1bac0cc80450c82023419b8fb4811b24244df82e3274e02340de41999f8a117c162835503310aaeb9886bc852313dc0e8428f92b60d2c7e4426984d23094bda894a84d31004612844b04d207441438659163d0a1e2ea82be84d3139416485ab184a112c23283d305be17a414892731576561c05b840f04d2100414381fb18360a3c31f82aa85bf0e0c60e926b0aae306a148c2c90be2309422585d505220c1c2cc85cb163e0a1c2008c1b0cb218fcb91429188962dd41648c25052251f414342918e0608342e58c22850f0a1c27884f714b10a1e53784eb14c507767a68f331e7638347a8893f075a0774019968484cf11cc44441b787f61eec3df92df036d087e1a2895b0091076e2a996290a99076613382a683a70adc16f41cf8c461f2a0c9c4ef0ce905a60ed8734824f049c1ff40e5861e0392067c441019d04ae35289ca82530e8c148410f8b5e0a1a082c6a50741040e93e85c881ef18744e240e58636043a06ac137042902fe35180be819f039421d40a386ee188c314821f0d1901b6233806c80a710d42d98287085901267ea804922e2014c8358177252640c2029ca9522d601248b8812f2062137c9f8802b1e8a014c8b694bf0e3e1db43c083e7178d014e0248a950a310126a2f81310092459483580cf226a04a4051916b020a03dc21e95930eea524c9f8916322d2398c06a805307fd03de0249165014645ac082906b019e15249f880d4814701248b294b120620edc8358175249611fc7744049a0d60124a589031026244d40ba924b1dd2457c01180a306b6032a024d3f122d60e8c8358049019e04c406acf4501aa45aa06ec217061103568358035226a0d6c87d812b01ee44d40e981d921ae42cc0c9810322bd033e06e80d5019e45a4731955b1dd104161d68105085e45a2082c3a3075245941b59162813b073ca4b40899a12517c6a280891b0a0d6c0988d9a8113517c6a28089197e047c08281751a59022604e8c990112028c6d9409da7e2517c08f809d02d111fe015959484cb17542eb8c1880b3099427a838900b1117635a85cd0075107e2e9951a883b0f3427781472de6184c303860d0c2a5f5220dc5ed0b31104e19b86711dfa4772202c147086d0fee27597ea87db220c62b43e5810e1dea1eec10907b32a549f894c4874311f415e84c686f31d1c16cd4cf05b10c1e1e985a084b310fcacc93f281a3034437486eb04b10b6641c8cd508de04ec29041c1892a212424940d181a21dfc1bc80d1038202e409986610d420f9c3238b9b096a12e408482210a4211bc0738b9f192646dc14b41c18742171416c83070bde034433093b909ca2bd45b28b750cba136c5cd932705c215541ec81c1248a208c30b977687b3136c2e28609272a1eec3f494ed16f50e861d0830716fd0e86068853b060e0e844cc866116f60034373868b2fa6148216cc2d901a10e8632380d0860f17bc06886470a4e0c1c330853b0d921a8408493c0860f2bcc4778b6700fe190c5b440d181a20962096c5590aba2e42068c37905ee5ed4068830707ce4a741bd8327025a1a047e3412d874204b451543a18742284c4cd8afc874311cc34d865111d61d5ca23412d921218445c340d1825a0c1c57f8ba70cbe03445b784ff278e5ea405c861b0a4e5ed4519842317121a6c23986b917260c9c4db40d1860e2bfc32f812d174e1bc45c484eb07b202e41d083832e26155440d87cf01a20fea1d0c47307410f6623984eb07120e8625387a70f2601bc0c04307860e2dfc5be80d116f628a44418b768383275c0e08b74860f0de45ba84db07ce0dec804425984b204b6320837907420c1c5ba812d13ae02e441180ad15e90c1e1bc864107424e9c1838af6825b2dd44728b7b09b604b21d0cb7d274e2e221bdd3f1152a047c08e8493005601e41c0425986f22e2c5d38b7f06f62dc412c8ba285532e9c5808b7f0c7a01fc2928b9484b30de45c584e7079617bc22882a901721994090875b04b10dee5bf8ba709fe2c0427582e905ee18f46d6807e86f307041b9c6f1078d070616c850103822dbc1b98af283830b640e08b7d15ea0dce19b91dd10460d3e3ac8712838313d428084fd035256ec9689293038202e48e083891fe5070633281c11181081e259804e827b0dcc556820715422a9c1a786e902790d3e5538373155a081c550837901a204f6555813d153e11cc34d865129522094411932511f1081e09e8373155a1bc4555820709fa2a7c328940f1536477441187d10ce20d3c5534373827a2a7c1b98aa1241e2a742798e4110621d64a238a8c86f30c244fe4373953e13a409e82f10c7a2a9c8e9834f8ac62a8a184c2990d6d04f65548373069e0c241b98aad027a2aac54e84f906f24a6a09ec373155a2a7c09e8aab256a0de641786f529522a9a09ec373155a2a7c27b834f06f213ec1b98aad153e13dc1a78aa1027a2a6c1848aab24c24ad2184c6ed25d22a9c2e6830913f90de6376917a86e70dcc3bf8a9c86e74c9c2aa86eb12ce2a8454f96c712f202e21abc07700f2107a12fc25f1d590cce14a83da866316ec2db8bc486272cfc185d6a706aa0fa217dc1e917c50a7e0cf923b0ff6592a139c2e92cb1) (ReplayFast.packedGroup 6 0x3e618c8311068e006c07c40fb8c76194cbf640f98d9e1b5437486eb0d4203e4a5881bb02e6561c07a40f98dd21bac28d810d06f603d61f482f719ce5a9a078d6e109a6494c31683de811f023c11a40e99dc240a206bc3750549029639d93250a4a07f419791eb27da4dbc11485f307d65e3a025cb3700962cf406b84e5014a2ce40748b3b0c722c8427e84ff16562c5c9d4819316122be400d803b05e23c32074c0e91612012c4208b3c81d3012c59e80e90cca179c06b84e509fa13fc3748b2b16422c5c1e5846d02422a443dd927d07f62be2052c0d700962cf405284fd165502960258b3d014a1dfc58b40a580962cf420a86eb001a0294b0a83790dcd02960258b3d0dd603a43328b3b03262be49b187e11522155405240e9966a035c0258b3d01d22ce42ae84fd09fe2cac59096c7162d03a6074804b167a198459a80d709fa13fc5958b21162e4524b6340e980961bac59e40d780962cf406b86eb001a4eec28e8a91031a0a543d780ca81af012c59e8b3901ae2cec31c94a905e2208c40e87d1241a5b9c59a86652c1e2a44a108af9289e05040a395bb1655035e59c804b167a1ba43988b350aee0bdc2ae85e28097035cbda803b01d22be41b7804b161103a6074883723f220bc37a94a916761064bda8b3900760bc414c833506bd03a607480d781ae2cea074c41902a62ce4595864d2cc5035e06b8b2b09e203ec58480e90076006c1318af881d3190419d83f481af483c074814101ae2be43538b1681d3035c57c86412dc20e5419683f5166d035e57280fd162e2c8401d86410bc2424206ad409016607b2054c8750cc64c1a04fd56d01334eb431840838a1e143434984110fca0602040caef017a306202ed40f052d015e039827e809f082403683230016058402782f7096a4aa2027c04f2be2528c03694df04120c8c15e800b0152188c31481612d2e015c06b86dd2552144c117844329260b240b882c522b1015e03682090646002c0b080d5096a0dda027c20900da0c8c005809901ae020c00580e900da537c1048323057a02a4122805701ae020404c86292d2e03c42898445009e169436e805c809f03c42898081001603a403694df04120c8c15e80a9048a015c22280d7009e5a5c35286292f6a026411592410aa20174953800d037a0f1404f405d8592017202bd7410182015c2d040f1801601b4104832302c24aa206bc20900da0c8c005816101ab1454954409982761f5a041c377009e073a040c00b041201b419194df057a02a43118161045d01b60ab800a80cf0b142778908809f07bc041400b809e12d4005405d809203e4065404f80ba013c09d878905e9013e027851a80bb013c28d820900ba002c1248561059648ec03681ef01320afc0aa806680db538cb7a824d02aa0c8a02ec519009f002c040805d009e145c349404f849208242b0805d01e21e24bd2813b0646013c0aa806c80bb092491d800b0596020410480d52dea0c8c16694e309a20924095856100ba0c74227819f0d4a4a4c1a897730eea05cc32381990922192c1ba80f501ae10042258045259e04941438c4c824b0fdc3c58825295103d63b08401008a136c13483370cdd035e8458439223903563c491b702e50206005824903de0f0c104857b0ac20174040851d013218cc18e82cb247606ac141843101ea0d4204cc1ef0d4a0b1a040c3c303de0882022c29101322f3a005c2492476011416580d5001607bcb0b94772ade125a005c0d500ba082409586ef01960124022862906460c740408561059a0b2c12483550016397a046c4290895002e37780cb01ae01241aa8f3f006e023491d8779025e0d4409297732bba455c0059143087e110c28994c480170eac00540f986aa456206ac05d041204ac3778081008a18a41918155006d0116040805d049204ac165804524765fc42bb80d4808b0b2c124804524765fc2022c05d025602bc02240d58dde023402440af866e1bbc02440818f12017409586ef248e504428e405d841204ac02e861b0c52189c3308665064602040578789282102be953954302aa1254289800d13de06040de824305d2027e2c883090919023607c80ca8103017433082cb05561b3c0408789248e1472040c05d05960aac367803680bb0b2c1558249254e53cc104856102560b34352819506460b7c0a88505029a0c1c10a80d502aa5fc42bb811700ba01cc0d3936b005e11ec26386372d4e5a64046848880bb082416f824905964a9ca7997f10aee0b34095856105560654191821502aa035436e83070d4a085c0d5802d090e01740f18315049e02bc288867d010241d466f823106b20d6c895408180660e44386809f01020c2c12f40af815e081c28d424fa9362d6c1da851a80bb4dac333810d00ea017210ac2df02e6062c10a92a70412092416582cd02561584155819506461b7416f81732a86145c2248515060e0544a79824f00f607bcb688275873209d41b5805f2d3109d60e8866f19ce164413a84eb175d093e953820904920b2c166812b0ac20aac0ca83230dba0b7c0b995430a2e112428a830702a253cc12785b5035600b40ed839b074207443378ce706d5017e48482c509b6017a1d0c36b137e0b8cb4c8909058a11cc320877d09b649121b5c577069716447e2830987b60114b078181180657b46054307825e14da16fc2cb1741))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4406c82e92dce02b405c40d981b20bc47da40f583022e8c57e8a3105d2194c31c847510461d643e8960d0aaa04b405c96d101c706c416e40ab80021ba437580ab174e2bfc0c0864105c652a444b8337104620a409e874f23f20344102948506be2d7c0cf97048157000437486a101562c040de80e30bde034457885710c7202cc19b82f1295220944118829264a1f448fc96e706be02e414581ed053e012a071d71b027902ae00080e301ea13f44a3842916ba03441bd80aa81eb1ba400080e3174618e41748b8701ea2d749d38b7a81eb1bac0008b8728fa2db427782f701ea36b419c40f580021b546d0833881cb44c436a912881c718f400080e501c60dca078c0d10279039600086e90dd6038c1548b8a81c7038c1ea880e81c70ba4b73853f0171036600693f1018f124cb45804a81830adc239858f07f611ccbae40ab86923f8200bd4a9103a483418182010b1a0ca432085b9056a10dca7c882923f2208c3a782f126820d7c1b082d103ae0614ad2851b0e3a113c39680170ac6069204ec3cb036d024eb218362812304b4b63408f82da019c0b54071874e0fc4298871080cf059c047849280bf5afc37d4043865a02842399717103a5eea011c3cd0712139c41e953e802f16e4021400f958a2b84bb0863d05e219442ae951e80031bac3748001001e008c02f801700e2242415086d10d9a13fc28384e51fba47844e180b70d36019ca25832105620c9c4ea9699058a26fc1e685d708e619049aa882510461e4c215849f1a1a2012033c9c301920a9c438802703b6275416282e300ce0a547d2407189fa207a00bc0170dd61ba400784e509fe13f40a089d52d320b1448483cd137e54fc37b88272951005e02f800f00021bac03892b3002d01c6375800f13aa000402f80230dd25b14006851b08d253140ae92a727fa03d202fd2930046003c00086e90dd6017c27f84fd020e4e8408e832528960c9ca2689d52d320b1448481f90412486c3de89f50c1d017e9f8800100be0c943118633152a125202fd2ab0046000454a851b021e0e2a011d45f0002143c28a8517001e1bac02f802280cf06f454c8a9715260bf4547405f82b20554a6292a905861b92011c81f0046017c00bc0671fc1003e007945f001e1bac17b80010a1e145428b80172556207c01191e10249017e2f687e70891008e95580e3018e03042f680932e65005e00b84bf2a85005e0aa874b02920564aa392a70396094c011801700e216445f690d11625008e00b80710b222ad200bd23d0925003e0078001002e4a4c7db4017802e003c0009055204e05d476d4017801e000400b802309fe046c7db4023802e0004011805f0a362a54150405f821e494c2f697328047003c00b80010a8e02443a58667018257dc08692e300e6146c0e4800d037a008c7d1805f1f8613ac4f1405fa1a23f0c2758aca80472b048688c30802f008c9539421002e017c03640719f7e3f0c24e8fba80db0574a62405fa842192c000874b0dd21bac254800d030206f48ec880d0eaa511c6188c3b2bda30a2011c00f002e13fc9df807126f200047db4017801e0004a2581071f6d003e37582f680171c1454186ad02d1000636a834700da002c00086eb05ee003c9f8816b2b0e005c754902b02f2404200bc0171d5e05dc771401782ea05ec82e400f8dd60bdc39f4001801601b41a386d500020cf40b7816d2b0e4fc41ef40018dd6275400086eb0dd25a64005806d068e1b4c36a86a10a3603c4484800f27e205ac0b6830f0ab60dea007c2a7002e0f7c00784db24a61194347400b80da0d1c36986d50dd21bac35085170a2a062c0c6805f28ba561c004823d0182167401380250046110c26f82f7001602ac4849699137e1a841a38009054e0bdc060802309be51742ce84430b6a1054ac3847309d609b406c832702c61ab443481dd01ca27948109115013a3932072c3830c72194438386aa81b3167c27584730d3627541a382a706460ac4320897106ea3ebc4f286510a865de44ca400b868e0cf400594ad03ca0e5a055c2a71f462a0c4f287051f82136c347840d076606b40e6816909d609b48a88e5b229a42b425683ad01b25fd202fc51700da0d1c36a86e90dd602ac02f80e501d30a9c17b81c715061a3c07484db2b761c12072c18d068e141419e84df29be013c12994ad03ca0ab40f9839905ee0d2a02fc0ab031a145428b806d068e1b5437486eb01ca03f4282833d2d32137ca6f804f04a652b40f2839900be0744673866e81cb01b436a80e52b761bac48440e58dd627540558185027502ae28a851700da1b4c36a86e90dd6517c1a380f902ca058405594df09260df402880e501ed049615381c70e0a05a42758fc281f349cc07c82f7025503e6206954102e101b61a386d30daa1bac0a8814d063603e40c2851702aa14540ab9543025e01b409289d5121204ec939840d02e30b14033846b0b0504ee37586e92d3219044df82e310424e9c50a41258dd60bdc374812b0d42124c092836d0ba214a2095d273081a0dfc23593ef06d5049621f844480db1bac18880f905ee04bc1a39543031a055c28a851702a21b4c36a86e900da006ca5681e5055a07acb61844904e903e61a380f90d421b54369814d06360c4409286eb0d9e0c6409582a705ee0c4a095d587021a05cc0dd851a824b0c1ca58856b0a35) (ReplayFast.packedGroup 6 0x3d607a8a2b0526286207ac5d5089e037414c925b01961fd4b3991d10d8604ccbec4093889e00740189719083216d4bda8093189a316c1f68a6e81270d04bda804901ea024c09d833514d104ee2ea862b0bf1024ebda809314d504be03d807308dd00760188087253a192400e894e825b0dbc3e98c4682570604624963b14d5043e5c18b8711065ed4515408b854e1c140654069827a0146153827a80631bb4000803100d201442f240898aba107a028d7b500d2014401880010112022c51b40898112000401886ed00d25ed41164089ae720142034c051006200041a0864902a65ed40348a6f041e288c3a28a6280d301a46358c5716961d1461e40698c7a0cd44418089189a012c03f8c2e80a300c400086ed03021924028833f15120d04b098c6f17ce0cd432181a300d22d3c17b9683056615141f9912e80d30cd414c82230e721d3ca428b4e80a31bb40c0803100022ea4bda822d2d065c7a018c6ed00a20604087803100d20d042b9410f806201a4bda86ed00a20d04519410d830e0bbc1b0403180d21ac419386ed00a206042ea810f006207f4361836f041a1cdc9b78bd48063043c08697b50dda01440c0803100d21ac419385d514d6287c32c95252c9a20ec0f881f90af21fd40a085ad0aea17fc2f58a4d07ae052a087d7b500a21bb40868181053229ac4f2830100d21ac419385d50002287c32c952514be07e42c9857514a613cc169410d80d20c9cb1540ff8cae13cc0104069ac2601a2071c1a323d65b7c111409385460602034c6ed00a25ed407f806902a6038a034c6ed2f6a014407f8a5f012613940c081e9000228cc03484fb14d6051c2d14069807614940c0979510661fa43c980310baa1a6452980690792109c160828b13ca126c3f780b70bd607e41a6828481ff1bb4028818101261394bca88330fd207a42ea836f24b603fc27d8153073d03fe27286ed00a20604bca88330fd2148c2ea925b075e0a6441887a50e7658e419a85c10a720bb41778b2f137e116432b8473113e24c425340938dda01440c097b50baa00041f28087011a5e5441988370fd247e40718299066a024c92d40e38076297c5358745143d023627b84f104d101a65228a532562498c9c34051af6a0144034808d143a0d3c41887f1085229a42748a5c811b0144034800129fa2872034c05105e2218c172405180d20d04086808d0c7a014417881bd0566038c62f85db13bd038e159833505e2193434c882d0a8a11c41ba80870e35014637682f70002014417883352e5901463248050811b0cd40444051821a01a40de94d101fe085c00086ed010e48142cb808d01c625c4248889b2bc6053402840e3887e09640df8552811b0ba4326844d087e0234a2488310eb21f44b06855501c6153a034c10d01fe085c32686990dda2bf4174810f0a4a18eca3380b900d20bdc159882d066a473c0d1854508e204f485383750bd65fcc30d8087092101a607f810d15fa043c19380690e9a1d54389410f81fe2e44086d639021903fe00094fd01fe043614c94e5009503fe00094fd037903e61728b8301f20a6462340f9988e03e4b0a8bc506620b94b08836f0ece31343f4877f001a1d1c33d8bf681f33124178932b05c903d619a8a69123e29aa063c74317fa13c460c40ab80021bba015c11d023e01dc01580290386076a038c07f03a1019e9058b78802b17bca0e8014801f05a406540018dd61ba400080ab001e06040de82e9117230ec07282f7078e3414194863d11563152007c6e9000202ac07c800f001a0ca431e82f1056a01c42dc959b104a019c4114071856a0bc431e8329001a0f1c5988147289e1d9c3b28067a64a1d3c1688111018d003e07c80ab0dd203d4b0580670bda17bc2f3800e80cf1ba405580f90dd6000400b80f5078e019c32982e905ee0034350807106920814072810f030a24dcb52810d01fe1d4a087c329056e0d84bbb8772821b146c39f83fd0776324c1c040e5a7e2517c949840906f501c6b1a86e507b253140ae81630541019e05583290dd2000407c80f5078e0ba437582f7002e085c00686a109ca142c36a84ff0da2039489b913900ce01c472a400f9572175c00740f98dd61ba400080ab002e03e42dc832d042e003432082b5021e1014086410f856a0cb49aa881d241a4bb441491f910461d643a78825264a0b8ca42924f21ca4824168835f04020444ad2829b09261c5c38e83750e5e1cb40d282d729ce06e2086c32d165e13f40e240f9969a0f1c1948c59028e43943b28759288e30fa056c3fd0925005e05580010dd21bac00b946b015a2d34543933d053248343b7969906bd03de2eb925a815b02ac37586e90002005ca3580ad056e16e432082f7068a0b8c21b84bd02ee0392056ca1f0c825c249aa4017815a03d4196863926aa2074906801709ca13f417596111431005e006801681eb0cb431c93552f3a208a056c69d015a288415b82e90ca603d417b895b068a0f1c8979131011229b431e84c50986594207aca21056e139427e8a6114da11cc14040ad85325a6499540ab8dd61ba400080ab01ea02b45d38aff1466036617186411e1902b637586e9000202ac07a80ad00021ba4580865305d21bac05580f5146a0a6417b895b068a0f1c072912f06be367c0448b8b0c7a0acc2618776815b18e417b895b068a4d544128823264a)) (q (ReplayFast.packedGroup 6 0x18d212bc01d0c5d094e00e9370849f00742054249803a1002122c01d2b11090e00e895a847b00742044237803a366211ac01d2d3108c600e9474845f0074541422d803a471a055c01d015508ae00e89f6845300744c84225803a31c2111c01d13e5087e00e88d4843700744684219803a2c0210ac01d1661084600e8b28841f0074567420d803a2b82104c01d1589081e00e897283e700745b841f1803a2fca0f6c01d18d907ae00e8a8683d300745f241e3803a30520eec01d187d076600e8ba683af00745bf41cb803a240a0e4c01d1201071e00e8c58838b00745c541c3803a308a0e0c01d163906fe00e8b50836f007463c41ad803a2d320d5c01d15d5069e00e8c84834b007457741a3803a30d20d0c01d1885067600e8baa8337007463e4199803a30ea0cac01d169105fe00e8c1082ef00745734173803a30620b8c01d17d105be00e8c8282d700745454169803a2e8a0aec01d17f9056e00e8c5c82a7007462a414d803a31d20a5c01d0689052600e8bb4827700745f04137803a2aca096c01d179904ae00e8b0e824700745b04113803a291a087c01d14d9041600e8a608203007452a40f9803a28d207ac01d1895033600e8c2c80af00745ca4019803a006433f868700ae0d1423c89c902ba059c09b80cd09ae4ec40f6407d8fae57040ce40578cf219fc29581050576096a017c0612ffe08dc19283e107c60af401740198002007405a86a30cf219fc34389c908f24fe409b8057224e570c2ce85b10b4a533c9d881230031015e33f86870d4619e42958685139204041b38137016a056c451801d00fa066c17a811327621e2402b828e81e70ebc1d8828881db0074a3540e18b4a165c35081d901de005206fc8e724bd035e00095128153494ca2e8520814b1eec3df87930e4e46d40bf844f030a148204fc01d142e288450e8017066e52a440e91d100da288c32b85d5013e1b02036c001001a024c024945500da49f204fc4f7142d0266000815109a9005e4fd8099003a288400b8a23142e195c21097288133287402889fa8127007410f400f854e003a047d1fb0d8902269f6804a80a7014c13e4087812600ea041c61d011d01ee4d594c880eb0ad4182406b8c9e0222018c69b01810076018801d00ea021c035809880eb4fc4041803105ee01d4038c9d51f8d007601893ad003a00c4043929d02ca148200ec031003a01d4041818105ee0bc48ab914f07e2397a00ec075003a020c0c0863d0de22f4c5e4852500e206f203ac649003a027c27f8087010600c4bda939b0d6a1ae42cb80a500ea058c0ae811727e2148409780f305fe032c054849108f610bc03d846f0786152c24d80de80f700c404386b900ea058c0ae93f100f61482054c52f00f7039c5cf407580625ed404384950926026423e807500f201ec1df83bb02320abc9c240a580621ae49cd801d013e13fc04380832f6a1b6417b86272d0214840798040813f021c00e803101c214740b1809f0d6a165ca6286dc813f00c400e80e10e62020cbda86f10d3e186c35986dd0dc216942f781d90116032c0b4833309d65e7a041c031003a1984b0a8645010e07045cc93270152335201ec2f72059007606b801d007a00c434f8087253a4ba432493ad0a4214642e693f7014a027ca62809902ca07a42d4807b077e23c40419009270a0fc40c0914f235219b48d940d7af6a007401e8031010e4a7432493ad0a420d04b4080a50316554423d84930132542403d88f1270a035c0c0401d8c9200c49cd8087003a277424a401d810e00c435c801d0982058c28e80ed0866140a076c0310d72058c0ae885a81af2a146359565174900f601886452c2a021c0e080a5007a1482054c137015222c2052c03102c64a7201ec0310c8a4ba42e680f501ae00f41c2845c807b035c227801d01da0f2c01892e90b9a16d4b0a80870c8a070494e869b0a4a190c05280f90cc611341ba841902c600f405c83bd0a66174c27287cd0faa1f1c3f591d10f1a1fe496a83f90bfa086451b40f980625854043864503822e6c10d87e0814b190c06b803125d217340769615010e19140e081110b6a4a74193801d056a058c1de84e5014a03e4992810f05c219aa087cb990d26549c22640f98ea220cc16882e32f2a288a052c2b50c86068c052885481af00c4b0a80870c8a070408892e90b9a4a74193801d01f22a14635841902562e9461e864b089a11cc06b40f9803a03b41e58031253a0c9cb0a80870c8a070407c845d0832058c5c883bd185207f427284732d9503e60189615010e19140e0811125d2173494e8327003a1a6c292864301f2043c095844d06ea47ac20c87cd16f62bf423995348257068c3218b9b0fc20b842aa895505a9043e20c8a3081f300c497485cd010e007434d82b50fa6297423984e90cae1f243b2883130120c0a07ac211243a4e72076c0f500624ba42e69615010e19140e0929d0832058c0f482fb14922d8c07681a304ae19da07ac0312c2a19145ec845d17a6024eb1c804a803b00c494f801d2f6a024c07c810f025a04ac32682248127024c3fe81632c2a191401880870381024e0498031010e1482049d7b5003a024c07c80f5025b29bc5c6963b18ad03d600e809301f25ed422780f5021e04ac3f1898513020682087c10f171103d6018961501265ed400e80f5179229a45c380870259) (q (ReplayFast.packedGroup 6 0x6d41e680bd00b22974282801b067a047c0e884db066e3f4202cc1fb11ba5eb201bc09900820004921927d004e06f40158037156e2b74b638555264e0f6a01bc09900820004921927d004e06f40158473006e01040009243181606f402786970c82202201bc001037a0264020924324fa009c015804f017a0164052953317b6006c1538a7b0b8e22541468d01023632e2015cc1f15962fe402c8c4e804f00042f3804124fa490c01592ef006e0c34188802700b601540384027837a000492185e700564f1c35096d10aa6076c1dc846b004e591406484c70c8e0bdc1e2858108c20734284850d02c605947df8fbd1f72385c0938f12806f00042f381bd008249f4921802b00ee00dc032805b90720bdc0f3806300b501960008064806f00049e392430bce5b442a981db077211acb2284930d2a580c284949f006d01de00085e7037a010493e92430056045c03b96d119aa019203bc1170002179c0de804124fa490c01595c100cb01541e28fc680b700042f392430d422e6c3239327097220e466a81f503ee0b644e7818b06ae01940cb80ac809f0104000927d04ea0384020800124fa490c02d80fb0cce4a4c0a0804f0132006c03b81c102ba0524275847307961334052c7b90eb2511a03bc4f500ee05dc10781370bae11cc1e68451099a008c3dd8407041901de27a8001248602f403b8153279e111a03bc0bd09ea0004921800d014a0964096807708a25ac474e40a5817a13d40008473079a029426640e18082000493e924301f6199c02780990332070c0f8800d020e006c07041078412066414a80bd054e041465c85bd112903ee020800124fa03ec464827480ef3a447698131023a1b6c349807900ee00ac2bd40fb80b6013c0208001061a12d431183770d1620e4a678cd503ee062c0b6405b8082000436f85a700b60c940838fe480b70004020924324fa4bbc035800d009e4a4c02d943d054e08bc7d2405b8c460ddc34594cf27b5013e020800124fa490c02792ef00d6003405482f7046a1094062404f8082000493e924300b6013c290827500360cf4bd1812f2d62060a027c041000249f4921945d009e06040de817f04e605da027c0010082016c02786dd0a1a490c93e818d28be061404c8275003603ec0f280cb04ae0a5409b84510ed503ee0aa80cb04b2095c07d8135028a0a5410640fb8412077407d821082ab57ec058c2351f8d013e020800124fa490c36d827500360cf402796b10a3101ae0b0819880b70104000927d24860264254800d030206f40bf819902ee054c11880bd02c20ba445d805b0bce1eac1c1875f24f1010600080410db20d1c035851d152a147c30f80b080d701aca2f80010cc2189c30d815500e2003424a407185ee01c2035c0990082517c1a386d9000201ac314900d09d623240454161837a05dc0bf8059029904d60d681b7035601640f140418c52010409a944a827f132430c4041808218a4a1e82a68083000409f887d008104fe09880011fc904d600084c8818b21f430c406b8cc200040358347027d01ae0c786610cca00040358135018a0844b8d8b24818b0ba407d8bef186202f40da80c481f7182c07d8c2680d71984332800102c21b640078209151e2afc5618ac10c720ba400685b900d65b9c28e828b101e013c37a83272b35063e32586610cca003c20d81d1031e082455f8ac315821574209418f8cca19840c78135826a2c9a0c7c665031e08440d1860b0331063e33089bf0cc21994007841b03a2171431c818f16462c9414a806a831f1994330800f083607440c7960f1861063e314860b2e7e307c26d882b1851031625090d5018a3b920b0c0010cc204fe17b89bf227904ee000897c801f02ac007413598662b0c0c0865b1855014e07380530866100c29741258fd21cec14c85930b160f341e8822724b65c04936412395e2044e09281230c822d740898b632bd2048a092c337024501660da85df00b1044e0898b5f03a2048c0008b5d024a490c09a8b530bce0bf405c412582262d7c47b8124826b048c5ae800102262d7c0e892432a222d4c5ab8145017214fc578412596ba0034000811316be048c31c81d10cca02e417e83ef16a60f0427f945f0f52529a089c00116ba00343bf866101c32e6416c932680331a4400c868a808b056c62b94a910461d6459994471849007615996f0801312d40b0816302aa122c289840d0a2a142409a827d2b7604ec17b804528a6002402788c901c218a436e40098a2a0554a2a800d05ee4fc428495bb003a18a4004401da4862754a2e8124801314540aa945528a61a9428481bb06461b5c2cf800913aa0072022c4b3044214240c7813f0a26103428a804503de263c10e8112808b144c20685150a12263c022823913aa456209fc5150a26142409f840d131e01141329158831f013c0c783428277144c20685150a1209fc289840d0a2a00344c78337027509fe12f808d131e40ec19b823684fb1454024427b816a096a089c33702250116022824884eb08bc35b40d58bae4c943f485350bf25b8c0cf844f05160352136d20f2b2e4efcae1426982d20adc0ca415f81a22d72005c00b0d1d03a64e1815f1f91007600e80e8818f007406340e5803a0392005c01d001502be00e80ae84cb00746734081803a0202131c01d04c9097e00e872284b700741ce4259803a) (ReplayFast.packedGroup 6 0x3f40ad822d037e194c0419791101e068423988eb0449020e00785630449005e2f7857d001a191c2e78099002e46dc17a818b0105028e000834c813319840068b98812b085c14c80cb237e4ec4049800f01ba0c9c04a8073227a0d7c13792550ee61dc43b78ee5205a1d6437a91d102f647bcbca81bf0e26069a04ac21701ba0a640658093001e46fc04a9379013249547f24099866a012204ac093237e4ec404a8813273a46fcb3d80ef023a2e7a04ad1bf039e028c08e823b173d023693786c681171ea480140898112027a03ec07305c2015202bc1d700ae1d1410c407785c60852039c07300d2242401dc03b001a000a034c07304ca26fc11a8641001e01a405080eb00050026000800880e701dc039800280ef5a0c27c84f1058a483c4844073ad06082c11a4071864e09ea034c2e3048d0186275826680bb591c02e403b800200ea029c3372695008e2ee8022809f1afc0464043866e566a016c001248500ae2778416802f1a840814003805a000c00b800f16f62e443a281bc802f00b403b802b0006013c00b8ba510461d3c61e86ad009e19040158be30036478ca4281bc805b00b4001814700ee013c32082b5011610da016c0770006013c27580a1103a053c2c294e0805706f40d9804e802f013c9b28c6a8007000c0c081bd009e005c01588b9170d00ae00b8981183e013c0018181037a0cdc04c8823103a20a43ac87d123a247e4021800f18ad005e00b8003246a02ac1bd8070802f000c0de801708f201a40c0802b0fe20d3c418402b837a013c001818111722e9200bc003030206f40278001002a251c1a4803b0b86057a001c02d00561a8c33481bd08f2191c4b384b5241e0f741d286ff08d6029401780b500c256ec1a8830d0a56198c001833d2d02045408b8167021601f4029850b091e005c04a827904da084c03981ae812b19f423086cb012a04e45ff82e726061c043cc846307e23872029d30b00a62e7a052c02b02a200b2048c25500b500b60168661012200aa016c34d005619a405280a925263f7c907802d1fc2143c2838fdd1ef2013c0168fe10a163f6c8e483f11c32524c19b80e881530d3401586692dc200b40548fdf1fc2143c283850b1ef2270c7ee8fdb292647241f88e18815318b49f88a950499029643e8fe5027e4a4cb7084ae805700ac62b8c1f009e0cdc95a8749013100ae25a800100aa1dfc1708bf9014a2e1c0158acb01525962052d3270aaa015417084b5183e06f432f8647009e1a5c15b82db0eb61d5c9928c470a4a16fc31f8533109e200a04cc04f26ca311a048c00109fa2f7a045c5bf185101de19b804f832a01dc0b78001009d01de0cc806ba88e13dc3ac8818809f06f40cc804f00ee1dfc0b482690302483c0a9847309d60a02027c015037a06640bf84f5009e198436c85d90301013e0bf8199037a013c0a984fd2a224f1c2f7806a809f13d41e6804f08e61a6c32f816904d2051c06083fb286a1ee43ab94ff2ef6060203fc25302e613d40d04077800201fa036c0cf04e101a622591f5005b30e401640438ca25ca419b86392502583437c82e9100e01dc17983b103be036c15c404182b256ea01dc4fd04ed00b661e84f51825002e005802d007613949da838c807700ec016c00b005a01a2005c00b0086011419b8a59256a20bc37a80408087002c021806994c62a14a5488230eb2511c04f404389e200ee01d83370c7e4d941fa881d0f0a2972020c03914d1002e0208001005a0cdc021802b054e002c06540438002024a020c001008200261e984ff01ae490c232809111be2e3c30d800906e10106000833700820124000808a808301a40208a51030218e452e8043001e28c2034c001066e01a4036870e80d316e402083372b3620740348a4b0142003c51340698002010419b8193001e01b4034409189fe4f7a045c00f047d01de19b93c880830104016c09900b617bc04c81a909fa00044778065005a4f1c21181412526133c04f839b276e01dc52288b9022501de04f83370b8a034487292df1052566c03b8a5312ae29f2020c0010126010493e808a80ff0104921406381a2016e1a4801480b3016459380630282016c5be81dd065a439496f882900ef016c5be81dd065a00e40c0406580021352031c00100c61354610406383ba190402d8b7d056a07741968147086e16fc615405b801e016662081dd03662c9a015c3470029009e00083c0802b000400a84a30c361a841ee8fe4802b009c00a800125de04ec02c802b0379009e00a802702760004977801500b6302c55b8b6d00c6074c0de40638aaa4c9c6b9405b82760004977801500b60f34031813d158250ec1fd4063827600049778015017a018c05c8b7b2d8e155404893270301018e0a38eef0cce40d202dc17f033205dc0a68169079a0e4c8ef83fa802b003c000800d027602a402d86df027e03140ac818d02ae024c00a82ca80b700040628763027d016600084fd0dc21b8c313919c80a311ccb6040178e5603cc09491a6801f013c00080270d42010404c927d001e016406e8017054e022c02880cb12a2191c08486411a3e01fa007c027009e0104000927d01ba490c04c805b002e003c045870f00a228040a2853f1411016e000804f00b30cf401bc3370091009e013804f0082000493e9243013206f4015803718622b045f785270bbe)))) (q (q (ReplayFast.packedGroup 6 0x2e5c5b98afb027a0b042aa845111a6007c5d480b9096a24a4099803080572e5c002801916e652a441491f9104a1fa439d93250c82241c48585b90056002c05980d50aaa158c2ab85670aca2ea405c8647096a198c34882e100a60d8414e818724a20d34312402b853203dc22780e2803352a4412873b264a483c0228019000a51f4232800b172e0a6407140198d5a2e02009c0110b72003c12f8641056a10dc0a08147008a449c009834d06f63f92009d5c307c616942ce8025241e1a8c05584b50a1e191c1d2834d07ba045402f810a8023003c1158223033a003434e83e70026449c0229501028e1d9c3b486f7044a14942db963b02d651f41318173018e0f3426583cf099a1fbc27184770021004e007800d033a097c0a0944f0ece48343b7802b0c8e12d411285b72c76190c0b5947d02e603542aa82450cc60064348801305c200ec782835f051600fa015d20d0ede1d943a7819d001a02ac0d380932c160bc49a080b3034a0d7c0cf82050e31003e015800f005a03f4022801b000a0cdc26d833d01061a9432383dd1fa100b60158337001e002c02480ab096a191c32094a901b23c3441282e1264a02242aa9679005900ae00781bf05660b8c02680fd241e01c491a815102d605cc0d0802906f6001401782992df60d443ad875900561e4c3b9826b084e0d740ba8f5a809b003c02281bf03421d141124049812a0122021c1c12c72040201ed639043100ee01e82328063191c23592f309261244b1491b729c500b6025855716890076464814100ce54fa006c00d003a098c907815b0b1a06740df81a108e6197c18187650e16089200ec00d069a0072015c7930fd201bc1c1838903360134b02401d801a06840df819d056e00a400e815b028e11cca1a875700550076002800d003a00c43ad802c80630094002920f02e61144018802903421e4c0378427071202dc0cd85eb00764fc4949811f032202fa01dc005241e05cc22880251fb600e62858fe480631434a2f8fda805b0034015c1bf288e068200ec19d06a60072014c4e5004a092200ec1a10d3a16ec0d281ff003a483c04e815a803b16ec0b9807f01020f2422884270f1e0be46e192531985003602d8091000a009c078803b003a070c00684e509fe00ec0ae8005056e01f4b7d83290eb61d5c3ac879323e21dcc2138065289d003601d81c30bde00340008043278e1b74a2f861b0c4e00a494a8490803b001401d809101e2009c04c801d09ca010c0c28316803b00ec04c8005012203c4013801d0f7e4b7ca27401d800a0f2c00684cd08e2182419482eb0e9a0074088824d00710016015805902e2000c007803b024608dc0968001004e0adc0e8800d08e600b4275865f006250d40f486370eae0174002402b800652a4411875900560164588944703a100ae001800f0246009c0348415007600541a488b900560004007805480d3003c0918027056e0cdc01d800103a2197c45c802b0cc21dfc3cd8baf09ca051c01894ff0901017617096fa80b3000c02e80590c82016419b83f500c31394012405d80b20cdc0308bc50c7e0172030c72100b10176af48b0680231f0c100820300210166095806b03a101060df82150422168c095402981163fd2012c00300760104012920f01a600a4055805901fa02d426f900d00fe02540054059804a010405580d30052062c02c81191fc9016601d834c8083258401280d30052137c02080b504b6010405a834d1f9101060208024808700041c740258086483c06980250186039c028c51f0a3612d405540438086029c02183df02a2028c0364043a7e2034c0148119249601e402e403789ee0842013c027001e000401b80490652086201bc02700c20144007821900720852013c0610006003c00085b9006e01440158043105200348fc8069030a009c29082f700e601647e34069866e01f41b0405180060034028406582ea0d82030c0030002003c3bf8015069201560498017801a0004330932700aa0b640fa801680b34a4c9f8811d047a5e8a028c00100ca13f40ac851c807b04541284039828e00e4000806905ee109201cc00100d200f2016c4eb028e11cc32882b7006250d43ab87a308b500ae007802b1712016401187870eae511c597402b804600ac0078059066e19049aa88230eb2511c57f402b80b2008c19b80a1103a00e2011c1c7014a078c1e6800f03b2051c028802d0046016423983fb0f761e4c03081ab03fe107401585f52369018602c85e70cca1a842b888c1035a06c403040a581ae00b2028c02d01ae078c0e3800f03b200b40f581fd00024f1c02c80ed09ca0142016c023038e003c0ec802d03d607f402c80ed09d6014400481e2805b008c0e3947d001e07640f1802d0356003c0ec841d0b6e07b2016c1e300021a842f78571049e47040a3903725263fd2011c1e9038e008c01681b68047071c01181e30002009c27f805928be5952011c00f03b2071c0a381e908a2008c02c402d8796003c0ec86650bce00b40f184ef02421eec1fd80588133051c068823680db02647f0405f805e017c4e1814b019201b445240999d2e05e47bc408380060cf400780af013206b415980830cb203f40e385d509e21b044188759046a5bec02c4099810618f40398865010602642b180fd01e902662b184f12eb220c43ac87130095020e00781a7001e) (ReplayFast.packedGroup 5 0x2c41885d50d32195c239801d05621d643e494470095001e000800b105e47c441887590012175434c800d0022001c10895010cae11cc10c801b000a0f2c00e82b10f92012a003c001001620c43ac80110002002c41791f110621d6441993250012511ca808c0f03ae06c4041801b000a16ec32384b5002611c4304849106ea033429980070aaa222c0d140138cb21a6438480cc8023097410a400d8d7e00a2005d61d006e5e52004c0010012027cb0e88310eb2002ca238104801300042ea86bf001600a436388330fd220dc8fc873b011a1554008866900260a640048015064e170429c836305c2538c00b920f27ca003402140178002005c0c481870baa02340f086c710661fa492d83af10621e9403b93032c720844239889e802f58e410f401580021afc00580290532175400a82e1066a170200ac0010d7e002405a80130baa002c01486c710661fa492d844f002a146c2818415053200440468555075e20dc8fc873b2dea0c7c0a092930cfa0cd42e0853906c607840c48077002e0494b428369040d005e35f83e72c72010200ac0090002175435f800b00521b1c41b91f9106a1c9404685550022004c14c818506ca0b84b7a831f028205f2008c0130532002c00085d50156037c41988370fd247e492d8011089e1482009c299001612d405580cb237e2a5496580b08023061411a83648017002c0008337241e003a005c0010d7e0044281800b053216e40008011009e0cdc1fa86050042113c047818500a100460008061066e0fd431f8086801b5f74002400980021754004800d0dfa002a006c0010baa003490782530d8e20dc8fc882f23e220cc3f4873b0012090c0089763043e0982008c293013d002612180110392072c00485bd0532003426080010baa483c12981d703e602342e0865701fe114c22a81e1011e11440c3800525821f1427080010d7e0d348ff8fde8023000419b800d004a13940ea400d8002090c0068009007a003e320804f07e90036006962b0016043a006c5d5053216f437e824b0d8609041b7832b03fa1dbc3fa80332c56541c1b1835f24b608a40428187031201ea004c00b01f10006008802700260adc00085b9066e1904a5494330f0e0b8ca5580d92c62208c3ab8771012e061c0c4800b03f21634100874f06be00d416b9441059e0a2c14d80470cba067c39481b92fd2026c397800508ae1bca000c011001e003401383730012000400a80930692039400b802305ee439a009c011001e004c1b980570389004e0138063000a0cdc32094a9112e0b8c06c8823105204f4005874f23f20814b834011801e097c0088013295220943f480190056)) (q (ReplayFast.packedGroup 2 0x1d6441987e90f2616ec006920f0026086c10f82110382086408692b100de4a5c03a829b070e08040a180ba8027511c14981d68023001c07e8008800f0004005882f23e220c43ac8011000e004ca2395010431004ea8081d6800f000435f8007001620c43ac8011018e002400d80050026097410840138796) (q (ReplayFast.packedGroup 1 0x41058004800f00040028337001d0016000800700221afc1a6800b000a0024a05802523fe00e2005c0070022096c000800b106e47e441791f11062) (ReplayFast.packedGroup 0 0x1800700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34324 : (runProg 6 (evenMask 217) (s34324,get4 s34324 0) p34324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h26 h31 h32 h64 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R Z7284 u11 11),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),Z5062,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R Z5738 u114 114),Z1957,Z1957⟩,⟨(R Z2884 u64 64),Z6725,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4188,Z7472,(R u1 Z176 1)⟩,⟨Z1177,(R Z5187 u120 120),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z5870 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3094,Z6893,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z421 65),Z4413,(R Z7657 u31 31),(R u65 Z421 65)⟩,⟨Z1447,(R Z5429 u91 91),Z1447,Z1447⟩,⟨Z2441,(R Z6185 u11 11),Z2441,Z2441⟩,⟨Z3353,(R Z7023 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 (R Z730 u11 11) 15) u31 31),(R Z4633 u120 120),Z7800,(R (R u15 (R Z730 u11 11) 15) u31 31)⟩,⟨(R Z1761 u114 114),(R Z5558 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6449,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3641,(R Z7197 u11 11),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7340,(R u65 Z27 65)⟩,⟨Z1093,(R Z5100 u91 91),Z1093,Z1093⟩,⟨Z1996,(R Z5793 u107 107),Z1996,Z1996⟩,⟨(R u121 Z2933 121),(R (R Z6763 u11 11) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4244,Z7509,(R Z250 u14 14)⟩,⟨Z1209,Z5227,Z1209,Z1209⟩,⟨Z2210,Z6006,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6913 u11 11) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z546,(R Z4498 u120 120),(R (R Z7684 u64 64) u110 110),Z546⟩,⟨Z1497,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1497,Z1497⟩,⟨(R u112 (R Z2506 u110 110) 112),(R (R Z6230 u11 11) u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3460,Z7071,Z3460,Z3460⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4678 u114 114) u120 120),Z7830,(R u26 Z879 26)⟩,⟨(R u4 Z1825 4),(R Z5581 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6497 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3716,(R (R Z7226 u11 11) u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3970,Z7401,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z5133,Z1119,Z1119⟩,⟨Z2023,(R Z5815 u107 107),Z2023,Z2023⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6812,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4346 u91 91) u114 114),(R Z7556 u64 64),(R Z328 u79 79)⟩,⟨(R u26 Z1290 26),(R (R Z5281 u107 107) u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z6958 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4530 u114 114),Z7710,Z599⟩,⟨(R u78 Z1536 78),(R Z5500 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2635,Z6302,Z2635,Z2635⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩,⟨⟨Z956,(R Z4696 u120 120),Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z5678 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z6562,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3743,(R (R Z7244 u11 11) u110 110),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4165 u114 114),(R Z7443 u64 64),(R u68 Z160 68)⟩,⟨(R Z1153 u31 31),(R Z5163 u107 107),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2055 u48 48),(R Z5854 u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3026 121),(R Z6839 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4378,Z7620,(R u68 Z361 68)⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨(R (R Z2372 u14 14) u48 48),Z6122,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3260,(R Z6988 u110 110),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4598 u107 107) u114 114),(R Z7744 u110 110),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5530,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2673,Z6362,Z2673,Z2673⟩,⟨Z3589,(R Z7180 u11 11),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z990 4),(R Z4716 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R Z5703 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z6658 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3791,(R (R Z7262 u11 11) u31 31),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R (R (R Z7289 u11 11) u64 64) u110 110),(R u1 Z9 1)⟩,⟨(R u117 Z1058 117),Z5068,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,(R Z5742 u114 114),Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R Z6739 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4209,(R Z7478 u64 64),(R u65 Z202 65)⟩,⟨Z1181,Z5191,Z1181,Z1181⟩,⟨(R u106 Z2176 106),Z5958,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3098,(R Z6901 u11 11),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R Z7663 u110 110),(R u65 Z428 65)⟩,⟨Z1472,(R (R Z5448 u91 91) u114 114),Z1472,Z1472⟩,⟨(R u112 Z2487 112),(R Z6193 u11 11),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3372,(R Z7032 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4638,(R Z7807 u64 64),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1782,Z5563,Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z6458 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3674,(R (R Z7201 u11 11) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7349 u110 110),(R u65 Z31 65)⟩,⟨Z1101,(R Z5106 u107 107),Z1101,Z1101⟩,⟨Z2002,(R (R (R Z5803 u107 107) u114 114) u120 120),Z2002,Z2002⟩,⟨(R u121 Z2938 121),Z6782,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4248,Z7514,(R u78 Z262 78)⟩,⟨(R Z1231 u120 120),Z5232,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨(R Z3179 u64 64),Z6921,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4503,(R Z7688 u31 31),(R u4 Z563 4)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5479 u91 91) u107 107),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6246,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z7087,Z3488,Z3488⟩⟩,⟨⟨(R Z911 u90 90),(R Z4682 u114 114),(R Z7836 u64 64),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),Z5585,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,(R Z7231 u11 11),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4130 u91 91),(R Z7410 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,Z5137,Z1123,Z1123⟩,⟨Z2027,(R Z5825 u114 114),Z2027,Z2027⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6823,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4355 u91 91) u120 120),Z7571,(R Z333 u79 79)⟩,⟨(R u26 Z1302 26),Z5287,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2318,Z6077,Z2318,Z2318⟩,⟨(R Z3237 u31 31),(R Z6970 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4540 u120 120),(R Z7717 u64 64),(R u78 Z631 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5504 u91 91) u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2659,(R Z6314 u31 31),Z2659,Z2659⟩,⟨Z3543,(R Z7151 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R Z968 u91 91),Z4701,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5683 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z6594 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3756,(R (R Z7248 u11 11) u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4173 u120 120),Z7451,(R u68 Z164 68)⟩,⟨Z1158,(R Z5168 u120 120),Z1158,Z1158⟩,⟨(R u112 Z2065 112),(R (R Z5858 u114 114) u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R Z6853 u31 31),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z371 68),(R Z4388 u107 107),(R Z7634 u31 31),(R u68 Z371 68)⟩,⟨(R u32 Z1401 32),(R Z5309 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2413,Z6138,Z2413,Z2413⟩,⟨(R u112 Z3293 112),(R Z7000 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4608 u107 107) u120 120),(R Z7758 u64 64),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),(R Z5536 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R Z6386 u110 110),Z2680,Z2680⟩,⟨Z3595,(R Z7185 u11 11),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1006 68),Z4721,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z6672 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3799,(R Z7269 u11 11),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7296,(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),Z5072,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u110 110),(R Z5748 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),(R Z6749 u11 11),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4222,(R Z7488 u64 64),(R u65 Z212 65)⟩,⟨(R u32 Z1187 32),(R (R Z5216 u91 91) u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5974,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3102,(R Z6905 u11 11),Z3102,Z3102⟩⟩,⟨⟨Z440,Z4472,(R Z7672 u64 64),Z440⟩,⟨Z1476,(R Z5453 u91 91),Z1476,Z1476⟩,⟨(R u112 Z2497 112),(R Z6206 u11 11),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3380,(R Z7038 u11 11),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4643,Z7818,(R u1 Z814 1)⟩,⟨Z1803,(R (R Z5573 u114 114) u120 120),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6471,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,(R (R Z7211 u11 11) u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7361 u64 64),Z35⟩,⟨Z1107,(R Z5111 u120 120),Z1107,Z1107⟩,⟨Z2010,(R (R Z5807 u107 107) u120 120),Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z6789 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4326 u91 91),(R Z7521 u64 64),(R u78 Z269 78)⟩,⟨Z1235,(R Z5254 u120 120),Z1235,Z1235⟩,⟨(R (R Z2268 u42 42) u48 48),Z6038,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3199,(R Z6937 u31 31),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z580 68),Z4509,Z7694,(R u68 Z580 68)⟩,⟨(R u26 Z1507 26),(R Z5486 u91 91),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2576,(R Z6258 u31 31),Z2576,Z2576⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z4686 u114 114),(R Z7841 u64 64),Z917⟩,⟨(R u4 Z1838 4),(R Z5659 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,(R Z7236 u11 11),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4143,(R Z7433 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z5144 u120 120),Z1127,Z1127⟩,⟨Z2033,Z5831,Z2033,Z2033⟩,⟨(R u57 Z3002 57),(R Z6828 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4361 u91 91),(R Z7579 u31 31),(R u4 Z340 4)⟩,⟨(R u26 Z1311 26),Z5291,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2342 u110 110),Z6094,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3245,Z6976,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z635 78),Z4546,Z7724,(R u78 Z635 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5508 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2663,Z6330,Z2663,Z2663⟩,⟨Z3568,Z7164,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),(R Z5693 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6626 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3778,(R (R Z7253 u11 11) u110 110),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4177,(R Z7458 u31 31),(R u68 Z168 68)⟩,⟨Z1164,(R Z5178 u114 114),Z1164,Z1164⟩,⟨Z2083,(R Z5862 u114 114),Z2083,Z2083⟩,⟨(R Z3074 u64 64),Z6871,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4401,Z7641,(R u68 Z378 68)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5419 u91 91),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u15 Z2417 15),(R Z6154 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3317,Z7009,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4614 u107 107),(R Z7767 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2691,Z6406,Z2691,Z2691⟩,⟨Z3615,(R Z7189 u11 11),Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1013 68),Z4728,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,(R Z5722 u107 107),Z1939,Z1939⟩,⟨(R u117 Z2848 117),(R Z6694 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3809,(R (R Z7274 u11 11) u110 110),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7332,(R u65 Z23 65)⟩,⟨Z1079,(R Z5094 u91 91),Z1079,Z1079⟩,⟨Z1982,Z5752,Z1982,Z1982⟩,⟨(R u57 Z2929 57),(R (R Z6755 u11 11) u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4236,(R Z7503 u31 31),(R u65 Z219 65)⟩,⟨(R u32 Z1197 32),(R Z5220 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5989,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6909 u11 11),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4482,(R Z7677 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1485,(R (R Z5460 u91 91) u120 120),Z1485,Z1485⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6222 u11 11),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3413,(R Z7050 u11 11),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R Z4673 u114 114),(R Z7822 u64 64),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5577 u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2738 117),(R Z6490 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3691,(R (R Z7218 u11 11) u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3918,(R Z7387 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z2016,(R (R Z5811 u107 107) u120 120),Z2016,Z2016⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4337 u91 91),(R Z7545 u64 64),(R u15 Z290 15)⟩,⟨(R u57 Z1250 57),Z5266,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2282 106),Z6053,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3207 u110 110),Z6944,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4520 u107 107),(R (R Z7701 u31 31) u110 110),(R u68 Z587 68)⟩,⟨(R u32 Z1515 32),(R (R Z5496 u91 91) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2585,Z6286,Z2585,Z2585⟩,⟨Z3530,Z7122,Z3530,Z3530⟩⟩,⟨⟨Z940,(R Z4692 u114 114),(R (R Z7850 u64 64) u110 110),Z940⟩,⟨(R u68 Z1854 68),(R (R Z5674 u107 107) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z6546,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3737,(R Z7240 u11 11),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4148,Z7438,(R u4 Z153 4)⟩,⟨Z1132,(R Z5157 u107 107),Z1132,Z1132⟩,⟨Z2046,Z5835,Z2046,Z2046⟩,⟨(R u57 Z3012 57),Z6833,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4365 u91 91),(R Z7598 u31 31),(R u4 Z347 4)⟩,⟨(R Z1363 u31 31),(R Z5301 u114 114),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨Z3256,Z6982,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z681 78),Z4552,(R Z7731 u64 64),(R u78 Z681 78)⟩,⟨(R u32 Z1620 32),(R Z5526 u114 114),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,(R Z6346 u64 64),Z2668,Z2668⟩,⟨Z3575,(R Z7173 u11 11),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z984 4),(R Z4711 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z5697 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z6642,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3784,(R (R Z7258 u11 11) u31 31),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4182,(R Z7464 u110 110),(R u68 Z172 68)⟩,⟨Z1172,(R Z5182 u114 114),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5866,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3085,(R Z6882 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z392 1),(R Z4406 u120 120),Z7650,(R u1 Z392 1)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5425 u91 91) u114 114),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u15 Z2421 15),(R Z6170 u11 11),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z714 15),(R Z4618 u107 107),(R (R Z7791 u31 31) u110 110),(R u15 Z714 15)⟩,⟨(R Z1736 u42 42),(R Z5554 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2714 u114 114) u120 120),Z6426,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3620,(R (R Z7193 u11 11) u31 31),Z3620,Z3620⟩⟩,⟨⟨Z1023,Z4732,Z1023,Z1023⟩,⟨Z1947,(R Z5728 u120 120),Z1947,Z1947⟩,⟨(R Z2880 u64 64),(R Z6710 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3828,(R (R Z7279 u11 11) u110 110),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R (R Z7286 u11 11) u64 64),(R u1 Z6 1)⟩,⟨(R u53 Z1043 53),(R Z5064 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,(R (R Z5739 u114 114) u120 120),Z1962,Z1962⟩,⟨(R Z2885 u64 64),Z6729,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4194 u91 91),(R Z7475 u110 110),(R u1 Z180 1)⟩,⟨Z1178,(R Z5188 u120 120),Z1178,Z1178⟩,⟨(R u106 Z2164 106),(R Z5871 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3095,Z6895,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z422 65),Z4415,(R (R Z7659 u31 31) u64 64),(R u65 Z422 65)⟩,⟨(R Z1469 u31 31),(R Z5430 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6186 u11 11),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3355,(R Z7026 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u15 (R Z731 u11 11) 15) u31 31),(R Z4634 u120 120),Z7801,(R (R u15 (R Z731 u11 11) 15) u31 31)⟩,⟨Z1765,(R Z5560 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3645,(R (R Z7198 u11 11) u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7342 u64 64),(R u65 Z28 65)⟩,⟨Z1097,(R Z5101 u91 91),Z1097,Z1097⟩,⟨Z1998,(R Z5794 u107 107),Z1998,Z1998⟩,⟨(R u121 Z2934 121),Z6768,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z251,Z4245,Z7510,Z251⟩,⟨Z1211,(R Z5229 u114 114),Z1211,Z1211⟩,⟨(R Z2212 u11 11),(R Z6014 u110 110),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6914 u11 11),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4499 u120 120),Z7685,(R u4 Z557 4)⟩,⟨Z1498,(R (R Z5476 u91 91) u107 107),Z1498,Z1498⟩,⟨Z2507,(R (R Z6232 u11 11) u64 64),Z2507,Z2507⟩,⟨Z3462,Z7072,Z3462,Z3462⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4679 u114 114) u120 120),(R Z7831 u64 64),(R u26 Z882 26)⟩,⟨(R u4 Z1827 4),(R Z5582 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z6498 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3718,(R Z7227 u11 11),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,Z4122,(R Z7402 u31 31),Z88⟩,⟨Z1120,(R Z5134 u120 120),Z1120,Z1120⟩,⟨Z2024,(R Z5816 u107 107),Z2024,Z2024⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6818,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4352 u91 91),(R (R Z7563 u64 64) u110 110),(R Z329 u79 79)⟩,⟨(R u26 Z1293 26),(R Z5282 u107 107),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2296,(R Z6065 u31 31),Z2296,Z2296⟩,⟨(R (R Z3233 u31 31) u64 64),Z6959,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4532 u114 114),(R Z7711 u64 64),(R u15 Z611 15)⟩,⟨(R u78 Z1546 78),(R Z5501 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,Z6306,Z2639,Z2639⟩,⟨Z3538,Z7135,Z3538,Z3538⟩⟩,⟨⟨(R Z964 u91 91),Z4697,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5679 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z6577 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3745,(R Z7245 u11 11),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4166 u114 114),Z7445,(R u68 Z161 68)⟩,⟨(R Z1154 u31 31),(R Z5164 u107 107),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2056 u48 48),(R Z5855 u114 114),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3027 121),(R Z6847 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4380,(R Z7622 u64 64),(R u68 Z365 68)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5306,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6126,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3261,Z6989,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4600 u107 107) u114 114),(R Z7747 u64 64),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5531,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2677,Z6374,Z2677,Z2677⟩,⟨Z3591,(R Z7181 u11 11),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z999 68),(R Z4717 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z5704 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z6662,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3792,(R (R Z7263 u11 11) u31 31),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7290 u11 11),(R u1 Z11 1)⟩,⟨(R u117 Z1059 117),(R Z5069 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1971 u110 110),(R Z5743 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2918 57),Z6742,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4210,(R Z7483 u110 110),(R u65 Z206 65)⟩,⟨Z1182,Z5192,Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R Z5962 u11 11),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3099,(R Z6902 u11 11),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z430 65),Z4419,Z7665,(R u65 Z430 65)⟩,⟨(R Z1473 u31 31),(R (R Z5450 u91 91) u120 120),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2488 112),(R Z6194 u11 11),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3373,(R Z7035 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4640,(R (R Z7814 u64 64) u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6466,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3675,(R Z7204 u11 11),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z7350,(R u65 Z32 65)⟩,⟨Z1102,Z5107,Z1102,Z1102⟩,⟨Z2003,(R (R Z5804 u107 107) u114 114),Z2003,Z2003⟩,⟨(R u121 Z2939 121),Z6783,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4250,(R Z7518 u110 110),(R u78 Z263 78)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5233,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨(R Z3180 u64 64),(R Z6923 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,Z7689,(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),(R (R Z5482 u91 91) u114 114),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6250,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4683 u114 114),(R Z7837 u110 110),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1834 4),Z5586,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6518 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3724,(R Z7232 u11 11),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4132 u91 91),(R Z7425 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z5139 u107 107),Z1124,Z1124⟩,⟨Z2028,(R Z5826 u114 114),Z2028,Z2028⟩,⟨Z2999,(R Z6825 u110 110),Z2999,Z2999⟩⟩,⟨⟨Z334,(R (R Z4356 u91 91) u120 120),Z7576,Z334⟩,⟨(R u26 Z1305 26),(R Z5288 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨Z3242,Z6971,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z632 78),Z4542,(R Z7719 u110 110),(R u78 Z632 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5505 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩,⟨⟨(R Z969 u91 91),Z4702,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z5684,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z6606,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3763,(R Z7249 u11 11),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4174 u120 120),(R Z7452 u64 64),(R u68 Z165 68)⟩,⟨Z1160,Z5169,Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R (R Z5859 u114 114) u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3068,(R Z6862 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z372 68),Z4392,Z7635,(R u68 Z372 68)⟩,⟨Z1404,Z5310,Z1404,Z1404⟩,⟨(R u15 Z2414 15),Z6142,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u112 Z3296 112),(R Z7002 u31 31),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4610 u107 107),(R Z7762 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1689 65),Z5537,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6394,Z2683,Z2683⟩,⟨Z3596,(R Z7186 u11 11),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1008 68),Z4722,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5717 u107 107),Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z6682,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3801,(R (R Z7271 u11 11) u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7298 u31 31),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5088 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),(R Z5749 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),(R Z6750 u11 11),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4224,Z7495,(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),(R Z5217 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5978,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3103,(R Z6906 u11 11),Z3103,Z3103⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4477 u107 107),(R Z7674 u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨Z1479,(R (R Z5455 u91 91) u107 107),Z1479,Z1479⟩,⟨(R u112 Z2498 112),(R Z6210 u11 11),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3382,(R Z7042 u11 11),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4644,(R Z7819 u110 110),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z5574 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2735 53),(R Z6478 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,(R Z7212 u11 11),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R Z7367 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,Z5112,Z1108,Z1108⟩,⟨Z2012,(R Z5808 u107 107),Z2012,Z2012⟩,⟨(R u121 Z2944 121),Z6791,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4328 u91 91),(R Z7530 u64 64),(R u78 Z274 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5256,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6042,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3202,Z6938,Z3202,Z3202⟩⟩,⟨⟨(R u68 Z581 68),Z4510,Z7695,(R u68 Z581 68)⟩,⟨Z1509,(R Z5487 u91 91),Z1509,Z1509⟩,⟨Z2581,Z6266,Z2581,Z2581⟩,⟨Z3505,Z7115,Z3505,Z3505⟩⟩,⟨⟨Z922,(R Z4688 u114 114),(R Z7842 u64 64),Z922⟩,⟨(R u68 Z1848 68),Z5660,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z6533 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3732,(R (R Z7237 u11 11) u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4144,Z7434,(R u4 Z146 4)⟩,⟨Z1128,Z5145,Z1128,Z1128⟩,⟨Z2036,(R Z5832 u120 120),Z2036,Z2036⟩,⟨(R u57 Z3003 57),Z6829,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4362 u91 91),Z7586,(R u4 Z341 4)⟩,⟨(R u26 Z1313 26),(R Z5298 u114 114),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2344 u110 110),(R Z6098 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3246,Z6979,Z3246,Z3246⟩⟩,⟨⟨(R Z651 u79 79),Z4548,(R Z7727 u110 110),(R Z651 u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5521,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2665,(R Z6334 u110 110),Z2665,Z2665⟩,⟨Z3570,(R (R Z7169 u64 64) u110 110),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z978 4),Z4708,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R (R Z5694 u114 114) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),Z6630,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3780,(R Z7254 u11 11),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4178,(R (R Z7460 u31 31) u64 64),(R u68 Z169 68)⟩,⟨Z1165,(R (R Z5179 u114 114) u120 120),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z5863 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),(R Z6873 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4402,(R Z7642 u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1413 32),(R Z5420 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2418,Z6158,Z2418,Z2418⟩,⟨Z3321,Z7010,Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4615 u107 107),(R (R Z7781 u31 31) u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨Z2700,(R Z6414 u31 31),Z2700,Z2700⟩,⟨Z3616,(R Z7190 u11 11),Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1015 68),Z4729,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,(R Z5723 u107 107),Z1942,Z1942⟩,⟨Z2866,(R (R Z6698 u64 64) u110 110),Z2866,Z2866⟩,⟨Z3823,(R Z7275 u11 11),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7333,(R u65 Z24 65)⟩,⟨Z1087,(R (R Z5096 u91 91) u114 114),Z1087,Z1087⟩,⟨Z1984,(R (R Z5790 u107 107) u114 114),Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R Z6756 u11 11),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,(R Z4238 u120 120),Z7504,Z225⟩,⟨(R u32 Z1200 32),Z5223,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5990,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6910 u11 11),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4489 u114 114),(R Z7681 u64 64),(R (R Z541 u79 79) u107 107)⟩,⟨Z1487,(R Z5461 u91 91),Z1487,Z1487⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6224 u11 11),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3415,(R Z7051 u11 11),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R Z4674 u114 114),Z7825,(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z5578,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2739 117),Z6493,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3692,(R Z7220 u11 11),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3926,(R Z7396 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R Z5129 u107 107),Z1116,Z1116⟩,⟨Z2018,(R (R Z5812 u107 107) u120 120),Z2018,Z2018⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4338 u91 91),Z7546,(R u15 Z296 15)⟩,⟨(R u121 Z1279 121),(R Z5277 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2284 106),Z6054,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3208 u110 110),Z6947,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z589 68),Z4522,(R Z7702 u31 31),(R u68 Z589 68)⟩,⟨(R u26 Z1518 26),(R (R Z5497 u91 91) u114 114),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2613,(R Z6290 u64 64),Z2613,Z2613⟩,⟨Z3531,Z7125,Z3531,Z3531⟩⟩,⟨⟨Z941,(R Z4693 u120 120),(R (R Z7851 u64 64) u110 110),Z941⟩,⟨(R u68 Z1857 68),(R Z5675 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6550,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3738,(R Z7241 u11 11),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4154 u107 107),(R Z7440 u110 110),(R u4 Z154 4)⟩,⟨Z1135,(R (R Z5159 u107 107) u114 114),Z1135,Z1135⟩,⟨(R Z2051 u48 48),Z5836,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z3013 57),Z6836,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4366 u91 91),(R Z7599 u31 31),(R u4 Z351 4)⟩,⟨(R (R Z1364 u11 11) u31 31),(R Z5302 u114 114),(R (R Z1364 u11 11) u31 31),(R (R Z1364 u11 11) u31 31)⟩,⟨Z2356,Z6110,Z2356,Z2356⟩,⟨Z3257,(R Z6983 u31 31),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z683 78),(R Z4590 u107 107),(R Z7732 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1623 32),Z5527,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2670,Z6350,Z2670,Z2670⟩,⟨Z3577,(R Z7176 u11 11),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z986 4),(R Z4712 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z5698 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3786,(R (R Z7259 u11 11) u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4184,Z7466,(R u68 Z173 68)⟩,⟨Z1174,(R Z5183 u120 120),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5867,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3088,(R Z6883 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z405 1),(R Z4408 u120 120),(R Z7651 u64 64),(R u1 Z405 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5426 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u112 Z2429 112),(R Z6174 u11 11),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,(R Z7018 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z720 15),(R Z4620 u107 107),(R (R Z7795 u31 31) u64 64),(R u15 Z720 15)⟩,⟨(R Z1738 u42 42),(R (R Z5555 u107 107) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6430,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3633,(R Z7194 u11 11),Z3633,Z3633⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5058 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5729,Z1949,Z1949⟩,⟨(R Z2881 u64 64),Z6713,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3829,(R Z7280 u11 11),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R (R Z7287 u11 11) u110 110),(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),Z5065,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,(R Z5740 u114 114),Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z6736,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4196 u91 91),Z7476,(R u1 Z182 1)⟩,⟨Z1179,(R Z5189 u120 120),Z1179,Z1179⟩,⟨(R u106 Z2166 106),Z5872,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3096,Z6899,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z424 65),Z4416,Z7660,(R u65 Z424 65)⟩,⟨(R Z1470 u31 31),(R (R Z5445 u91 91) u107 107),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2485 112),(R Z6189 u11 11),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3357,(R Z7030 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4635 u120 120),Z7805,Z758⟩,⟨Z1770,Z5561,Z1770,Z1770⟩,⟨(R u53 Z2724 53),Z6453,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,(R Z7199 u11 11),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7343,(R u65 Z29 65)⟩,⟨Z1098,Z5103,Z1098,Z1098⟩,⟨Z2000,(R Z5795 u107 107),Z2000,Z2000⟩,⟨(R u121 Z2936 121),Z6779,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z253 u14 14),Z4246,(R Z7511 u64 64),(R Z253 u14 14)⟩,⟨(R Z1229 u96 96),Z5230,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2214 u11 11),Z6018,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6915 u11 11),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4500 u120 120),(R Z7686 u64 64),(R u4 Z560 4)⟩,⟨Z1499,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6234,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7073 u31 31),Z3465,Z3465⟩⟩,⟨⟨Z887,(R (R Z4680 u114 114) u120 120),(R Z7832 u64 64),Z887⟩,⟨(R u4 Z1828 4),(R Z5583 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,(R (R Z7229 u11 11) u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4124,Z7405,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5135,Z1121,Z1121⟩,⟨Z2025,(R Z5823 u114 114),Z2025,Z2025⟩,⟨(R u121 Z2973 121),Z6819,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z330,(R (R Z4353 u91 91) u120 120),(R Z7565 u64 64),Z330⟩,⟨(R u26 Z1299 26),(R Z5283 u107 107),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2299,(R Z6066 u31 31),Z2299,Z2299⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6962 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4536,Z7712,(R u15 Z612 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5502 u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2649,Z6309,Z2649,Z2649⟩,⟨Z3539,(R Z7136 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z966,Z4698,Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5681 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6578 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3746,(R Z7246 u11 11),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4167 u114 114),Z7447,(R u68 Z162 68)⟩,⟨(R Z1155 u31 31),(R Z5166 u114 114),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u112 Z2058 112),(R Z5856 u114 114),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3036 121),(R Z6848 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4385 u107 107),(R Z7627 u110 110),(R u68 Z366 68)⟩,⟨(R u26 Z1398 26),(R Z5307 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3263,(R Z6991 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z692 78),(R Z4604 u107 107),(R Z7753 u64 64),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5533 u107 107),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3593,(R Z7182 u11 11),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4718 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z5705,Z1919,Z1919⟩,⟨(R u53 Z2822 53),Z6666,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3794,(R (R (R Z7264 u11 11) u31 31) u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R (R Z7291 u11 11) u64 64),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),Z5070,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1972 u110 110),Z5745,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2920 57),Z6745,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4212,(R Z7484 u110 110),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),(R Z5208 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2178 106),Z5966,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3100,(R Z6903 u11 11),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z431 65),Z4420,(R Z7666 u64 64),(R u65 Z431 65)⟩,⟨Z1474,(R Z5451 u91 91),Z1474,Z1474⟩,⟨(R u112 Z2489 112),(R (R Z6197 u11 11) u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3375,(R Z7036 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4641,(R Z7816 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1788,Z5565,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6469,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3677,(R Z7205 u11 11),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7352 u64 64),(R u65 Z33 65)⟩,⟨Z1104,(R Z5109 u114 114),Z1104,Z1104⟩,⟨Z2007,(R (R Z5805 u107 107) u114 114),Z2007,Z2007⟩,⟨(R u121 Z2940 121),Z6785,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z264,Z4252,Z7519,Z264⟩,⟨(R (R Z1233 u96 96) u120 120),Z5234,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2252,(R Z6033 u11 11),Z2252,Z2252⟩,⟨(R Z3182 u64 64),Z6934,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4507,Z7691,(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R (R Z5484 u91 91) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6253,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z7107,Z3493,Z3493⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4684 u114 114),(R (R Z7839 u64 64) u110 110),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1836 4),(R Z5654 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z6521,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3726,(R (R Z7234 u11 11) u110 110),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4136,Z7428,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z5142 u114 114),Z1125,Z1125⟩,⟨Z2029,(R Z5827 u114 114),Z2029,Z2029⟩,⟨(R u57 Z3000 57),Z6826,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4358 u91 91),(R Z7577 u64 64),(R u4 Z335 4)⟩,⟨(R u26 Z1308 26),Z5289,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2321,Z6082,Z2321,Z2321⟩,⟨Z3243,Z6972,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z633 78),Z4544,Z7720,(R u78 Z633 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5506 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2661,Z6322,Z2661,Z2661⟩,⟨Z3563,Z7160,Z3563,Z3563⟩⟩,⟨⟨Z970,Z4704,Z970,Z970⟩,⟨(R u53 Z1885 53),Z5685,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R Z6614 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3775,(R Z7250 u11 11),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4175 u120 120),(R Z7455 u31 31),(R u68 Z166 68)⟩,⟨Z1161,Z5170,Z1161,Z1161⟩,⟨(R u112 Z2071 112),(R Z5860 u114 114),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3072,Z6863,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z373 68),(R Z4398 u114 114),Z7637,(R u68 Z373 68)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5311,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2415,Z6146,Z2415,Z2415⟩,⟨(R u112 Z3302 112),(R Z7006 u31 31),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4612 u107 107),(R (R Z7765 u64 64) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5538 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R Z6398 u64 64),Z2684,Z2684⟩,⟨Z3613,(R (R Z7187 u11 11) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1010 68),Z4724,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,(R Z5720 u107 107),Z1935,Z1935⟩,⟨(R u117 Z2846 117),(R Z6686 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3803,(R Z7272 u11 11),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7299,(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5090 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R Z6752 u11 11),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4230 u114 114),Z7501,(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5982,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3104,(R Z6907 u11 11),Z3104,Z3104⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4478 u107 107),Z7675,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1481,(R Z5456 u91 91),Z1481,Z1481⟩,⟨(R u112 Z2499 112),(R Z6214 u11 11),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3384,(R (R Z7044 u11 11) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4646,Z7820,(R u65 Z845 65)⟩,⟨Z1814,(R Z5575 u114 114),Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z6486,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3686,(R Z7213 u11 11),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R (R Z7369 u31 31) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,Z5113,Z1110,Z1110⟩,⟨Z2013,(R Z5809 u107 107),Z2013,Z2013⟩,⟨(R u121 Z2945 121),Z6794,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z277,(R (R Z4334 u91 91) u107 107),Z7540,Z277⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5259 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6046,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3205 u110 110),Z6940,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z583 68),Z4512,(R Z7696 u64 64),(R u68 Z583 68)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5494 u91 91) u114 114),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2582,Z6270,Z2582,Z2582⟩,⟨Z3506,(R Z7117 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z935,(R Z4689 u114 114),(R Z7843 u110 110),Z935⟩,⟨(R u68 Z1851 68),Z5661,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6534 u31 31),Z2753,Z2753⟩,⟨Z3733,(R Z7238 u11 11),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4145,(R Z7435 u31 31),(R u4 Z150 4)⟩,⟨Z1129,Z5146,Z1129,Z1129⟩,⟨Z2040,(R Z5833 u120 120),Z2040,Z2040⟩,⟨(R u57 Z3010 57),(R Z6830 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4363 u91 91),(R Z7587 u64 64),(R u4 Z345 4)⟩,⟨(R u26 Z1314 26),(R (R Z5299 u114 114) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2345 u110 110),(R Z6100 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3247,Z6980,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z679 78),Z4549,(R Z7728 u110 110),(R u78 Z679 78)⟩,⟨(R u32 Z1617 32),(R Z5523 u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,Z6338,Z2666,Z2666⟩,⟨Z3572,(R Z7171 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z980 4),(R Z4709 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5695 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),Z6634,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3782,(R (R Z7256 u11 11) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4179,Z7461,(R u68 Z170 68)⟩,⟨Z1167,(R Z5180 u114 114),Z1167,Z1167⟩,⟨(R u57 Z2100 57),(R Z5864 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3078 u64 64),(R Z6877 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z384,Z4404,Z7646,Z384⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5422 u91 91) u107 107),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u15 Z2419 15),Z6162,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3331,Z7013,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z707 15),(R Z4616 u107 107),(R Z7784 u31 31),(R u15 Z707 15)⟩,⟨Z1712,(R Z5551 u107 107),Z1712,Z1712⟩,⟨Z2701,Z6422,Z2701,Z2701⟩,⟨Z3617,(R Z7191 u11 11),Z3617,Z3617⟩⟩,⟨⟨(R u68 Z1016 68),Z4730,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1943,(R Z5724 u107 107),Z1943,Z1943⟩,⟨Z2875,Z6702,Z2875,Z2875⟩,⟨Z3826,(R (R Z7277 u11 11) u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7334 u31 31),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5098 u91 91) u120 120),Z1088,Z1088⟩,⟨Z1986,(R Z5791 u107 107),Z1986,Z1986⟩,⟨(R u121 Z2931 121),(R Z6759 u11 11),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z228,(R Z4240 u120 120),Z7506,Z228⟩,⟨(R u32 Z1202 32),Z5224,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,(R Z5994 u31 31),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6911 u11 11),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4490 u114 114),(R Z7682 u110 110),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1495,(R Z5462 u91 91),Z1495,Z1495⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6226 u11 11),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3417,Z7068,Z3417,Z3417⟩⟩,⟨⟨Z859,(R Z4676 u114 114),(R Z7826 u64 64),Z859⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6494,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3694,(R Z7224 u11 11),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3958 u120 120),(R Z7397 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,Z5130,Z1117,Z1117⟩,⟨Z2021,(R (R Z5813 u107 107) u120 120),Z2021,Z2021⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6803,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4340 u91 91),(R Z7551 u64 64),(R u15 Z301 15)⟩,⟨(R u121 Z1280 121),(R (R Z5279 u107 107) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2285 112),Z6058,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3209 u110 110),Z6953,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z590 68),Z4524,(R (R Z7704 u31 31) u64 64),(R u68 Z590 68)⟩,⟨(R u78 Z1534 78),(R (R Z5498 u91 91) u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2623,Z6294,Z2623,Z2623⟩,⟨Z3533,Z7126,Z3533,Z3533⟩⟩,⟨⟨Z942,(R Z4694 u120 120),(R Z7852 u64 64),Z942⟩,⟨(R u68 Z1859 68),(R (R Z5676 u107 107) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z6554 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3739,(R Z7242 u11 11),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4156 u107 107),Z7441,(R u4 Z157 4)⟩,⟨(R Z1150 u31 31),(R (R Z5161 u107 107) u120 120),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2052 u48 48),Z5837,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3014 57),Z6837,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4368 u91 91),Z7606,(R u4 Z352 4)⟩,⟨(R (R Z1366 u11 11) u31 31),(R Z5303 u120 120),(R (R Z1366 u11 11) u31 31),(R (R Z1366 u11 11) u31 31)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6114,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3258,Z6985,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z684 78),(R Z4591 u107 107),(R Z7735 u31 31),(R u78 Z684 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5528 u120 120),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2671,Z6354,Z2671,Z2671⟩,⟨Z3578,(R Z7177 u11 11),Z3578,Z3578⟩⟩,⟨⟨(R u4 Z987 4),(R Z4713 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z5699,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R Z6650 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3787,(R (R Z7260 u11 11) u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4185,(R Z7467 u64 64),(R u68 Z174 68)⟩,⟨Z1175,Z5184,Z1175,Z1175⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5868,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3089,(R Z6884 u11 11),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z415 65),Z4410,(R Z7652 u31 31),(R u65 Z415 65)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5427 u91 91) u120 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2430 112),(R Z6178 u11 11),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,Z7019,Z3351,Z3351⟩⟩,⟨⟨(R (R u15 (R Z728 u11 11) 15) u31 31),(R Z4626 u114 114),(R (R Z7796 u31 31) u64 64),(R (R u15 (R Z728 u11 11) 15) u31 31)⟩,⟨(R u106 Z1743 106),(R Z5556 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2716 u114 114),Z6442,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3635,(R Z7195 u11 11),Z3635,Z3635⟩⟩,⟨⟨(R u53 Z1032 53),Z5059,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,Z5730,Z1951,Z1951⟩,⟨Z2882,Z6716,Z2882,Z2882⟩,⟨Z3830,(R Z7281 u11 11),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R (R Z7288 u11 11) u110 110),(R u1 Z8 1)⟩,⟨(R u117 Z1056 117),(R Z5067 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,(R Z5741 u114 114),Z1966,Z1966⟩,⟨(R u57 Z2916 57),Z6737,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4206,Z7477,(R u1 Z186 1)⟩,⟨Z1180,Z5190,Z1180,Z1180⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3097,(R Z6900 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z427 65),Z4417,Z7661,(R u65 Z427 65)⟩,⟨(R Z1471 u31 31),(R Z5446 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2486 112),(R Z6190 u11 11),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3359,(R Z7031 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4636 u120 120),Z7806,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1776,(R Z5562 u120 120),Z1776,Z1776⟩,⟨(R u53 Z2725 53),Z6454,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7200 u11 11),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7344 u31 31),(R u65 Z30 65)⟩,⟨Z1100,Z5104,Z1100,Z1100⟩,⟨Z2001,(R (R Z5802 u107 107) u114 114),Z2001,Z2001⟩,⟨(R u121 Z2937 121),Z6781,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4247,Z7512,(R Z254 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5231 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2215 u11 11),Z6022,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3158,(R (R Z6916 u11 11) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),Z4502,(R Z7687 u64 64),(R u4 Z561 4)⟩,⟨Z1500,(R (R Z5478 u91 91) u107 107),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,Z7084,Z3467,Z3467⟩⟩,⟨⟨Z891,(R Z4681 u114 114),Z7835,Z891⟩,⟨(R u4 Z1831 4),Z5584,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,(R Z7230 u11 11),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4129 u91 91),Z7409,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,Z5136,Z1122,Z1122⟩,⟨Z2026,(R (R Z5824 u114 114) u120 120),Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6821,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4354 u91 91) u120 120),Z7567,(R Z332 u79 79)⟩,⟨(R u26 Z1300 26),(R Z5286 u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2316,Z6074,Z2316,Z2316⟩,⟨(R (R Z3235 u31 31) u64 64),Z6965,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4538 u120 120),Z7715,(R u15 Z615 15)⟩,⟨Z1594,(R (R Z5503 u91 91) u120 120),Z1594,Z1594⟩,⟨Z2658,Z6310,Z2658,Z2658⟩,⟨Z3540,Z7146,Z3540,Z3540⟩⟩,⟨⟨(R Z967 u91 91),Z4700,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z5682,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6590 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3749,(R (R Z7247 u11 11) u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4169,Z7450,(R u68 Z163 68)⟩,⟨Z1157,Z5167,Z1157,Z1157⟩,⟨(R u112 Z2061 112),(R (R Z5857 u114 114) u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3050 u91 91) u107 107),(R Z6851 u31 31),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4386 u107 107),(R Z7632 u64 64),(R u68 Z367 68)⟩,⟨(R u32 Z1399 32),(R Z5308 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2412,(R Z6134 u31 31),Z2412,Z2412⟩,⟨Z3291,Z6999,Z3291,Z3291⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4606 u107 107) u120 120),Z7756,(R u78 Z695 78)⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨Z2679,Z6382,Z2679,Z2679⟩,⟨Z3594,(R (R Z7184 u11 11) u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4720 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z6670 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3795,(R Z7266 u11 11),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R (R Z7292 u11 11) u64 64),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),Z5071,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R Z5747 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),(R Z6748 u11 11),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4220 u107 107),(R Z7487 u64 64),(R u65 Z208 65)⟩,⟨Z1186,(R (R Z5213 u91 91) u107 107),Z1186,Z1186⟩,⟨(R u106 Z2182 106),Z5970,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3101,(R Z6904 u11 11),Z3101,Z3101⟩⟩,⟨⟨Z436,Z4470,Z7671,Z436⟩,⟨Z1475,(R Z5452 u91 91),Z1475,Z1475⟩,⟨(R u112 Z2490 112),(R Z6202 u11 11),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3376,(R Z7037 u11 11),Z3376,Z3376⟩⟩,⟨⟨Z811,Z4642,(R Z7817 u64 64),Z811⟩,⟨Z1797,(R Z5572 u114 114),Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z6470,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3682,(R Z7209 u11 11),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7360,(R u65 Z34 65)⟩,⟨Z1105,Z5110,Z1105,Z1105⟩,⟨Z2008,(R (R Z5806 u107 107) u114 114),Z2008,Z2008⟩,⟨(R u121 Z2942 121),Z6787,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4316 u91 91),Z7520,(R u78 Z268 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5249 u107 107),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6034 u11 11),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3183,Z6935,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z577 68),Z4508,(R Z7693 u110 110),(R u68 Z577 68)⟩,⟨(R u26 Z1505 26),(R Z5485 u91 91),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2575,Z6254,Z2575,Z2575⟩,⟨Z3498,Z7110,Z3498,Z3498⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z4685 u114 114),Z7840,(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),Z5655,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6526,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3727,(R Z7235 u11 11),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4141,Z7431,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,Z5143,Z1126,Z1126⟩,⟨Z2030,(R Z5828 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3001 57),Z6827,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4360 u91 91),Z7578,(R u4 Z339 4)⟩,⟨(R u26 Z1310 26),Z5290,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2334,(R Z6086 u110 110),Z2334,Z2334⟩,⟨Z3244,(R Z6973 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z634 78),Z4545,(R Z7722 u64 64),(R u78 Z634 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5507 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2662,Z6326,Z2662,Z2662⟩,⟨Z3566,(R Z7162 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5686,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),Z6622,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3776,(R Z7252 u11 11),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4176 u120 120),(R (R Z7457 u31 31) u110 110),(R u68 Z167 68)⟩,⟨Z1163,Z5171,Z1163,Z1163⟩,⟨(R Z2079 u120 120),(R Z5861 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3073 u64 64),(R Z6868 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4400 u114 114),Z7640,(R u68 Z377 68)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5312,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u15 Z2416 15),Z6150,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7008 u31 31) u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4613 u107 107),Z7766,(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1698 65),Z5539,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z6402,Z2690,Z2690⟩,⟨Z3614,(R Z7188 u11 11),Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1012 68),Z4726,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,(R (R Z5721 u107 107) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R Z6690 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3806,(R Z7273 u11 11),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7301,(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5093 u91 91) u107 107),Z1076,Z1076⟩,⟨Z1979,Z5751,Z1979,Z1979⟩,⟨(R u57 Z2928 57),(R Z6753 u11 11),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4234,Z7502,(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),(R Z5219 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2186 106),Z5986,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6908 u11 11) u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4479 u107 107),Z7676,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1484,(R (R Z5458 u91 91) u114 114),Z1484,Z1484⟩,⟨(R u112 Z2500 112),(R (R Z6218 u11 11) u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3412,(R Z7047 u11 11),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4648,Z7821,(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5576 u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2737 117),(R Z6489 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3690,(R Z7216 u11 11),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R Z7382 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨Z2014,(R Z5810 u107 107),Z2014,Z2014⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨Z281,(R (R Z4336 u91 91) u107 107),(R Z7542 u110 110),Z281⟩,⟨(R u57 Z1248 57),(R Z5264 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6050,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3206,Z6943,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z586 68),(R Z4518 u107 107),(R Z7699 u31 31),(R u68 Z586 68)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2583,Z6274,Z2583,Z2583⟩,⟨Z3527,Z7120,Z3527,Z3527⟩⟩,⟨⟨Z938,(R Z4690 u114 114),(R Z7847 u64 64),Z938⟩,⟨(R u68 Z1853 68),(R Z5672 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6542,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3735,(R (R Z7239 u11 11) u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4146,Z7436,(R u4 Z151 4)⟩,⟨Z1130,Z5147,Z1130,Z1130⟩,⟨Z2042,(R Z5834 u120 120),Z2042,Z2042⟩,⟨(R u57 Z3011 57),Z6831,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4364 u91 91),(R Z7596 u64 64),(R u4 Z346 4)⟩,⟨(R (R Z1362 u11 11) u31 31),(R Z5300 u114 114),(R (R Z1362 u11 11) u31 31),(R (R Z1362 u11 11) u31 31)⟩,⟨(R Z2346 u110 110),(R Z6102 u11 11),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3255,(R Z6981 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z680 78),Z4550,(R (R Z7729 u64 64) u110 110),(R u78 Z680 78)⟩,⟨(R u32 Z1618 32),Z5524,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,Z6342,Z2667,Z2667⟩,⟨Z3574,(R Z7172 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z982 4),(R Z4710 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5696 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2809 53),(R Z6638 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3783,(R (R Z7257 u11 11) u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4180,Z7462,(R u68 Z171 68)⟩,⟨Z1169,(R Z5181 u114 114),Z1169,Z1169⟩,⟨(R u57 Z2102 57),(R Z5865 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3083,(R (R Z6880 u64 64) u110 110),Z3083,Z3083⟩⟩,⟨⟨Z387,(R Z4405 u120 120),Z7649,Z387⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5423 u91 91),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u15 Z2420 15),(R Z6166 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3337,Z7014,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z709 15),(R Z4617 u107 107),(R (R Z7786 u31 31) u64 64),(R u15 Z709 15)⟩,⟨(R Z1734 u42 42),(R (R Z5553 u107 107) u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6425,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3619,(R Z7192 u11 11),Z3619,Z3619⟩⟩,⟨⟨Z1018,Z4731,Z1018,Z1018⟩,⟨Z1945,(R Z5726 u114 114),Z1945,Z1945⟩,⟨Z2878,(R Z6706 u64 64),Z2878,Z2878⟩,⟨Z3827,(R Z7278 u11 11),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7335,(R u65 Z26 65)⟩,⟨Z1090,(R Z5099 u91 91),Z1090,Z1090⟩,⟨Z1995,(R (R Z5792 u107 107) u120 120),Z1995,Z1995⟩,⟨(R u121 Z2932 121),(R Z6761 u11 11),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4242,(R Z7508 u110 110),(R Z249 u14 14)⟩,⟨Z1205,(R Z5226 u107 107),Z1205,Z1205⟩,⟨Z2197,Z6002,Z2197,Z2197⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6912 u11 11),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4497 u120 120),(R Z7683 u110 110),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1496,(R (R Z5473 u91 91) u107 107),Z1496,Z1496⟩,⟨(R u112 (R Z2504 u110 110) 112),(R (R Z6229 u11 11) u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩,⟨⟨Z864,(R (R Z4677 u114 114) u120 120),(R Z7827 u110 110),Z864⟩,⟨(R u4 Z1822 4),Z5580,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6495,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3696,(R Z7225 u11 11),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3962,Z7400,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R Z5132 u114 114),Z1118,Z1118⟩,⟨Z2022,(R Z5814 u107 107),Z2022,Z2022⟩,⟨(R u57 Z2951 57),(R Z6805 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z304,(R (R Z4345 u91 91) u114 114),Z7554,Z304⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5280 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u112 Z2287 112),Z6061,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,Z6957,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R Z4529 u114 114),Z7706,(R u68 Z592 68)⟩,⟨Z1535,(R (R Z5499 u91 91) u120 120),Z1535,Z1535⟩,⟨Z2634,Z6298,Z2634,Z2634⟩,⟨Z3534,(R Z7127 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z950,(R Z4695 u120 120),Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z5677 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6558,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R Z7243 u11 11),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4158,Z7442,(R u4 Z158 4)⟩,⟨(R Z1151 u31 31),(R Z5162 u107 107),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2053,(R (R Z5853 u114 114) u120 120),Z2053,Z2053⟩,⟨(R u57 Z3015 57),(R Z6838 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4376,(R Z7617 u64 64),(R u4 Z353 4)⟩,⟨(R (R Z1367 u11 11) u31 31),Z5304,(R (R Z1367 u11 11) u31 31),(R (R Z1367 u11 11) u31 31)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6118,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3259,Z6986,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z686 78),(R Z4592 u107 107),(R (R Z7740 u31 31) u64 64),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5529,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2672,Z6358,Z2672,Z2672⟩,⟨Z3579,(R (R Z7179 u11 11) u31 31),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z989 4),(R Z4714 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z5702 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3789,(R (R (R Z7261 u11 11) u31 31) u110 110),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z175,Z4186,Z7471,Z175⟩,⟨Z1176,Z5186,Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z5869 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3091,Z6889,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z418 65),Z4412,(R (R Z7656 u31 31) u110 110),(R u65 Z418 65)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5428 u91 91),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u112 Z2435 112),(R Z6182 u11 11),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,(R Z7021 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4632,Z7797,(R (R u15 Z729 15) u31 31)⟩,⟨(R u106 Z1749 106),(R Z5557 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2717 u120 120),(R Z6446 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3639,(R Z7196 u11 11),Z3639,Z3639⟩⟩,⟨⟨(R u53 Z1038 53),Z5061,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨(R Z2883 u64 64),Z6719,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3831,(R (R Z7282 u11 11) u64 64),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34324 ok34324)
