import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s21332 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139650057355294) (lf 155659) (lf 155659)) (node (lf 26941189349391) (lf 1026932871938080844) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 1153040261392826382) (lf 135804116066455) (lf 135804116066455)) (lf 141304291885280)) (node (node (lf 11476885643) (lf 126456320852070) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136297) (lf 16912416852) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821409) (lf 747687708834709540) (lf 17248821409) (lf 17248821409)) (lf 3375445)) (node (node (lf 84022336846697872777953286) (lf 8855446057362144362542) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 118211393151171) (lf 1022413882368851988) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 8117540271112959230008) (lf 1859787) (lf 1859787)) (lf 123154362794014)) (node (node (lf 125906229469349) (lf 138552155930678) (lf 125906229469349) (lf 125906229469349)) (node (lf 12322920481182758518798) (lf 1022435875957178438) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007267) (lf 123154228576340))) (node (node (node (lf 1597587) (lf 1080976068271767582) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 8855464088253328293964) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311374549144) (lf 7010591491709087449108) (lf 119311374549144) (lf 119311374549144)) (lf 3326223)) (node (node (lf 43433863667727) (lf 125355869110356) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309023) (lf 1035951067651424352) (lf 4228309023) (lf 4228309023)) (node (lf 57731139018789) (lf 882809991307231294) (lf 57731139018789) (lf 57731139018789)) (lf 3473761)) (node (node (lf 14563877015) (lf 125356809289828) (lf 14563877015) (lf 14563877015)) (node (lf 13490512069) (lf 1022438071759241238) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 1153049062452035672) (lf 16980484269) (lf 16980484269)) (lf 16912842887)) (node (node (lf 1035923583015338118) (lf 138553766740022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553310987325458780586000) (lf 720657313635139596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16443547829) (lf 1080981567373705302))) (node (node (node (lf 1171591) (lf 1080990361923141662) (lf 1171591) (lf 1171591)) (node (lf 132503030833321) (lf 963883578008715342) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820749) (lf 828750302433181718) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 11879456911) (lf 125355869274212) (lf 11879456911) (lf 11879456911)) (node (lf 516145) (lf 138553901121638) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 1044949473497514064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441009)) (node (node (lf 761883) (lf 123157382692948) (lf 761883) (lf 761883)) (node (lf 1695947) (lf 127558583844968) (lf 1695947) (lf 1695947)) (lf 16175194287) (lf 8926167094)) (node (node (lf 12416524453) (lf 1008919578711687246) (lf 12416524453) (lf 12416524453)) (node (lf 8855446076609906966672) (lf 1153029266142167052) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 66527500640313) (lf 126452897874022))) (node (node (node (lf 1253521) (lf 125356406571108) (lf 1253521) (lf 1253521)) (node (lf 828761849185206420) (lf 1080987063388209236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555800657) (lf 1153042460952985622) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 12013723795) (lf 918829986595913774) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311491) (lf 1022425976460066828) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461640) (lf 1153022671488221232) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359103)) (node (node (lf 15033704592) (lf 1144039661758300260) (lf 15033704592) (lf 15033704592)) (node (lf 121510062301381) (lf 1022424879364341808) (lf 121510062301381) (lf 121510062301381)) (lf 141303419347153) (lf 16912957575)) (node (node (lf 12550758539) (lf 1144037463137697888) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 855771899660582926) (lf 1761367) (lf 1761367)) (lf 1720444884832141374) (lf 112161729380382)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053506078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 138552155996236) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106603593) (lf 7969669061156398088212) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 5167521805) (lf 139650460385406) (lf 5167521805) (lf 5167521805)) (node (lf 101716906541208) (lf 8486529212276024311894) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890896033) (lf 855775199403425830) (lf 123709890896033) (lf 123709890896033)) (lf 3359063)) (node (node (lf 963853893275631750) (lf 138550143025198) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486466154191170060422) (lf 1022435872601735188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 8560280146579838173246) (lf 1941613) (lf 1941613)) (lf 16912539678)) (node (node (lf 8412526037914533249156) (lf 131948912214070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912858267791) (lf 1022435876628267088) (lf 114912858267791) (lf 114912858267791)) (lf 2023635) (lf 125353386082388))) (node (node (node (lf 172037) (lf 138552290164766) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 1135033563625603148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1810635) (lf 8560117993903508357140) (lf 1810635) (lf 1810635)) (lf 3326229)) (node (node (lf 927820697673220230) (lf 1026938374328189014) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8523341855) (lf 138553498468448) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 990896382364319806) (lf 134705812644005) (lf 134705812644005)) (lf 3391845)) (node (node (lf 12416458905) (lf 927853685504589900) (lf 12416458905) (lf 12416458905)) (node (lf 14027399365) (lf 1022413882771505178) (lf 14027399365) (lf 14027399365)) (lf 8523751535) (lf 1080959577141149742)) (node (node (lf 3825541159) (lf 138553900974134) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595529) (lf 1153003977374351372) (lf 132505178595529) (lf 132505178595529)) (lf 8121147479) (lf 1026943869403299936))) (node (node (node (lf 204817) (lf 139646433427486) (lf 204817) (lf 204817)) (node (lf 8855234388183685070992) (lf 1135039061318041678) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139103322218701) (lf 936836693490270230) (lf 139103322218701) (lf 139103322218701)) (lf 3522863)) (node (node (lf 14026940557) (lf 1144040760733057126) (lf 14026940557) (lf 14026940557)) (node (lf 1597507) (lf 1144052859924365424) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 140751985180760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)) (node (node (lf 761869) (lf 139650057355348) (lf 761869) (lf 761869)) (node (lf 1679437) (lf 1022435873675477028) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 16911876101)) (node (node (lf 15637881001) (lf 123157785346132) (lf 15637881001) (lf 15637881001)) (node (lf 1761491) (lf 1153049057351761932) (lf 1761491) (lf 1761491)) (lf 13872496542763149099064) (lf 138554572316784))) (node (node (node (lf 1646745) (lf 139650057732222) (lf 1646745) (lf 1646745)) (node (lf 1098977826827436180) (lf 1035953265466703956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 193520556802128) (lf 882793498230161434) (lf 193520556802128) (lf 193520556802128)) (lf 3293511)) (node (node (lf 1220629) (lf 138550948773934) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 1044959917515800588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110232232) (lf 1153035865627951152) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473791)) (node (node (lf 3422871587) (lf 1144046258828066928) (lf 3422871587) (lf 3422871587)) (node (lf 130305886822541) (lf 1044959919931719728) (lf 130305886822541) (lf 130305886822541)) (lf 141303419314353) (lf 963882479503720524)) (node (node (lf 95119232770189) (lf 138553901662310) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788950) (lf 990879888481943566) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304358953151) (lf 11543707678)))) (node (node (node (node (lf 1138823) (lf 117660227125278) (lf 1138823) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 8486466156383682871372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769429) (lf 828750302298963988) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 918813498284261508) (lf 1008918478260535372) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015911211163) (lf 1135033564296691798) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 972874287273410608) (lf 141302345375905) (lf 141302345375905)) (lf 3539287)) (node (node (lf 1677910037) (lf 123157382692918) (lf 1677910037) (lf 1677910037)) (node (lf 4899528773) (lf 124805308399638) (lf 4899528773) (lf 4899528773)) (node (lf 16175177957) (lf 1153035867104346182) (lf 16175177957) (lf 16175177957)) (lf 12081004677)) (node (node (lf 56628003266595) (lf 117655797940278) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893165199) (lf 1022438076188426328) (lf 13893165199) (lf 13893165199)) (lf 1728691) (lf 8926462036))) (node (node (node (lf 1220741) (lf 8053751838) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 1144052857508446284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728715) (lf 1153040261795479572) (lf 1728715) (lf 1728715)) (lf 3440927)) (node (node (lf 1140973581) (lf 1026943871886327904) (lf 1140973581) (lf 1140973581)) (node (lf 69823216607263) (lf 9371981942711529554020) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074083391570215076) (lf 972885282389688388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 12550627475) (lf 1080976072835465292) (lf 12550627475) (lf 12550627475)) (node (lf 15638077641) (lf 124806382223408) (lf 15638077641) (lf 15638077641)) (lf 7449927759) (lf 117659824873558)) (node (node (lf 3825606697) (lf 16912416822) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353741) (lf 828750301762093068) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631) (lf 138553498591328))) (node (node (node (lf 1187975) (lf 1008901985586118702) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 1026938369496236116) (lf 12550840499) (lf 12550840499)) (node (lf 2089185) (lf 1153012774138593302) (lf 2089185) (lf 2089185)) (lf 3277113)) (node (node (lf 1543675923) (lf 16912842872) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 1022399588180606988) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 8117360117232259432486) (lf 66528037642343) (lf 66528037642343)) (lf 3424633)) (node (node (lf 34636696838159) (lf 117659824750678) (lf 34636696838159) (lf 34636696838159)) (node (lf 51132458639373) (lf 1022421580158320678) (lf 51132458639373) (lf 51132458639373)) (lf 13577312605488510992464) (lf 139646903238710)) (node (node (lf 11745468587) (lf 1008923976758198358) (lf 11745468587) (lf 11745468587)) (node (lf 1728659) (lf 7010438366023221690382) (lf 1728659) (lf 1728659)) (lf 1153060609204256988) (lf 16912523384))) (node (node (node (lf 1812062219) (lf 131952938975286) (lf 1812062219) (lf 1812062219)) (node (lf 34638441930775) (lf 1144039658134208596) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305041) (lf 990879889287249946) (lf 15101305041) (lf 15101305041)) (lf 3457357)) (node (node (lf 83572884127876) (lf 8265060175009817395246) (lf 83572884127876) (lf 83572884127876)) (node (lf 56630687899719) (lf 1022421578547707918) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133264657432618) (lf 7969849224932702535736) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 11543830558)) (node (node (lf 12013887651) (lf 112162668904502) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 1022431476971077688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818464107210014896) (lf 138552156397644)) (node (node (lf 130303739076749) (lf 1144046259230720112) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384967) (lf 1153012773601722382) (lf 14564384967) (lf 14564384967)) (lf 17114783935) (lf 138550142418974)))) (node (node (node (node (lf 1204363) (lf 139650460008478) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 9371909871923351961676) (lf 105015240155303) (lf 105015240155303)) (node (lf 103972048137830297449857048) (lf 972865490375082004) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326217)) (node (node (lf 1171471) (lf 138552156717132) (lf 1171471) (lf 1171471)) (node (lf 102816283967642) (lf 1144031961552978006) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876195) (lf 972878685319921720) (lf 1876195) (lf 1876195)) (lf 3342681)) (node (node (lf 5973155865) (lf 16912908342) (lf 5973155865) (lf 5973155865)) (node (lf 7047028805) (lf 1022421579084578838) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 1153040265822011472) (lf 16980484325) (lf 16980484325)) (lf 131952939147376)) (node (node (lf 88859811120682653817520134) (lf 138553498271798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434573) (lf 140752723869788) (lf 62127843434573) (lf 62127843434573)) (lf 8121131093) (lf 16912539732))) (node (node (node (lf 122887) (lf 138552827101214) (lf 122887) (lf 122887)) (node (lf 11216124826914795094032) (lf 138552290213966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 7969687076654419230742) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 5435957261) (lf 138553498894432) (lf 5435957261) (lf 5435957261)) (node (lf 139650796044462) (lf 1144052859119059044) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 990900780410830918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539307)) (node (node (lf 221205) (lf 1080977172347093070) (lf 221205) (lf 221205)) (node (lf 13758980291) (lf 124807858618438) (lf 13758980291) (lf 13758980291)) (lf 7449731119) (lf 12080578567)) (node (node (lf 11879653543) (lf 963882482926272588) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353681) (lf 990879888347725836) (lf 132506252353681) (lf 132506252353681)) (lf 17114783975) (lf 125353386246244))) (node (node (node (lf 1187973) (lf 12483723436) (lf 1187973) (lf 1187973)) (node (lf 12550824083) (lf 138552827101268) (lf 12550824083) (lf 12550824083)) (node (lf 2089175) (lf 8117423158830949711894) (lf 2089175) (lf 2089175)) (lf 3547567)) (node (node (lf 10403094675) (lf 98967724130350) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 1022413881831981068) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205487591464) (lf 8117423167627042734118) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539321)) (node (node (lf 10551816850382935736334) (lf 123157382889568) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 121510062301387) (lf 1022438072832983078) (lf 121510062301387) (lf 121510062301387)) (lf 141303419363537) (lf 125356808904804)) (node (node (lf 11745452195) (lf 1035951072080609376) (lf 11745452195) (lf 11745452195)) (node (lf 48933972254741) (lf 8117261024846317568014) (lf 48933972254741) (lf 48933972254741)) (lf 139104597410012) (lf 139647037456504))) (node (node (node (lf 13624254603) (lf 112162669690956) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 1144040757645852756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821465) (lf 8117423161029972967450) (lf 17248821465) (lf 17248821465)) (lf 3539279)) (node (node (lf 1237015) (lf 1008901980485746734) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 1022399588717477908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 8117450199120411656248) (lf 1941675) (lf 1941675)) (lf 112159246352414)) (node (node (lf 99517413499043) (lf 112155823800374) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695823) (lf 1044959920871243838) (lf 1695823) (lf 1695823)) (lf 9445818463007429755056) (lf 138552290631758)) (node (node (lf 1062946280693907596) (lf 927853681478058060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 118211661586583) (lf 8117423154432903200782) (lf 118211661586583) (lf 118211661586583)) (lf 141304359002337) (lf 12080283678))))) (node (node (node (node (node (lf 548875) (lf 12482691102) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 1035940071327039564) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076770979996205891734) (lf 1153042460416114702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1157564759124345056)) (node (node (lf 13624369291) (lf 131953878990960) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289750265880) (lf 139646433427540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 141302345474265) (lf 828752502127525924) (lf 141302345474265) (lf 141302345474265)) (lf 3391829)) (node (node (lf 84023517438318590189256710) (lf 1008901982096457774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127008023109831) (lf 1022418280415428628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 1153040264211398712) (lf 1859755) (lf 1859755)) (lf 126452897726494)) (node (node (lf 125906229502117) (lf 1080977167783411766) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920480632667160590) (lf 1022438074980466758) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007251) (lf 123154362794068))) (node (node (node (lf 1597603) (lf 112158239719454) (lf 1597603) (lf 1597603)) (node (lf 105015105904807) (lf 1026932873280389196) (lf 105015105904807) (lf 105015105904807)) (node (lf 1008925627905540248) (lf 7231952420594004721684) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178773)) (node (node (lf 81605370651179753903570950) (lf 16912842836) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8523341879) (lf 1135033564967780448) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 891817190561988670) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 10805780629) (lf 126456320917606) (lf 10805780629) (lf 10805780629)) (node (lf 14027399367) (lf 1044959918186889238) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 1153049062720471132) (lf 15906480301) (lf 15906480301)) (lf 98967724531758)) (node (node (lf 1384489) (lf 1144039658134208566) (lf 1384489) (lf 1384489)) (node (lf 101553901350691461164236816) (lf 1153002877862707212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023543) (lf 138552827486294))) (node (node (node (lf 1237127) (lf 138553900974110) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 1135024767666667598) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305037) (lf 855771900197453846) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 14026940559) (lf 138553767329892) (lf 14026940559) (lf 14026940559)) (node (lf 4228325425) (lf 1144040757646000230) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 140751448309840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393)) (node (node (lf 172045) (lf 125356405981268) (lf 172045) (lf 172045)) (node (lf 13893197963) (lf 17181728928) (lf 13893197963) (lf 13893197963)) (lf 17114718439) (lf 123154362794038)) (node (node (lf 15637749925) (lf 1035941176475959374) (lf 15637749925) (lf 15637749925)) (node (lf 8855446076609906933904) (lf 1153035863212032012) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13872496543863466164312) (lf 138553901244518))) (node (node (node (lf 1384593) (lf 131953476337776) (lf 1384593) (lf 1384593)) (node (lf 1098979476296319140) (lf 123153356161108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1585320401323098192) (lf 1153049058022850582) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162439)) (node (node (lf 14161207443) (lf 1080959575597170734) (lf 14161207443) (lf 14161207443)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461608) (lf 8117423173124600873008) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3383707)) (node (node (lf 123156108083344) (lf 1080990366486626406) (lf 123156108083344) (lf 123156108083344)) (node (lf 121510062301325) (lf 1022425978875985968) (lf 121510062301325) (lf 121510062301325)) (lf 141303419347121) (lf 139650460065918)) (node (node (lf 6862972516324592599178) (lf 1035953271103864932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 882793497424855054) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884832075838) (lf 123156845821982)))) (node (node (node (node (lf 1138821) (lf 16911876126) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 1144026463994544204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 1153003977911222292) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 9887797105876965343236) (lf 927853684967718988) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416516248) (lf 1026938370838528086) (lf 12416516248) (lf 12416516248)) (node (lf 141302345474209) (lf 828759099197292592) (lf 141302345474209) (lf 141302345474209)) (lf 3424599)) (node (node (lf 117657945956486) (lf 1144052855495180334) (lf 117657945956486) (lf 117657945956486)) (node (lf 8486466157489772093574) (lf 1022438071625023508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 1153035866970128452) (lf 7584194661) (lf 7584194661)) (lf 139646903238686)) (node (node (lf 8412526040113556504708) (lf 16912121910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730831) (lf 1022438075651555408) (lf 16040730831) (lf 16040730831)) (lf 2023603) (lf 126452897726548))) (node (node (node (lf 303109) (lf 117653516222494) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 1080976068808933452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810587) (lf 1153022669609173012) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 927837190414786694) (lf 1080981569856733270) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638307647519) (lf 1144037459111116896) (lf 34638307647519) (lf 34638307647519)) (node (lf 128108474179749) (lf 1044939577892864062) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 14563942553) (lf 112162266316876) (lf 14563942553) (lf 14563942553)) (node (lf 14564270277) (lf 1044959918455324698) (lf 14564270277) (lf 14564270277)) (lf 7584211023) (lf 1144009971924451374)) (node (node (lf 7046766631) (lf 131949449314358) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353743) (lf 720660612170072076) (lf 132506252353743) (lf 132506252353743)) (lf 8121147447) (lf 1035951068658057312))) (node (node (node (lf 335889) (lf 139654889193502) (lf 335889) (lf 335889)) (node (lf 1080961229026328720) (lf 138552290508878) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 138553499295948) (lf 972865490509299734) (lf 138553499295948) (lf 138553499295948)) (lf 3309873)) (node (node (lf 11879587985) (lf 131952939040880) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 139654889193592) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 140752253616220) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 17044242358287) (lf 1008923976355545174) (lf 17044242358287) (lf 17044242358287)) (node (lf 51132727140421) (lf 1044959919126413348) (lf 51132727140421) (lf 51132727140421)) (lf 16040714415) (lf 16912523318)) (node (node (lf 1400875) (lf 126456320278612) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 720657313769357326) (lf 14430134467) (lf 14430134467)) (lf 1040507) (lf 138554572333168))) (node (node (node (lf 1646761) (lf 112161729380406) (lf 1646761) (lf 1646761)) (node (lf 1098979476296204436) (lf 1080989262411497556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 193520556769360) (lf 891800697484918810) (lf 193520556769360) (lf 193520556769360)) (lf 3342663)) (node (node (lf 10182981044251920580612) (lf 1144016571611463726) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1026932878448541828) (lf 1022399588314824718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992018976014504) (lf 1153040263674527792) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506559)) (node (node (lf 11208532131) (lf 16912908408) (lf 11208532131) (lf 11208532131)) (node (lf 130306960629901) (lf 140752723509296) (lf 130306960629901) (lf 130306960629901)) (lf 132506789224625) (lf 1026932874287022156)) (node (node (lf 97318390243469) (lf 1144040761672581222) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557713690646) (lf 140748226936846) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17249067247) (lf 16912842782)))) (node (node (node (node (lf 1204359) (lf 126456320278558) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 8855401037858544992332) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526426865737) (lf 855771900063236116) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 1026932876770050124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104466155454634) (lf 1080981566367072342) (lf 104466155454634) (lf 104466155454634)) (node (lf 9445746396616225063072) (lf 990888685782925360) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3178841)) (node (node (lf 5972893719) (lf 125356405981238) (lf 5972893719) (lf 5972893719)) (node (lf 5436416071) (lf 1022407285433204758) (lf 5436416071) (lf 5436416071)) (node (lf 16980517101) (lf 1153040265150922822) (lf 16980517101) (lf 16980517101)) (lf 11543814198)) (node (node (lf 56628540203047) (lf 138552827101238) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781587041621250719886) (lf 1044959922616074328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1108019663920054450) (lf 8053751815))) (node (node (node (lf 1351813) (lf 16912121886) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 963883575726997582) (lf 1450033) (lf 1450033)) (node (lf 1728667) (lf 1153042460818767892) (lf 1728667) (lf 1728667)) (lf 3473695)) (node (node (lf 3288473615) (lf 1035951071141085280) (lf 3288473615) (lf 3288473615)) (node (lf 140200551866543) (lf 9372026978707803340900) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 990899680899203140) (lf 57731273252903) (lf 57731273252903)) (lf 3506535)) (node (node (lf 12550627467) (lf 112162266611788) (lf 12550627467) (lf 12550627467)) (node (lf 15638143177) (lf 124806919094328) (lf 15638143177) (lf 15638143177)) (lf 7449927727) (lf 123157383012448)) (node (node (lf 7046832169) (lf 139654889193526) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556881) (lf 855771899526365196) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679) (lf 1144037459715145824))) (node (node (node (lf 1253511) (lf 1026916384095633454) (lf 1253511) (lf 1253511)) (node (lf 12148170915) (lf 1035945568885194836) (lf 12148170915) (lf 12148170915)) (node (lf 15101255887) (lf 1153018271696814102) (lf 15101255887) (lf 15101255887)) (lf 3350935)) (node (node (lf 3422724115) (lf 139649520484472) (lf 3422724115) (lf 3422724115)) (node (lf 14161633475) (lf 1022401787203895308) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1153018272770555942) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 1288063580369010710) (lf 1026943872423198816) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 100344827939109294114947140) (lf 1022424878693253158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992432) (lf 139647037456438)) (node (node (lf 11611234467) (lf 1035945574522470486) (lf 11611234467) (lf 11611234467)) (node (lf 48933972369477) (lf 8117243010447808053262) (lf 48933972369477) (lf 48933972369477)) (lf 140754468897004) (lf 16912416775))) (node (node (node (lf 9597722763) (lf 11543707702) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 1080990361923141716) (lf 31339772698647) (lf 31339772698647)) (node (lf 17248821469) (lf 140748227035162) (lf 17248821469) (lf 17248821469)) (lf 3359055)) (node (node (lf 810731505810817156) (lf 8855355985369596788782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 47834057990211) (lf 1022431474152505358) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958125) (lf 8117423177522647384120) (lf 1958125) (lf 1958125)) (lf 95666571690014)) (node (node (lf 1351717) (lf 123157785346102) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1022435875017654328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8892402629997261095088) (lf 138552156414028)) (node (node (lf 792728653582860428) (lf 16912957560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577667287) (lf 8117360104038119899150) (lf 16577667287) (lf 16577667287)) (lf 17114718399) (lf 1144009971319816222)))) (node (node (node (node (lf 1335435) (lf 927853678659469342) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 1008918474770874444) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159866687688) (lf 990879888884596756) (lf 123159866687688) (lf 123159866687688)) (lf 3244301)) (node (node (lf 25840603766799) (lf 1144026467081896012) (lf 25840603766799) (lf 25840603766799)) (node (lf 855786745484361882) (lf 1144052858179534934) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892579) (lf 990893083829436472) (lf 1892579) (lf 1892579)) (lf 3318163)) (node (node (lf 10268893333) (lf 139650057355318) (lf 10268893333) (lf 10268893333)) (node (lf 5973352521) (lf 1022424877619511318) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 1153042464845299792) (lf 15906676941) (lf 15906676941)) (lf 131952939163760)) (node (node (lf 783718705347707014) (lf 1035953265466703926) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523155985) (lf 140753059471464) (lf 44535523155985) (lf 44535523155985)) (lf 7852564565) (lf 139646903238740))) (node (node (node (lf 188423) (lf 123153356161054) (lf 188423) (lf 188423)) (node (lf 97318524526761) (lf 8412679181188222074958) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767885) (lf 8117261029244364079126) (lf 53332555767885) (lf 53332555767885)) (lf 3227941)) (node (node (lf 5436219409) (lf 1144037462198173792) (lf 5436219409) (lf 5436219409)) (node (lf 17047216302) (lf 1080990362460094566) (lf 17047216302) (lf 17047216302)) (node (lf 135805324288167) (lf 140750777221190) (lf 135805324288167) (lf 135805324288167)) (lf 3285391)) (node (node (lf 6241345557) (lf 113261778239566) (lf 6241345557) (lf 6241345557)) (node (lf 1679563) (lf 124808529707088) (lf 1679563) (lf 1679563)) (lf 16175194343) (lf 16912908421)) (node (node (lf 12416524455) (lf 1008918479200059468) (lf 12416524455) (lf 12416524455)) (node (lf 8855446076609906966728) (lf 140748226920460) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114783959) (lf 138553767010404))) (node (node (node (lf 1253509) (lf 112162267037772) (lf 1253509) (lf 1253509)) (node (lf 101716973740181) (lf 1144031961552699476) (lf 101716973740181) (lf 101716973740181)) (node (lf 2089167) (lf 1153025968278323222) (lf 2089167) (lf 2089167)) (lf 3195205)) (node (node (lf 12013707411) (lf 1008905284255219758) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 1022418279878557708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404901) (lf 1153025969352065062) (lf 132506789404901) (lf 132506789404901)) (lf 3187075)) (node (node (lf 10805772432) (lf 138553498959968) (lf 10805772432) (lf 10805772432)) (node (lf 114912724082829) (lf 1044959919260631078) (lf 114912724082829) (lf 114912724082829)) (lf 141303419363505) (lf 131953878671472)) (node (node (lf 12550791339) (lf 1080987068354396256) (lf 12550791339) (lf 12550791339)) (node (lf 51132995510293) (lf 747685508603494414) (lf 51132995510293) (lf 51132995510293)) (lf 2089087) (lf 139654889250942))) (node (node (node (lf 10403045515) (lf 12483657812) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730988573316399126) (lf 131949449314388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272225) (lf 1153025968546758682) (lf 15101272225) (lf 15101272225)) (lf 3178833)) (node (node (lf 47830836387863) (lf 1080959575597416494) (lf 47830836387863) (lf 47830836387863)) (node (lf 98531217821732469624815622) (lf 124805308383252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1153029269094957112) (lf 1958115) (lf 1958115)) (lf 113258757996574)) (node (node (lf 125905692565667) (lf 963882476215304246) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535523106831) (lf 1022435875822960708) (lf 44535523106831) (lf 44535523106831)) (lf 679987) (lf 1144027564110495822)) (node (node (lf 1062944631225090188) (lf 1135020369485873228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577650887) (lf 1153029266276384782) (lf 16577650887) (lf 16577650887)) (lf 141304358904033) (lf 131953475846174))))) (node (node (node (node (node (lf 286739) (lf 123151745204254) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 1080976068271833164) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 1153049057485979662) (lf 1777753) (lf 1777753)) (lf 141304291786976)) (node (node (lf 7453250302387237781643) (lf 12483657848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416614568) (lf 139654889193556) (lf 12416614568) (lf 12416614568)) (node (lf 123709890961569) (lf 855774099891798052) (lf 123709890961569) (lf 123709890961569)) (lf 3424597)) (node (node (lf 84023517546404981246148614) (lf 1135033561612337198) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7896134315035445444742) (lf 1022425976996937748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 8560280143281303289912) (lf 1663147) (lf 1663147)) (lf 131950455947294)) (node (node (lf 6641602578041397330052) (lf 1144027563506122806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912858300559) (lf 1044959921408114758) (lf 114912858300559) (lf 114912858300559)) (lf 2007219) (lf 125353251864660))) (node (node (node (lf 7158066364012550996100) (lf 138552155930654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105904783) (lf 8855473095452583051340) (lf 105015105904783) (lf 105015105904783)) (node (lf 123159866572952) (lf 7969822183543728963604) (lf 123159866572952) (lf 123159866572952)) (lf 3227925)) (node (node (lf 96216999387275) (lf 139649520484436) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243487) (lf 1080987063925211232) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280612) (lf 936853186835775550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 12416393365) (lf 16912957620) (lf 12416393365) (lf 12416393365)) (node (lf 14564270279) (lf 140752723296278) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 1008901983103090734)) (node (node (lf 2751782949) (lf 1080990361923141686) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 720658413146783756) (lf 132505178595533) (lf 132505178595533)) (lf 8523817079) (lf 138552827502678))) (node (node (node (lf 1368199) (lf 138554572144670) (lf 1368199) (lf 1368199)) (node (lf 797232803100295312) (lf 1008919574282502222) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16980386013) (lf 882793497961725974) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 10805715085) (lf 1144039661221429348) (lf 10805715085) (lf 10805715085)) (node (lf 466993) (lf 1144052859253276774) (lf 466993) (lf 466993)) (node (lf 8781695141208057757862) (lf 990910676015480920) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023)) (node (node (lf 6241296397) (lf 131953475846228) (lf 6241296397) (lf 6241296397)) (node (lf 1663171) (lf 1022408385884373028) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 131950321729590)) (node (node (lf 12416589993) (lf 1080977172749746254) (lf 12416589993) (lf 12416589993)) (node (lf 8855446076609772716176) (lf 1153040261258608652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13872496543863466164280) (lf 1144040758250029158))) (node (node (node (lf 1646737) (lf 12081004664) (lf 1646737) (lf 1646737)) (node (lf 1098979476296319124) (lf 138553498271828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1585320401323098192) (lf 828750302701617178) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211591)) (node (node (lf 12013756563) (lf 1144009971319881774) (lf 12013756563) (lf 12013756563)) (node (lf 918844288368394372) (lf 1022435872064864268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855486620552901755048) (lf 1153029268558086192) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408255)) (node (node (lf 123156108083344) (lf 126455917772902) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306155323533) (lf 1022431476434206768) (lf 130306155323533) (lf 130306155323533)) (lf 132507057660081) (lf 927853682484691020)) (node (node (lf 97318390292645) (lf 1080990366889279590) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426915254295) (lf 936836692953399310) (lf 65426915254295) (lf 65426915254295)) (lf 14093884496544902529086) (lf 125355869110302)))) (node (node (node (node (lf 1204357) (lf 139646432886814) (lf 1204357) (lf 1204357)) (node (lf 91277957880799342247591950) (lf 8265105227498765598796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48934106603545) (lf 720660612706942996) (lf 48934106603545) (lf 48934106603545)) (lf 3547567)) (node (node (lf 112711552835723) (lf 112161729445964) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716906541208) (lf 1135032464785047638) (lf 101716906541208) (lf 101716906541208)) (node (lf 141302345441489) (lf 855780696961564720) (lf 141302345441489) (lf 141302345441489)) (lf 3473751)) (node (node (lf 117657878806662) (lf 113261777895478) (lf 117657878806662) (lf 117657878806662)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 1153042464039993412) (lf 7584194637) (lf 7584194637)) (lf 139647037456414)) (node (node (lf 1368103) (lf 1026938369496236086) (lf 1368103) (lf 1368103)) (node (lf 14027448463) (lf 1044959922079203408) (lf 14027448463) (lf 14027448463)) (lf 1859795) (lf 131950321729620))) (node (node (node (lf 565253) (lf 123151745450014) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 1135039061183823948) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787611) (lf 1153025968144105492) (lf 14832787611) (lf 14832787611)) (lf 3277079)) (node (node (lf 927837190347636870) (lf 117659287879766) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 69823216672815) (lf 1144052858850623584) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 140750240350270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457381)) (node (node (lf 14564139161) (lf 963882482523619404) (lf 14564139161) (lf 14564139161)) (node (lf 15638012101) (lf 124805576917028) (lf 15638012101) (lf 15638012101)) (lf 7584210991) (lf 12483723397)) (node (node (lf 3288670245) (lf 138554572144694) (lf 3288670245) (lf 3288670245)) (node (lf 132505178595473) (lf 1153006176397639692) (lf 132505178595473) (lf 132505178595473)) (lf 8523800679) (lf 123154228772960))) (node (node (node (lf 598033) (lf 102266259734574) (lf 598033) (lf 598033)) (node (lf 1080961229026295952) (lf 1144052857642664014) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1843415) (lf 990879889018814486) (lf 1843415) (lf 1843415)) (lf 3424567)) (node (node (lf 14027071633) (lf 138554572636272) (lf 14027071633) (lf 14027071633)) (node (lf 13356277955) (lf 1022395190134030348) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 140753058922600) (lf 62129454243941) (lf 62129454243941)) (lf 3375481)) (node (node (lf 34636696870935) (lf 1026938374865059926) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535388872717) (lf 140752723410980) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 16911876103)) (node (node (lf 3154468899) (lf 12483231828) (lf 3154468899) (lf 3154468899)) (node (lf 14430134419) (lf 1153002877996924942) (lf 14430134419) (lf 14430134419)) (lf 141304224719069) (lf 1144046255808168048))) (node (node (node (lf 7379454317793767374980) (lf 123156845822006) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772796951) (lf 125352379449428) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585320401323098192) (lf 936836693758705690) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375437)) (node (node (lf 99516071190675) (lf 7600977388355065577518) (lf 99516071190675) (lf 99516071190675)) (node (lf 1026932878649892996) (lf 124805308334094) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 1153042462697816112) (lf 892971) (lf 892971)) (lf 3539327)) (node (node (lf 11476983971) (lf 139650057355384) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 1022421581366280248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419117745) (lf 1035940073541779532)) (node (node (lf 130304007577765) (lf 131953878564976) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419007622332438) (lf 1153011674090078222) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304358887615) (lf 102266258702366)))) (node (node (node (node (lf 1335431) (lf 12483231774) (lf 1335431) (lf 1335431)) (node (lf 105015240155307) (lf 963882478497087564) (lf 105015240155307) (lf 105015240155307)) (node (lf 66526426865689) (lf 891800697082265620) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 918828891447050372) (lf 1080976072298594380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104466155454618) (lf 1135039061854912598) (lf 104466155454618) (lf 104466155454618)) (node (lf 827491) (lf 140749300826160) (lf 827491) (lf 827491)) (lf 3227993)) (node (node (lf 3825410069) (lf 131953475846198) (lf 3825410069) (lf 3825410069)) (node (lf 5436416069) (lf 1022413882503069718) (lf 5436416069) (lf 5436416069)) (node (lf 16175177933) (lf 1153049061244076102) (lf 16175177933) (lf 16175177933)) (lf 125355869380708)) (node (node (lf 88858040197222780681601030) (lf 1026943867054456886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 140752723837016) (lf 1712209) (lf 1712209)) (lf 2007157) (lf 9060679764))) (node (node (node (lf 1613957) (lf 139646433132574) (lf 1613957) (lf 1613957)) (node (lf 7583703087) (lf 1008919572671791182) (lf 7583703087) (lf 7583703087)) (node (lf 1663131) (lf 1153049057888632852) (lf 1663131) (lf 1663131)) (lf 3490079)) (node (node (lf 5435957263) (lf 1080987067414872160) (lf 5435957263) (lf 5435957263)) (node (lf 139650796044462) (lf 138553766903908) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 140750643003460) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309929)) (node (node (lf 102264984453258) (lf 1144026467618766924) (lf 102264984453258) (lf 102264984453258)) (node (lf 5302231115) (lf 124807321747518) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 125356406251620)) (node (node (lf 7046897705) (lf 927853685907243084) (lf 7046897705) (lf 7046897705)) (node (lf 132505178579089) (lf 936836692819181580) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647) (lf 1035953267681312868))) (node (node (node (lf 1384583) (lf 138550143451182) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 1080981565829988436) (lf 12148170899) (lf 12148170899)) (node (lf 17114603735) (lf 1153022669743390742) (lf 17114603735) (lf 17114603735)) (lf 3440961)) (node (node (lf 1812127763) (lf 139654889570430) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 124805308317708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 7010591501604692099110) (lf 66528037642341) (lf 66528037642341)) (lf 3473785)) (node (node (lf 1288063580369010702) (lf 1035951071677956192) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 100344827939107644646129676) (lf 1022431475763118118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13577312605488510795824) (lf 12483338324)) (node (node (lf 12550774955) (lf 138552827920470) (lf 12550774955) (lf 12550774955)) (node (lf 51133264076869) (lf 1153003977508569102) (lf 51133264076869) (lf 51133264076869)) (lf 140754468896988) (lf 16912539768))) (node (node (node (lf 10403029131) (lf 16912842806) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 126451891093588) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304993) (lf 1153018271965249562) (lf 15101304993) (lf 15101304993)) (lf 3457359)) (node (node (lf 98966046916740) (lf 918829989548884014) (lf 98966046916740) (lf 98966046916740)) (node (lf 56630687883331) (lf 1044959917650018318) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941731) (lf 1153025970560024632) (lf 1941731) (lf 1941731)) (lf 12080701470)) (node (node (lf 1315073083908046852) (lf 16912957494) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8707854107422429315212) (lf 1044959920468590648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107209818288) (lf 1144026464598868044)) (node (node (lf 1062946280693907620) (lf 139654889685118) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134471) (lf 1153018271159943182) (lf 14430134471) (lf 14430134471)) (lf 1153061708850118846) (lf 12080037918)))) (node (node (node (node (lf 1597579) (lf 112155823800350) (lf 1597579) (lf 1597579)) (node (lf 105015240155279) (lf 1135030265090670668) (lf 105015240155279) (lf 105015240155279)) (node (lf 1008925627905540248) (lf 140748226986004) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162383)) (node (node (lf 43432789811215) (lf 1026933976281677902) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564735) (lf 1026943868396666976) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1044936279357980728) (lf 1859779) (lf 1859779)) (lf 3375457)) (node (node (lf 10805780631) (lf 12483723348) (lf 10805780631) (lf 10805780631)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 8560280160873489334360) (lf 15906676909) (lf 15906676909)) (lf 11543814264)) (node (node (lf 8486285992611741450374) (lf 1080989262411497526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 720654015100207116) (lf 62128917192783) (lf 62128917192783)) (lf 16980549861) (lf 1026938371845161046))) (node (node (node (lf 319495) (lf 138553498271774) (lf 319495) (lf 319495)) (node (lf 97318524526737) (lf 8486466157483194499150) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510321749) (lf 747685509140365334) (lf 6510321749) (lf 6510321749)) (lf 3309861)) (node (node (lf 9731956877) (lf 1035953270164340836) (lf 9731956877) (lf 9731956877)) (node (lf 139650796044462) (lf 1135039062928654438) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 972891879459455056) (lf 128108608413863) (lf 128108608413863)) (lf 3375473)) (node (node (lf 221197) (lf 1144027567130394702) (lf 221197) (lf 221197)) (node (lf 13758980235) (lf 124809066578008) (lf 13758980235) (lf 13758980235)) (lf 17114734831) (lf 16912908423)) (node (node (lf 15637749927) (lf 1035940076964331596) (lf 15637749927) (lf 15637749927)) (node (lf 8265082710607389065360) (lf 1153018271025725452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577781975) (lf 138553767026788))) (node (node (node (lf 1384581) (lf 12081004628) (lf 1384581) (lf 1384581)) (node (lf 101716973625493) (lf 1026943867054456916) (lf 101716973625493) (lf 101716973625493)) (node (lf 139653010866382) (lf 8117504223624242528278) (lf 139653010866382) (lf 139653010866382)) (lf 3260741)) (node (node (lf 14161191059) (lf 98967724425262) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 1022421578413490188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 8117504232420335550502) (lf 132506789404841) (lf 132506789404841)) (lf 3219847)) (node (node (lf 123156108083344) (lf 1144037462735044704) (lf 123156108083344) (lf 123156108083344)) (node (lf 112713566560397) (lf 140752723427366) (lf 112713566560397) (lf 112713566560397)) (lf 132507191877809) (lf 12483338360)) (node (node (lf 11745452171) (lf 123157785542752) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632900) (lf 792721504877281294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1720444884832141422) (lf 139654889267326))) (node (node (node (lf 11476787339) (lf 123157785968736) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 138554572144724) (lf 1515577) (lf 1515577)) (node (lf 17248821457) (lf 1153040262198132762) (lf 17248821457) (lf 17248821457)) (lf 3244369)) (node (node (lf 47830836371475) (lf 138550142730286) (lf 47830836371475) (lf 47830836371475)) (node (lf 98531217821735768226848774) (lf 1022407285298987028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 1153030368606601272) (lf 1958091) (lf 1958091)) (lf 9060384798)) (node (node (lf 125906229436579) (lf 1026932871938015286) (lf 125906229436579) (lf 125906229436579)) (node (lf 12322920481182758551622) (lf 140752723673156) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 111830139851395718072385586) (lf 117656670355540)) (node (node (lf 1062946280693858444) (lf 963882476215369804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430036119) (lf 1153030365788028942) (lf 14430036119) (lf 14430036119)) (lf 141304224686305) (lf 12080578590))))) (node (node (node (node (node (lf 548883) (lf 131948911968286) (lf 548883) (lf 548883)) (node (lf 34637904994319) (lf 112158239785036) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348821) (lf 720658413683654676) (lf 53332287348821) (lf 53332287348821)) (lf 141304157569248)) (node (node (lf 1155085) (lf 16912957612) (lf 1155085) (lf 1155085)) (node (lf 12416614552) (lf 1135030265761759318) (lf 12416614552) (lf 12416614552)) (node (lf 141302345474257) (lf 140748495519780) (lf 141302345474257) (lf 141302345474257)) (lf 3473749)) (node (node (lf 83573018345606) (lf 1135039059170557998) (lf 83573018345606) (lf 83573018345606)) (node (lf 8486430125394151096454) (lf 1022431474555158548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986468854513834) (lf 1153042463234687032) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 9060679710)) (node (node (lf 8412490009117514285188) (lf 123151745450038) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027448519) (lf 140752723689542) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 125351037140999))) (node (node (node (lf 106501) (lf 1080977167783411742) (lf 106501) (lf 106501)) (node (lf 7010555477762724118670) (lf 1035940072535146572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810643) (lf 8117396136133673811988) (lf 1810643) (lf 1810643)) (lf 3277077)) (node (node (lf 783705509597364358) (lf 1008923975818674262) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8523341871) (lf 1135039062526001248) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 972881983854805054) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461)) (node (node (lf 14563877013) (lf 139650460450942) (lf 14563877013) (lf 14563877013)) (node (lf 15638012103) (lf 124805308432410) (lf 15638012103) (lf 15638012103)) (lf 7584211047) (lf 1035923580867362862)) (node (node (lf 3288670247) (lf 126451891093558) (lf 3288670247) (lf 3288670247)) (node (lf 114912858316945) (lf 7969669056758351577100) (lf 114912858316945) (lf 114912858316945)) (lf 8121147495) (lf 1144031962157006934))) (node (node (node (lf 1630343) (lf 16912416798) (lf 1630343) (lf 1630343)) (node (lf 1080961229026328744) (lf 1135033563759820878) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16980353229) (lf 891800697216483350) (lf 16980353229) (lf 16980353229)) (lf 3506479)) (node (node (lf 11879456909) (lf 1080990365949755494) (lf 11879456909) (lf 11879456909)) (node (lf 175926021652528) (lf 138554572210288) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076843046387410583718) (lf 1044953871544025176) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859)) (node (node (lf 761877) (lf 12080578644) (lf 761877) (lf 761877)) (node (lf 1663115) (lf 1022418281489170468) (lf 1663115) (lf 1663115)) (lf 16040911023) (lf 131950455947318)) (node (node (lf 15637815465) (lf 138552291049550) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 1153042460281896972) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466033208) (lf 131950456012912))) (node (node (node (lf 1384601) (lf 16912908460) (lf 1384601) (lf 1384601)) (node (lf 9002839869819446395028) (lf 1144037459110920276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556802136) (lf 855771900465889306) (lf 193520556802136) (lf 193520556802136)) (lf 3260743)) (node (node (lf 14161240211) (lf 1008908582790103086) (lf 14161240211) (lf 14161240211)) (node (lf 8412634141899923931268) (lf 1022438071088152588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1153030368069730352) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441023)) (node (node (lf 2617548835) (lf 131953475911792) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 1022435874480783408) (lf 121509793800333) (lf 121509793800333)) (lf 141303419314385) (lf 112159246417996)) (node (node (lf 97318390292621) (lf 126456320426086) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419557713788998) (lf 972865489972428814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17249067255) (lf 131952938975262)))) (node (node (node (node (lf 1335429) (lf 12482936862) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 8412679180088710447180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526963769431) (lf 1153006176934510612) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 774698310208405636) (lf 963882481986748492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015911276699) (lf 1035945570093285462) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441441) (lf 936845490254381104) (lf 141302345441441) (lf 141302345441441)) (lf 3490135)) (node (node (lf 1253401) (lf 12080283702) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 140752723279892) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 8117504250012521594950) (lf 7315693645) (lf 7315693645)) (lf 95669055447086)) (node (node (lf 56628003282983) (lf 1080981565829988406) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198023) (lf 140752723771472) (lf 13893198023) (lf 13893198023)) (lf 1859763) (lf 131950455947348))) (node (node (node (lf 1155205) (lf 125351037141022) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715618958) (lf 138552156291148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832722075) (lf 1153035863748902932) (lf 14832722075) (lf 14832722075)) (lf 3326231)) (node (node (lf 1187857) (lf 138552827805782) (lf 1187857) (lf 1187857)) (node (lf 69823216672799) (lf 1135033565236215908) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229092) (lf 936856485370658884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359079)) (node (node (lf 1269787) (lf 1008918478797406284) (lf 1269787) (lf 1269787)) (node (lf 14564335817) (lf 124805711134758) (lf 14564335817) (lf 14564335817)) (lf 8523735143) (lf 12080685140)) (node (node (lf 7046766629) (lf 1144046255204073526) (lf 7046766629) (lf 7046766629)) (node (lf 132505178579145) (lf 792721504743063564) (lf 132505178579145) (lf 132505178579145)) (lf 8523800663) (lf 123154362990688))) (node (node (node (lf 79791760605869320014184452) (lf 918829993038544942) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1080961228892078224) (lf 1008923970718318676) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1843407) (lf 140748227002390) (lf 1843407) (lf 1843407)) (lf 3473719)) (node (node (lf 14027202705) (lf 1144046258291196016) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 1022398488668962828) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1153018272636338212) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 34636696870927) (lf 1080981570393604182) (lf 34636696870927) (lf 34636696870927)) (node (lf 51132727140365) (lf 1022413883576811558) (lf 51132727140365) (lf 51132727140365)) (lf 62129454063665) (lf 16912539702)) (node (node (lf 3154468875) (lf 16912957524) (lf 3154468875) (lf 3154468875)) (node (lf 1728707) (lf 720658413281001486) (lf 1728707) (lf 1728707)) (lf 141304224653533) (lf 16912416773))) (node (node (node (lf 1812045835) (lf 125355869110326) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930791) (lf 138553766740052) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305049) (lf 972865490777735194) (lf 15101305049) (lf 15101305049)) (lf 3440973)) (node (node (lf 810731505810817156) (lf 7896125293534955274286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1153049059767681072) (lf 614443) (lf 614443)) (lf 139647037456389)) (node (node (lf 12013854883) (lf 139654889635966) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 1022424879901212728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445818464107210014928) (lf 112159246712908)) (node (node (lf 130304007577741) (lf 138554572750960) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564384979) (lf 8117315068041846112270) (lf 14564384979) (lf 14564384979)) (lf 17249067199) (lf 1008901980485435422)))) (node (node (node (node (lf 1597575) (lf 16912957470) (lf 1597575) (lf 1597575)) (node (lf 97318524510351) (lf 1135024767532449868) (lf 97318524510351) (lf 97318524510351)) (node (lf 103971162662587912732344344) (lf 936836693356052500) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293449)) (node (node (lf 918828891648401540) (lf 112161729740876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 104466155389082) (lf 138552827379798) (lf 104466155389082) (lf 104466155389082)) (node (lf 843875) (lf 855785095008075832) (lf 843875) (lf 843875)) (lf 3277145)) (node (node (lf 5972893717) (lf 12080578614) (lf 5972893717) (lf 5972893717)) (node (lf 5973286981) (lf 1022418280549646358) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 8117540284307098763344) (lf 16175177901) (lf 16175177901)) (lf 125355869397092)) (node (node (lf 88859811084653856798556166) (lf 1080987063388209206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412365) (lf 1044959922884509788) (lf 53331750412365) (lf 53331750412365)) (lf 8121131109) (lf 16912523348))) (node (node (node (lf 1105927) (lf 117655797940254) (lf 1105927) (lf 1105927)) (node (lf 7583703057) (lf 113257751412814) (lf 7583703057) (lf 7583703057)) (node (lf 120960373571738) (lf 720660612841160726) (lf 120960373571738) (lf 120960373571738)) (lf 3522847)) (node (node (lf 3288473613) (lf 123156846018656) (lf 3288473613) (lf 3288473613)) (node (lf 17047216314) (lf 1144039658134372452) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798886) (lf 972886381901316166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457387)) (node (node (lf 1812111373) (lf 1008919578309034062) (lf 1812111373) (lf 1812111373)) (node (lf 13893214411) (lf 124807724400708) (lf 13893214411) (lf 13893214411)) (lf 8523735087) (lf 12080685176)) (node (node (lf 11342766245) (lf 112162668970060) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353737) (lf 972865489838211084) (lf 132506252353737) (lf 132506252353737)) (lf 7986667575) (lf 1080989263955099748))) (node (node (node (lf 1646727) (lf 12081004598) (lf 1646727) (lf 1646727)) (node (lf 12550824099) (lf 117655797940308) (lf 12550824099) (lf 12550824099)) (node (lf 1761487) (lf 7674701301061115166742) (lf 1761487) (lf 1761487)) (lf 3522881)) (node (node (lf 10134659219) (lf 102266662404142) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1022408384273760268) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 1153022670817132582) (lf 62129454227497) (lf 62129454227497)) (lf 3506553)) (node (node (lf 1288063580368977934) (lf 1080987067951743072) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 114912724082885) (lf 1022435873809694758) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363561) (lf 117660227510358)) (node (node (lf 11611234443) (lf 1026943872825852000) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076821) (lf 720660612304289806) (lf 51133264076821) (lf 51133264076821)) (lf 140754468831452) (lf 139646903238776))) (node (node (node (lf 11476770955) (lf 139649520484406) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 138553900974164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272273) (lf 1153022670011826202) (lf 15101272273) (lf 15101272273)) (lf 3490127)) (node (node (lf 98966248267908) (lf 8265069182209072152622) (lf 98966248267908) (lf 98966248267908)) (node (lf 56630687948871) (lf 140752723230734) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 7969876246530466807864) (lf 1941707) (lf 1941707)) (lf 12483338270)) (node (node (lf 1315106069458231300) (lf 139650460008502) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8707854109071898083468) (lf 140752723574840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445818464106941382832) (lf 963883579015348302)) (node (node (lf 8707655931444491223180) (lf 7896134317226884448332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134423) (lf 1153022669206519822) (lf 14430134423) (lf 14430134423)) (lf 141304359002353) (lf 12483723294)))) (node (node (node (node (lf 1335443) (lf 963882476215304222) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 8486529206778466173004) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159866687640) (lf 1153018271562596372) (lf 123159866687640) (lf 123159866687640)) (lf 3260687)) (node (node (lf 25840603750411) (lf 123156845822036) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228309039) (lf 8855473106447699329120) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 140749837697080) (lf 1859747) (lf 1859747)) (lf 3440993)) (node (node (lf 12416393367) (lf 123157786034272) (lf 12416393367) (lf 12416393367)) (node (lf 7047159881) (lf 1022435872735952918) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 1153042465382170712) (lf 16980484301) (lf 16980484301)) (lf 16912842885)) (node (node (lf 1035920284480454790) (lf 125352379449398) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192781) (lf 1152999579327774732) (lf 62128917192781) (lf 62128917192781)) (lf 16980549813) (lf 1035945571099918422))) (node (node (node (lf 581639) (lf 138553766739998) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 8855401038958056620110) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510321741) (lf 792721505414152214) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 10805715087) (lf 1080989266438127716) (lf 10805715087) (lf 10805715087)) (node (lf 516153) (lf 9372026979807314968678) (lf 516153) (lf 516153)) (node (lf 135805189808295) (lf 990906277968969808) (lf 135805189808295) (lf 135805189808295)) (lf 3408241)) (node (node (lf 6241345549) (lf 117659824472148) (lf 6241345549) (lf 6241345549)) (node (lf 13893198019) (lf 124809335013468) (lf 13893198019) (lf 13893198019)) (lf 16175194319) (lf 12483338294)) (node (node (lf 11879653541) (lf 1080976073238118476) (lf 11879653541) (lf 11879653541)) (node (lf 8855378520966094717072) (lf 1153022669072302092) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139654554501334) (lf 1080990363466727526))) (node (node (node (lf 1646725) (lf 123157383315552) (lf 1646725) (lf 1646725)) (node (lf 134702591025317) (lf 1035951066443415636) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843297) (lf 1153035863883120662) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 10403111059) (lf 102266258767918) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 1022424876948422668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388489) (lf 1153040263003439142) (lf 132506789388489) (lf 132506789388489)) (lf 3416479)) (node (node (lf 15033704600) (lf 125356406145124) (lf 15033704600) (lf 15033704600)) (node (lf 121509793849485) (lf 1022421580829409328) (lf 121509793849485) (lf 121509793849485)) (lf 141303419347177) (lf 16912957573)) (node (node (lf 12550758563) (lf 138553499009120) (lf 12550758563) (lf 12550758563)) (node (lf 102762974708232082422267924) (lf 828750301896310798) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14093884496544902529086) (lf 11543167006))) (node (node (node (lf 13624270987) (lf 125356809224292) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 1144046255204073556) (lf 8120639543) (lf 8120639543)) (node (lf 15101206689) (lf 1153042461221421082) (lf 15101206689) (lf 15101206689)) (lf 3260753)) (node (node (lf 47832447049751) (lf 1135024765519183918) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023060679) (lf 1022408384810631188) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 1153035866164822072) (lf 1958059) (lf 1958059)) (lf 117656804573214)) (node (node (lf 99517413531813) (lf 1080976068271767606) (lf 99517413531813) (lf 99517413531813)) (node (lf 12322920481182758551566) (lf 1022431477910601798) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023669) (lf 117656804573268)) (node (node (lf 1433647) (lf 1008918473160163404) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 8117504219226196017166) (lf 16577650839) (lf 16577650839)) (lf 141304291885296) (lf 16912908318))))))
set_option maxRecDepth 524288 in
private def p21332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c36846858da61a12330c6d30d55194e32986608d33194c34c466b8ca619aa32dc69b0d69192e34d864a8c831a6c320463d8d3618f231fc6dd0cb5002636d80088c331b6c31f44f18d7213c2027c619009d185e30b804e8c231844027435585b2143c2cd8355010e07ec0b984a69b27172c6c944a5892a1292253c495094d36ce24d8db29bc714546f14d67836e359a6b4c0451ad135960238d649af707546bd4d8d808636326bbc5351aed0b4602382d09abb06dc6ae42238102088a6a7c1bd1a9d03be01880ee833701140cd419d808a06720cfc045033d068602281a08613011c184430d808e0c32183c047060d0c1602383048617011c18541878066061a698c4471a6102560178094812300bc04842d5893a0b5207ac03101e903c601880f0815b010405644c9893613221e0c031078104260218108821b010c086410b8086042a055c0410155029e02080a6815301040544093805e024a04bc02f012d03ce01880f2820f010c08340f7806203da257c499095d131e24d84c6898b126c26244c38936130a260c49b098106160198184831300cc0c4418b8066062a173c03505cd0b9601a82e485d700d417542e9806a0ba2176c03505d912c624c84b0870b01041c24dd78a2e375a6c1c0451b05182615885e480ff0d041c940098c12002203ec0a700fa01fc2834ded8a0607840ef8593079b0f2c1e680249bd714bc25b438581860e1403f80a88bcb14cc2d685e49bd3127c281818903ed379e19a839706fd31a60958164982b305c5e5837b18292ece5d98c13028a32a2622cca317c20dec6524be397c631140a58c689bcb31c4626814b17d1378e29f83a50ae916d624b85330b6a064c25b4de1826e2c9a6efc47b02c537766208bdf029631926edcc1d177604dc6394dd98a7615c233ac6c50ce9375e0178033047e07440fb4dd589fe15d26e9c1a516b5374629e85f49b6714ec2614d37887634da370c6e10dc636ca356c6c50d59184e3658613009d373e10c819c8d8f1a4c315c6db0c5515f636f86c70af937361bd83e30eed372e06881029b930ee4036464d8da61932364c6d30d9215f2276c5b307ce13b425a4dc785ae0f726e2c4190c2b013c30a86968d2b1a54365867c8c771b2c31d4dc3825a01b26e0cdaf086e141c1e883cf03ae074c0124dbf819a058c03483c29b0b15246c24dbd8b72150c2fa427b8b6e09ea6cfcd9f0be91a2e369868a8cef1a9433b4dbb819e01b2358c6c50d6136e62c785069b6f35e42834db582be2d0a6d4cda912d536ce34e84688ce71b8c3394db18b5a14bc2ee4daf8a02163421b427b81fe09ea6d6c2f7096936ae0af8cca9b5314844324da7838a0a322f1c5370bc535fe1ca84cb0add34960b082991a4a095c6bf4da58a2618126d1c615009d058628281df03c205826d0c5150add367e2c582929b3b14a42ee46b78d6e13c26c4c3411b11366e07f80a102ad36460ea85211b220a4a6ccc1db0a0d365e2c5829a9b0f361c34545e38b96178a6cac06500d205726c9c5350bc536462c285d89b1f14fc6a546a38b621782305c60b0d45363606f810c9b1710bc2ec441f8a5216c42ee441b880e0fa2125c41b00d2107a123c24b00c6091a6c4c53f0a0d361e36986e686870d0c19f80248bbf172c2d6852f0bbd12e624b84b89b0b0acc2fa4d838936127c0ce4d29893216146948d41037a12ba6bfc259068e35fa6c0c083026235fe1a280249afb164c169c08305a6039c0124d7b8a4207d26bcc49d093e00926bbc5af0bb919c636286709aeb112428f85d68d7b349c35e4d738a46352a6b8c0ff07d935be2e585de9adb076c1164649893214746a5460d8c1a1922276c6b10d8a1a32100c4ed09de1554100837e9ad70f1c1f345dd8b961772322c6c50c8935a60cd8547033d359e022819b0a8e350230ac6bb0c293596166830684d700cc0db816b03110986130858504d5358e06581649ac301140dc82190335330606e80db0b250fce128829287df0fbc1f98592863f0c7c663831d19790c7e18f831b1981357e018812500d9353e25e83271a9d35760b58186871f06e40db81f485a30e3c16883048447088c148816d03c5356e190832306d9320e0d981af191607ac6414d4b83aa141a640c1d11a9506b60d381ad1901353e0228d4e9ab301140dd806c81df03640774d57826a0a446aac4350a0d354e047809103a2148c6a8c33b0a0d353e0cf802306110fd61fd83f50b253536094815a9a97151c1154d49808e0c9c0364d47811e024429181f49a8b03140ad408f805e023a69fc0451a7d35060db8d409a8704a40b14d41808a05ac0cf4d3f833e003c03646638db6198a69ec5190b3a174a420c5cb0b620abc2f243c181ae03d21ddc3bb00ca0f02307c60f108134ee0c181f69a7309441344d37880e118a256c499095934d627c85d89a670cec21b4d318a3e0cec2ec8abb8b0610da32bc60d0cad183e3078aba9a5b349c34e4d2b81fe054a4b1c42b0531183e55f8d2b157a2afc2d285cb0bc2258c2cf860f0a42231a307c6e10c1e1a7455e85d9087234b2697c285193d34b6233841114e534ae15789a48cf70cb4274461d8c3a1b6c33d42878822171a142c28700ce0a12694c257033d349e37186e09a4b10dc2c8829882c310dc1e783d10049057e0af806102c1138e19a82f706f91386270806b09c5) (ReplayFast.packedGroup 6 0x391c2974e4b82e61292181c5450b7a0c0c2604e49866613aa723c2af0969391615885e08bc70ac42f14e438b3e174a720c1d103f138fe0e8822c9c7b074428344a785b2129a71dc18304d124c649883971271183613f85c689e3028419a82110c1a13c268ac5a11a2938e624d8e378b7a164a71ac5a1095938ce03980249c6314d44204e2f81fe38b620583e89c57102c1ee4e298b6e16ac5494e2781fe0bdc1f64e2584a20a62711c183095d388612882949c3f078414b4e1d8d36171a70dc10d1b1a038414a4e1980d6019c2124de7814214e46f3441b878e106a70bc50503f138560318db780ce05726bec57f0b0a17d427f829298c715240ed8d9e935f04cc09882911b6d26b62f685e91afa352a4d5c1290515269630586d6932f01841e2498f84a209924c4c11d020d25fe1e38c62900f060c28e84b08ce70184212452f931219cc297847908e61204226898f100e26ac20589150b3e33142208e0d12fd201e297867308a217fa339c8070a5e19cc303498382be3262403c997100e10f44c44807931226944d789ad132e201c1548e131306263a709c5af080e38462f08d2d08cd260e4d788070552115c4c18d930dd6182c234839712fe383e2238e0d8a3e17624d2c9970a5e116c2f385eb08b2260c4d5898f081e119c34f868b0d3626242d48599078e170c1f384cb05de0bdc26089a49c1707541494e0984a2164a702c1db0575351e0ea83f298fb01dc047469d8b4a31f2337c17903e914be337844f0a5e19bc34e857f0a8a265c4d6859d135626244ce841108b626bc2d28457131e092c21e86811a8e347a34ec66f089e1a7263ec2a90bc11b6e20784668d3b265c33788071312115c22d898f135e16bc1e38407049626b46a9897f0876347c21586db18fa1a7c34e868b1a4e0fa40a685e09b0f361c1f4468782be32b2340c2d90a1e166c1e383dd0d0e1a04356867f09460f9c471c4cb05de1302337c66f135a19ce2cf89148cdf19bc4d684450ba919be4c18e05135e14d44d5852f100e265c22e85bd135a354c4bf83970ce619bc4ce46738b4a1774375860b0a3217444c48439082211b2337c9890a1e0e5c19a843b0b360b641a9866f0cda198433984a31bce0df426580a105de238c2a384c09c0b26ac228899708b2263c207824b1c07057c6644df1859a0c126f4c60b08cd372e28784070b360f1c21d82d907ba0d4c33886869b5b11246e54d13837a13aa052c1dd014a08b2371c08b0ca6013a297c52f089e14bc37180691be2042c4c789ad134a260c2988451135e36c437486e70d621a6c6f44c6388160f9a297c6e300d237c4085898f135a26944cb8d1308b626bc2978db10dd21b9c37586b10d36182c6d68c629a4314642ce85d09a27265c6f8898f135a1b8c4d2898305ee26ac207824b0e8a38146898e031a4137c62268df09c0f0e5c16c8d0a8d131a243664e0580d601a40328d490666344a65dccc919760f8c62742e38a360b8c2564e03864237ae28c8dea9c0301ec0534def83820a2a6e7c12d08491b8e371827d134a37bc4d585a708a226bc6d886e70d3637fc4ce8dcf135937fe2cb84cf0b8937f609280f29bf7076c1494c6b98d60f8c6374df980f602b26fbccc101e537ce2678c838a1e320a68ac18304c51b8e6f7844f1bde1b8c03389a5130626ac274844d131e0c2c17b8cfd1a2a17046f94df5836a06a435b4def9be237d422d89af132e26946f789aa9beb263c4cb89ab081e26944c1830b05ee092c6894df3997604ac6894df1934a26ac22c8997135e37be4c48db10dd6182c373869b0b4e10442cc85c3099e26744d685190b3a174421c84669bd7167425646e38dc6269424b844d08a2113c4c789af13060c2c2978db105ee1ba467e86b10d7626ac2e084211a2537a66318dcf8b3a146422285d098c726ac4d2899d09c2165c2678c629b97147c2e84d9b80f602a2371c997134a1b8c6cd898f1356108c2078d2108b626bc6d886eb0c1626b46d6c59d0a321b6c2e84d21935626944ce84e1099e34826cdc4570dc726946cd89af0b5a36c4373869b135a26ac4cb89a51312109420885990b86132c267899d0b3a146425684af1aca35043714d9b9306265c4d28459131e0c2c17b89ab0846103c68944e3872e138a6a9c51f0ba51396066815c838f071c2724d47888e25fa694c0df020d337e2cc84110b85320e16c84a298c716cc16e85c307c6318a04dc09b00111b8e66f84b31a251b7e16683088013002430846dd8816170a36dc43913121b4e20384668da30a846cd42018a72080203ec04100f91b2e24c8de889db125c27646c5805e354a361c02f1a8d1aee2d98dac8d7306d464144e38a62138a304c5cb0c111ade24b8dea8bcb172c2f246af8076372a354c0451b9d1a8e0228d28896b172c35144a3892a128a16ec497096905d6015817485b700b416e408b805a0b6a013c0270115041601d8104820700ec081410180760402075c02901d5028e01c80a2832f00f40cb4199807a06620cac03d03290b7e01682de82ef00ac0bb42fb807e0bea17cc03f05f10bf601f82fc8bc3172c2f044b7892e12da341c6df0d051a9636f86a88d131b8c357467f8dc61a2232ec6bb0cb9187e35d861e8ccf1aec33f46598d76199a312c6cb0c4918de32c86368d1f1a9434746358d4a18d235ac6c50d6d1aae36286c28d37)) (q (ReplayFast.packedGroup 6 0x127c2c08afb02862b546dc8ed584d20a125a7c39107e206cc18f8b3d16822bec59d8b31165e2bb408b80290176153c01e8ed4836706cc5b481a716b506ce0d981ab169d0fc619283f0960b2c141f18af89df3018c030828c9def01a4035828c86ef142c1bb46cb80b21b2a77ac12301ed3bce24c849b14f629b653684cd14e9280e5038a03099e2802363c1030d8e105a4afc96512be13344b34ef181b203d2777c4a112bd3b3624c849b1d9a1b2c0b2806900ce139c5ba8eed84fe2442775c3291dad3ba624c849b0392139c034828c8f27126424f87929dcf00640484ee589422cda529c11f1dc5294624c849b14a6133c5284ee38b0e163424d849d08060e1c1834b7797362e542e08b769dc3126c24f819e9dbf17bc3024ecf967e3b3c59e4edd96fa0f645ca4edb966e0f6459e4ed9848615d276bc499093a0ba232dc65b0c2d0fc624d849d07e20c2276ac20504713b4e031806702ca2d0a768c27316213b3e2308b3a8e7314042c6843700621ce2766c05900b605926a7c12501ed3016027865305bd300624c849b14e229fc2668a7897fb126424e8bfb86560ba25a3cb4709422dba107c0c9041d2fc6096806d038a07040fb4bed81920ef23c9c1c103111e1e11f85708e73036403a8d788d97018c06580c50d9519762ce85d88c2b14a42d28d6e8c1f1684307428980760a245ea451d8c2a105a25fc51d0959100616682e8851300fc5fe83fd05110fe632e8696851300f45f8803f17fa353c602840118020a24034806b064204245fd80d7179a0f643c985c105162fda144c401180200fc5fe803d17e2353c602810d07f2008406b8bcd051216841748bfb07b21e4c3c385c109422fdc12f8bec851300f45f8828917ee170439c4401807e2ff4090832508410fe65f5811d007a2fc401f8bfd15ee0fe425f80e3020d0fe601e8bf1007e2ff457b89890042007c070819f07f201ac18443f987f210042c94ecb8376067a764c0d702360422763c0c7011d3b1612b81df052523b61cf839d11d93b0e29181fa9a5b165c6964ec1818e033c1b84ebf818a0dca310c4110b4a18842334ebd817e380275dc5650aba141a75cc0cb18d1387615184b504fe387437345798a26390a2bbc57909e615da35dc515076215ba24bc4970d7516462c884270866058414d4d7185de35c275bc11f02153ad62198d249d6713542e14eb180ea0a5a757c5f70ba53ab60df82448d130aec14942dd8b861a2416e4eab8b8a3aa634d86c09d4f16f42604ea589aa154a751c4db0a7615ba750ce4d1add3a7e19682ec9d3b14a42d285dc9ce7072414543778a52169426a83771add34ae1578d2a8cd719ac37446bf84a234e4131812501e11a9635286be9c9739cc3734e2389aa129436785c49a5b135425146cf8d4a1b3a54fc6ad1c951af66938d6e8cd71aac2a946219a5a1772307c51d1c450dde35e8550839f183c54f40e381c603842c9400780e602f404780911cf6029c19b854b039d0006003800106f6028c17c866b0c410dbe74c861081d70344075436b86ee13dc1b7435f86d60d7c2834e9b84ae077c14c465f824603c231ec63d0cbd065e25981968513047c0dd82888c8712cc0cb82fd0cd6190a74cc619032a07fc0534e978b4212c2317c66b0c5d03a607483d904ce250a325c48b02bd08e630b864b04713a560338422841f0d8c1e2420b864e0c2a0e7c5231c7907360628c6880130c742a7820b041e07340e780b500113a4e27b850503e93a462908e8f8b3e1762746c35b06ca141a745c33b06e503960728592895312a40c44e89836e066a743c4ab09d53a1606c80f09d0712f42744e8180ea024273fc27302ce066273ec2cd05c939ee03980bd015139e60df81889cef07040c34e758196350a341c3dd0d061b3a739c69b0b8939c62d585a9132501c603880a29cdf04941344b8197022d5c2598b929cdb01a4035828a9cd3018c7344e6b92da16644a44e6980c20a2a733c06905151b7e19086de9ccb16b42ef8dff1c9b1a6c373417582ce05d26dcc1eb030d23ee2e6859d0cf30ba41b64465885210ac23284390cf211cc47d85cf088e36e473189569b7339947318e4d0dd6182c2348e6708ba36e415d8e689b73076c2a58db9053139a614b81d510c5399e22b89309ccb25a4731c2511cbb0a6470282948cf323ec215867910c639460ea89391ca538a609380f69b2f075414b49398b0a0a6247dc46511f6113472e868f1c5214ba47dc465154e397430584391ca229f2479c0c5012d18c608e810a88cb18c422284470856116c22c815f0a5e0a8423285ef052e386c63381e103b6310c05686d182962f82232c52f02be10e433c8a930776255c6cb8465127119e62cf82510ba613e414c44658b6e03fc1508465140a23ec6f386d10c6e19e2232c40708361a4434586370d3e055c23280a1072e23ca6cbce63198518c62288607154e10ac297845908b6292454a8d9701fe16dc318868b083629f2731ca3f1cc30e5c5094e5f9b1a310a72ec6eb1c9a2b226cbc52f0da2241c15981db1b2e3612714ce2914fa2a545638e5b878e38ba72cc295052e162c27f85f49caf143c2534e5583b60a6a631c5a50bc12a4e1598c6294ab395452a841115253956207840714f5271606f8108937f27141cb89be9ca339445634e538a42174a728c41108cd393e03080f09c9b) (q (ReplayFast.packedGroup 6 0x1f21a9c33506a53c761918306845f048c0ad4227845e13fc113465d8a32197278bc3f30b3e34d2695cd2b0c6e1bb44204f139e260db20aacf1702a93c6e05f8d9a9e33391c6958f178c6a1baa06ec12301e23a1406e84369e2b03140ebc075011d023604681d701093c4e291808f06d53c4629d84c089db0bdc26784ec9e1f144425746438b822542073c0a9014e0de40ff864281cb039c0724f0d83d2141a782c06700c6056a781ce8d01213bce23f815c9ddf0e4473d4ee188ea057a52bc0c914ad3b6623d815e83fb12140ae41f383e613e40fe4105820a18bc17d4ecd8956139a743c019011d0fe61fc84169d0712f40cf4e79825a0a2a6e9c32d05d112fe0c284bf031136de1b3809096f7031404842cd859a0c841724b7980e602f4048470b8e1a1c2c03646c380ea1b0a4b2c0d912c92dbe005801100d92da666080f0969700fc16586e2963707242734b0380ee01e42834aff89560b9a547c5171db1199605e808e8c7f00bc062806c84430c4416582f9011618fc3324217842e0884283410387c6040a53ac06700d23a0a534c32d1d0d28ae23a815c833319040cc4a27804606224b2c12701e1257e22e8341086d245e1c88d9a91bf07d40fd80c701211b2e1f18b228d7301ec6bc46a98a9e2cea328c19d162104062688a6881a3044406881008907126c2418ef305b228ac31ec4cd144d120e26a84cf144a0b6453942db9e06374c5a5420f817a01cc0534177806600bc0fd4119841e14842c085d3023217642418f050a06163c0bb830f04ca0c940fd80c718d2111c16d43258932127c73c430f824e10920bbc4990a4216042ec8119041e174c281858f093e0194034806b02ee0c3c0fc81f50122062400c831f81e20992187c06b00d201942418499093e365416d8db91e022b5407880d9027a2c9a16dc5030b1e16040fd82631d0238a4783417782320cbc1928333061e01ac24e84990a4216042ec8bfb0ba6120c10785010b1e127c1a48371063e09940c48d95166e2ce459682cb16821ae425081770c7a0b6a18fc49d093214842c085d902322fec280832f06e2174c241833300d601a4032820f09f6163c24f8e2904c636e42b988df09f6140c24d849f1dbe067c114831f02ca2cd45988b3b165e09bc2a7852e8233083c29085810bb2161c2c684990936127c24e81190ca20ba4032806900d60cb419086cb0d520bac224836702ca2ccc59e8b41165e2ce478085c10966067453a8aa10806101c54746cb893a126408c82eb093a126429085810bb20464174806900ca083c22486cb11bf059459946cb8a4216042ec81190932127417582e90892019403486ca91bb126424e8eda8d97059415f8b348ca3140c24c849d1db607e218fc58f0a060a4c5b48b7916b6080c13788de833b046c06b80f08233083c29085810ba61764782819d0c962cf459b858f0932127c2c0802d062e0c7c131826502fe00cc6dc81190916032c141c12302c9046624d849909c2127c5998b4115aa04640da85c1027a2c9c06c80f100a6046c6bc8b1100f600ec57680b11b4619441418273033e2cba18fc8dd09160c7c3658db6863f237477a85030932127c0c481fb018e3b8418f48dd893612642708b3311ba2d0218fc49b0932138418f88dd16822c34245816507b204744b2894691bb126424d85c112bd0c7e24c8916833b3c1410785210b02174c2c784990936127c2fe8569048215b4121823f033a0c7c0b2811d024609940c488dd16e62dbc48bcb0316ea0f645a3894291bb163c2c08265093223745a48b9316f62d5c58f84a104e6244a46ec96511ba245c5a98273163525962e08ecd08222d6c59188f584e6243a46ec49b128e245c4b288dd07b2064c57f431f893e126c0ce850109322ccc59e8b3716822cec18f8b2f023200b40da85c1007a3bbc6dc8ad506e202e41a68da3144e23d4328819305053bbe2c784990b022cb41318eee9e0b083c29085810ba6176428181f91e0a3bf4785c48b1e13048c06281649e0b148428181f5041e16042e985d90b1e126424f82650312018c033847302ca3bf659982c51661083e1078e67893612640e48e6709cd295e1b18090841f148428185810bb2174c52b8efd041e3c142b68363019207d4740879304ba3c1e593813915f53c1629085030b0217642e98a571dfa083c27d858f0ae607140f58e6f850a39bc1454f03835e06ac5a24efd8a42140c0fd85810bb2174c52b879304ba3c0252bc1290916059406580c503f1083e29085810bb2140c1078efd03ea07ec0e28a57024a0a2a76dc36705d5295e2c78499093a16041348ef7051a04b408f8edb06ce0b9a528ca5114ad3b6e2c685810b0e100c2c7826915f62ce45888edb167a0f8c49f4efd8a4216042e985d90f26097477e84871e020d8c1dd845b0c093bf63c9825d1dfa07ac780cafb1dff050c56a4efd8382083c29085810ba6126c24f8efd033e126c5a08b3b16722cbc59884b30a9e073c2f782c116693bf6290858117e3174c23985d8871f00440288090841f14842c085d30bb2140c107838f17e207d477dc25d0f252fc629085810bb2174c107838f169f0494529c1c50515083e02385030936127424383230612083c0fd81f9006607040678bf114a601b21c7c49b093a0e3c7368306871f1484281849b093e2d3c1c7819e969f2d3c0e2858f0932) (ReplayFast.packedGroup 6 0x1fbe15482a70fdd36662a08d989e9315047a44fb79f6e3f0e22c824b1dda0a144a5840b13053f062a48d989f7704cc0988d789f6f3edc22c8fbd0c0e3eea7dec4470a3e3a3a7dbc5151f6e3ef422385d69f7f03fc0af8c4b1d6e32627decfb708b23eee1258a870816380a7dcc59f1aa53ede0af85f70a7a11641258a8708162cf44ef8d7311713ed62158b3e9f67136c2b941dd879e0f440ee85069ef314541d28f788d071664341860c9f630e9419b83709f5f0ca41764fad846a21427d5c14317553e967d2846c9f530acc6fd4fa78a86130271ec521023238f27d2c6ab0d41155611a852d0aa912c601a803309613e8e15082c69ebb0acc7ae460d8b5618326e7cef71b9d38b61e38e2c9f4312746e94f9f876214547cec4431d153e3e7c783dc9f37150415d4f998cca0e4a7cbc58109320c7a7cacb0301293e4e16684ac9f2304dc5dc4f8f89960b5c2564f8d8576351a1e9c5c307a634b27c5c045008e1322293c27f1ecd12de29384d10b4e12da7c4c9e30c1e248a71fc4d10b4e1712660c0611dcd27c666080f483bb07740ec802486a70e641a9408388a2020c71f89f085c7168417149f193ea17f44f846dd8b321b727b3c5991ecd38ae1e38e2a9f0f0b646964f85803203c27b2c33b08fa0db236ec5a90db938fe7c28451010622226b3c1d11eca38fc6b381f49f0b020c228854d0bfe111474889269cab150c2dc84c2984f072c35a4c239caa308c6134f83806600bc0f94e978b320b647ab86cf1a590cb674b832d095d3e0600e8021026938b62d48e2c9eff201c307832d865a0b927bcc33706e53a962858ea49c77168471d4e6b858232a2352c2d90d491f6e72089b28107020c2fd85fd12de39ac0ed82510532020c2fd85fd0fb639aa6a8c5151aa11f6e2a087dd0fb63d7446a8f590a2e3de2735c0830bf617f4735896e9efb16f46d94f7b80ce01841224f799a8e07543ee87db1eef3dbc0bc8d81135d3dc654d8ac5078e102c2764e6b9cd63dc27bace6904893dc60418d470bf617f446a4f63838a0912735c0830bf60aea041c4510105395661383d707b633da612c845046a1fc2611cc2307aa3092711c1251d09341609c8c6498530754712491992d609fc48c4bf183b60a5a4c2c4d51581258613f899286d30d741b485068a130acc72a40838a1217fc04184451d2225a2041c0830d83111474845c98a16388a041cf7117e211147788f63050a39ac08c852103aa19742ec89610b0a142c149896d09aa1724119821f1a96020c4c288df066e24f429585530d821a6c7ab891a930b13542858173094a1984356844f0d821b542a98f570a5626122e4c1d50a42197408c8d7b03f205cc13580071902138468284a518521ab41eb86d50b912fc60ea8521053216145f84f73960602427b8c44503aa14842ec85850d113dbe46f807503f51a9628584d51a5a1a942a945098a1223527b6c0c7012d3dae15d829a919f13cc27e836c8a133dac22288690b3e34e42ec8509118a233c469889b0b36135416c84a30d5a1b547b64d3584a2167c69a82989edb231446788d31eae21da7b5cf6111a90b3e16782e49ed30194034815a9ecf16a420585c69ec73d8c4b64d018192075a67cc0cb02b52ac62688ab0984f340461383d919f13d960fc8b79044d3d8e13f891a9c7f07e45bc8e3e9ec3111432e4e779cee0a9415088e49cef1fcc14f880c89731ac425c4e0d80ea025269cc4491c192a7e26a85970a1619ac30a82330dd22a7c0fa431f84a20c7c06c8d391cee099218fc2510d7e061c03381c1063d3d7e28b85748cdf191432741d383a619ba7aec1db07e53d6e11a866a82373adc085811b04c93d6619d8515135d3d5e26a8e418b5639026b9c33b1ae53d56019805d0062016c14582609ea739bc131478b89361e2c6bc4f518cd616941628f4a9e9f145c7a6c1d503e93d2e26a8e4b0c2919ae294850b0c2a135433545b5899e16d27a4c1d10a2e141a758c3270609363e28b83411b1d055629b80a102aa35ba755ceab0aa5372604a80771d610ede1db8dc889e313342da410189aa040218bc53909e1022e18b808a96970c445a54e1d8b4a387247dc51f11f538be2db8e2e9e8f01847424001816a000275ac4271d69396e2db8e5a804f02dc01341038226040a766c48102bd065e0d581969bff169c6ff4e8383863b32254c1c30951023619e808c94d3070c5344aff865a2bfa0d2c1bd1d0505d60d281749a5b142c69644978a62125a751c5111d4536e60df8db89beb16b46fa46b78b5a1ada357c1110d5d199603986649e8b048c742428980720a22200c3210801201e2d088069be30c846f84d6782d6359a6b2c3211ac935760198d5c9e87136c3024f2584aa3c92720c27f0b89137e11f8e4085c7137c1714f41859a130279fc27f130d3cf60508539056235bc37486450cea084427783829b8707146e143f988c20fe2308c31b0176184279dc0c9012d3ce6191838706153b361968ecc9e6f16f42634e358076044c3094185830a38d40c34f3581860e346cd4f338a960e4a798c5170ae53cbe06381d68c3b18741d04f2d81920d8c7404f2b89e613fc0fa4f2987de092a793c0830102141a792c2530049008e01181869d1305ac7444f23871a030c1de4f218a7e0cdc28a85069e3f04c401243f9862a0f541a5808b87f2022a10bc2170182)))) (q (q (ReplayFast.packedGroup 6 0x101c223815f087a33124e1c45913a6272c22889d9080e27a412589c3137a111c21e8d1e938711644e989cb08a2276422d89c313ce16a41e389e9087634dc19a83970d3e372c75989e29f6301ec09a4d37872e34da6cec5af1b3937ae2cc86850d360f7471f85c305ae37ac4f14dc38ae615dc289860082db06e40b6821303350e0e33a838286570cac01a80410182370a7d6cceb183e0f646724fa7996a33241ec8c1c9f3311b44a44eed8a2a15cc2b88de9876218024b4cbb1028a304249ec08302f524d621e8de8924f11340bd446d88da25ba36bc0830c0111b649a83491dda249c43481191f3205ec208860d0dae182c2368397073e24f46c789689f33148404184450bad3e5e19b83a506d924d67cb89351f3205ec208860d1bd337a436b4f99810635d27cbc439087a05ec04185d71aea148444d4f93812a38340f082989eb7006403080f291bf075408c85131af6237c0fd855b16053cae15d83f29aff0e9429f8da088c7103c2318d7f0b8521b628a8f2a894f126443643138b36129a153c2a71eb5000618980009cef144473b4e578b36395a7c7c5151f61320e2cd8c829eff123c75c40098a5a00221b7c03d06dd03a613e80e881cf06ac0734f438996133c2608ac48d9f133c3678dfe9e83133c5594f378b723e9a795c3b10ae93bb622089348a33110450b44b18a3212c2754c061077919ce03286728cef142c26a8e3f1d5214ae295839d0aa1191e33b86469d6714642ce84110b321a1434d8eb29bd7132c6f54eb39f1e337a71bc45102f51b3e3678e369d4f296407f88328c1b1664208860c8f0f145c2a08786850f16ac537827f0b320a1a74fc8990876228a73bc53b1f650dde30a86e70d360ddc2308e3e8d8f044c3634e5b8b3e1752721c39f087e11a271fc5971d6524a61cf89288c4314d431048e78a76239a71bc5970a1e12926f9c5211c8529860bd8a6084ef09fc13b4d6783a2150411f822899e715041154cd589a2125a613c41102f52dee0e8822a83db22bc4f087ea83cb07940f68506954704f45dd46118aa6154430885c2898b14ec26249e1855e12d24ebc1d504891fbe19b87ee93a310d44d749738a9638f2488c49b122125762a38ea692af0a7421c8d33025e05524aac53b0b7a136c26049538b323f12070c0e10219252e28b85708d8b14ec36244b59cb61a2c25a49378a760d5235fc25104d2036435f430186020b52473c51109b6239a497c425080524461e48e3691cf3e4c26248e381c6043225cc4b90d191b1628886c491b70cc41de48bb86823d22459c5991be521b624d84e11735201603a8b7a8fdf14fc1d28f9908020db2399cf2702690f4e26a84950b4a172c2cc86e90dce1ab434d83d30d911b1626d85708d6f133c36e46a389fe07e2307c51109590b8617082d48bbf14d42ee45d3899e1ada217c51703f10d562d4840b078e1a2c34d83e711c61b720bdc42f0c1e0a14776817b06aa1814551894a86ab10bc77682850c1e22cc2e985df023214841aa82bb02be325c3f78e7686ab363c0ea8d990a8208fc1a38f4f03f239ec362822b0192350413585751e863cc20bdc8b30c1e10bc402892f122205ec30289571a7a3a5c4a9417b900a10bc497860f1166174c2ef844112ba244415185a50b961ccc7768285023214842cc8d8f126e14d419a8d6f0dd21b9c1aa869b12a639042ce8d3d0996309c256817b059a1a8c46d8e891e6e25540c982bb19a91a8e0ea81771b3236043518e5c8d0721b4497460f885e3f0a2e9c91f085f177c459859f0a42046474885d30c1e351c614842d085e38242f48fcd0c09183e45985df1d2210e4402860f137625cc4e883c7081633cc341460f92e611644f082a304fe16ac2ef88b3100a26ec2cf85210ba618142cc815f056e22ec4738c970a6e39a46b7860f0dd21bb44eb86ad0cae0b6428784a7058e32840b982331e5621f245dc23f1acd183e3078f7f030615a400e809103e522ce402815f08963e5c459824b150e22d62058cc49167112c0af8459114f1804665487d9d3e0bb4194857290db255c1cc893680f302547068079086d217e2dd859290a30adc65647e38a2617dc2e845df8b321f8c45388b90fc621f442f859f0ce209442cc83c91e82057c72e85870b7a04c421786bf1a8221b445d88b3054609fc2ef86e70d3637fc71f88b1116a14646cc82bb10a2064c64448a790da229c7e388ba8fc722e443e885f1f5a092c3f14fad879216ec7a047e390da229c13f840b1f7e1f8a7a0c2510b3e3d042c94f97888228727a0c49f0a063e5c14c4da5806600c41344c278a4235ec2b484ae8d4709642c581d5047e36642a081f906863d0473d86a3045519c62ea8da50bb10d5633886ad092a143c61383549e83136c7a084ac99e70b5c16c880713ad30867d688b492b703146a148058b323edc40282851dda256c28f833b088e3f2c7e489111a62175c2ec82a31de218142c08d99057633cc61083d71c3912d637384b49f97201448f4fc9900a3edc4ae495b900a256a551c3e10816092c68148059f7a3f247e58805067616947db85991eaa1ec44cc88b904fe148c6a38c29135e149415d8d6f0a82151c3738aa715461a6c71f480585460aa44024fcd9b320aea7e5cfb71f7a2ab27e4cfbd13bd3f1e2058e1c83bb36bc0ee84369f330e947cc8f789f8b135469683d50b85) (q (ReplayFast.packedGroup 6 0x167c28786e900120d4c1bb817b050e167c2ca85370d561ab425c850b09aa274c2a984a504fa08cc0f6817304c207cc61481d507b9143e373869b120e135436e844d11fd13b62cf800906a60ddc0bd85a5050e15fc227844d138e275429a85df08160f1c27686e7126e27a21efc37708820a1c00483770a1e0d4c0bd859f09720f7c40b8975089a27844ea450f90ea3a7226bc44d142d12e6422852f13c20fa62268a9487bf00241a9837702f6176c004859f0b0a16047aa8e5d07d20aec14885411aa21dcc1ef889887d3351c0f643df8a2e12da1eecf470d850dde2cf883306ee1b9c326869b1316167c41982a900120d4c53285a5050e16542bf8f5704fe390453e8dff099629dc6d9818d04f2113475343778d3a00221a9c3df0b3e0fa400482870b4a0d4c25c88fd05620ddc53e83dd08be176c2c185810c021a1c21f88a31412363c4ab8a3889730fa41ef83530b3e262c2cf8009050e1694154837714fa15042f086ed0cae1b9c34d85db08be18042ca827f1c823e8c26582330f0e3bb474f43e987be0d4c004845f0b4a176c14385a10b3e165425c81ff0552178437386eb0dda1a6c3058657131611a413f8e411eae0e546ff8fa30996248c1f482331b8512e61ee83df0b3e12e461488a28973167c004835307be23f415885e30dd6182c36d8a590b4a04bc0aa84571471128e2d28e9d1c9a38fa1eec35300120f7472386e70d3618342cf89ce87d30fa44828541039d0fa629d8547120d0f7e00485a508220d4c21e89c287bb167c4ba43538012167c2ca83531c3a104441943538b3e202a18bc475086d08060ea85171ede30a2004c59f00122b2c228859f06a60c5c484820100122b2c5408aa907ba2a5c4d885b701fe106c348863702ae02844a943dd8b3e002422c8aca86a7167c42343178b3e27cc2cf800915960bce2c28fa88403167c42382a1136100262cf82f31212002415689b080130a1c2cf835305e6080400483dd152e211c48483170d4e349c2f14317908e28bc28789090a6e172c54084951906132c22b8a4b066a0c5c35a818d0dd23df42f28ac087bb167c423828706a628bc2878a8105b20bcc48485370402172c24a85950b5e391437486e70d6a1a1419a8a4b07ba113c55443dd88760c4a1a9c59f13e62a0400485a10b0214541a98d8f0fde113c22b84391552384c54b43538b3e292c423859f13ca167c179890913e605540978c2911a10c4e1e3840707b90bce2cf89f30b3e08042e58287092a0bcc517850f108e0c4c2278a4b0a6a0cd435a86e913cd0c4e5178a810882176c300815f0896332a179c1db001215042c08d508403167c4f981cb0bb600242c282930402234411f82ba8403167c468859f13e616140e582990526176c3e887d50012160428b81d31b023d2415d415986261af435340d389720fb2004c0090b3e2a02004c59f00122aa453580d314960e7421e86e113c5034e2cf80091552186422b8a970b5e101c21e89c3108d002630c8a6b14da0a1c2cf858306a610e42a88ac1089a2a5c2d78d77078e1b9c3458441145e34cc4238a6f025e167c4238d770dce1a2c1e385af00120f5433683e880130bcc1778d770dd618d4373868b0d0a1ba435586750c8a1ab42ca8287092a16bc2e583c70d92167c3e987cf0a52142c2bf84a30996135c26084c702b2151c0c683df07d224240698111056202840048201042115462668db10dd21ac424b844d152d0d4e30c8a6b14da0a1c2cf844d152e35dc37486b106a6276456043538c3229ac536859f050e0d4c517844d152e35dc37586350dce1a2c37486ab078e16bc2c184431a6604bc423833b0a52142c2bf89eb05ae29cc1778a7b07d205642658551072a0db429188d094f719b44234a738c3235dc373868b0b5e167c537884693d718646bb86eb0c6a1b9c34586850dd21ab41e385af050e29ac285859f0b2a15fc1ee84a3099627ac0ac4a6f87da19b607f89b082b316bc26084c70a8e06344848f3d056202841f1815886a714a428582d906a619b469389e50bb929b6227859f149529ae2cf8ac693d735c44d849e79c6226c24f2c5b11361278e30c859f1b260a8c4d849d9899a125a30cc59f15021844563861908a2116c5548a4b073a116454b824b080e34646df8cc892a7116c525493588a2181a30cc59f1595184604186068b8715046a844d3864e070c27544b785223dda209c5151b3106562d381950472134c20985c2896b110c69942878b42167c55a8a6f096a05ec4d08a6f082224d41434195896e13440ca86190c2112d62d0859f107e16842cf8451157226841578ab514de12d42268a8c90eb1ba437386ad0d36254a0f6c875089a07b24e9c5a51c963a724e5ca6b14f6133c53949bd820229b2491ca7d1502135453748818bb6020a32dc4d1099a2ad226cc65b09b1204e4f488810a26204c4ec85fd137a17442cf8922937b204c4ec844513d1254e2d289529103279444089bd13d6204c4ec89e91396279c2d28e9d0dce11344e983c7081637aa440c81313b226f44f589cb089a279c4e985990b4a102c74e86e90dce1ab434d85c312a6132c7c488809027279c4e5843d137a27ac2d289cb0822204c4e1c2a91c2126f64f489cb08b2274c1e3845113b2101c4e185f713ca279c2d489e3137a10ec2338deb0d3d278e22889d913d2116412589d31396) (ReplayFast.packedGroup 6 0x128e0bd878088cf309c2e3446388c6014c02b842488c711340298057084110562a185b91f150fa665c837b197d0556158815487cf024404b851716050f4e46589ed07a6351c4b343df8a4217621e9c3d308be2b1c76f83de842309ec337821087a70f4c0ac43df9be6259a1eec52103aa24e42ec43d387a6111456343d3958e259c74888ca86ab029c7008e1e86130c8c184415982b22772181c49b0932139a17fc1c3030d095e12b81df053505660ac88b68427057c6214179837639ba0acc9590f5e1eb400482511852351c10981591436148c55481191be605e435f42dd9852094471d8e231a29056655487ad0f5e30a409981311af2084c552850d0692351c14e800903aa37cc2908e9102d23dbc21685250bda05cc0c18a631c122aac54e85a302b105e60bc89ad0c090a1e03a80248427145c16e82870f5e1eb410942dd8a7a2aac29d8aa10b5a14fc52285411206351c14e8c29025e055441d42879a8e30a43d787ad1eb1097e6138aab080e2a620f6c009006600c41334195801236920c6cd5d0992134c2614169801209446d2821281970e7c2868554801305a400482dd019606342bf845102f6097c065800905ba0634228817b0b3e0a1c22d8a47099e0bfa0b4c00905ba032c20582870b3e16542bf81ed02d20c0c0ca8843126e0d520cac0cb00120b742ca8287081607b42cf857f032a0d5634f8354832b0f1c1f0868b1c5e06521aac00905ba05ec10680ca86a703fc62542f397ce0dec65b416980120b740c68e370b2a0a1c00482dd0196102c1bc85a9031a167c2bf867702d2097e2a183550d3e083621e86d282d32af40f68a4881970f4c16e81690b3e032c30880cb0b3e002416e89d5132606342fd8c27049609fc10688af1e9e097c4c1420d8b3e264c00480cb031a0b742fd817b0c1a1b6432b827f04663e8c41c40cb8b3e00244ea8e7113261e8c3d282f303fe063414385a10b2a15fc13f83531afa2a5429e83dd0996133c5488f371b66100474483df041a06e41f38f7b048a294c0658c9e87cf063429e851713a230a21efc2330ae2145c45743dd8b3e063400482dd13aa264c13f82f30b2a0a1c7388353152a14f42c08e410daa1ab46418a171ae622ba1a9c50b09aa0d4a179c59f05e60f4c47f42f3831a167c179845913a90f4e22c818c85e70bcc0c643818a7a36821bbc4cf092d0d4e11a852d1d550c0e228818c85bb167c16e89ce83db16a417b853103d90b760c680090b3e11440af8a6508b2092c52c840f199217bc6a388a28427084c614418d831a05a42cf8a848587145c26f418d80120b74613817b0586167c14381691592142c0c6843d05fe2a6c22b8a4d0a560e747d242ff887a1b744d286d285bb167c0b4884b031a00242268a9b078e1b74366867f1c5e26ca161c59f02d200242ca8287031a0b0c5188c830d5a1b543ed42c3858605a42cf88d503aa27d2161c5811e4205a4004859f1aa2149429d854105ba05ec56282c312150b760b48009050e167c2268f7114990b0e0b4859f0012169c0c6828719be1b5435885b513650abe19d844306d9084e25b8d46841b33942508cce839716a44bf418d801205a42cf8a8506a605ec21e859f06a6180400481690b3e2a141a98c27050e135456484cf158a14ec265857f031a29341818d7f15360f4c518418d801205a42cf8a8506a6309c0bd85a10afe0a1c161840105de135456484cb099e2b146d9853b055e0bfc0c6856f0a2a381c518418d82d2167c2c0818d05ba15c20c6c39506f2063411980cf077a35440e582131216212c29c80a10702191c10642af85de15fc29d81690b3e2a1400482870b2a2a6c2d483c707ce0f74345867f055e1a7c366851508c50d4e0b4859f150a020c1bb835287bb102c1e9c5a90d010dde14381690b3e002426a8ac9076228c42d0857f058610045428441050e05a42cf8a85076228c416c84711a190d4e1438009099e135426581690b3e2b24562853b0ade0b7628b88d48587133c26a8ac9158a14ec7a142af8012167c504857f02d228c42a182c3184e05ec15784670d3e0d5422c8a168587114451842af82d2167c5188a09001210f471b4237855e2382100c2d90b4a14a426a8d2d0d4a1a9c3568d270daa35bc16185c483db133c16e4195935224dc4c9416980120d4c1bb817b050e167c2ca857f040206540b483df0dce07b42a3835507d21b9c34d8f57089a264a0b4c20100120d4c1bb817b050e167c0b4819593de128c20583dc82d3080400482870b3e16541ef86e703da1a6c0b484b91eae2af20b4c1ff07be1b9c34d86e90d561ac41bb8009050e167c2ca852f0e9a1d244d4850b0a52135425183d313a6174c6fa8553082a05a411b8194840308041efc0090b4a17842cf82a90546202a100c3df00120d4c1bb817b050e167c2ca86e90dce1ab4342869b0402135c276850f099e37fc36e89608a1f28a454885150762110c19d840b078e371c1b644ed85b222cc7158a9089af00241a9892706ed12e62678e40840313b4100800906a60ddc0bd844d0afe00241bb86e7126e167c4c942018afe00241bb86e7126e14ec34d835302f616842cf85950402390426584c10802135c28a84431eca1aea100c57f00120ddc37389370dd21ab41a9817b050e167c1a48e5702e6080422688ae87bb11344ea41ed80120d4c1bb817b050e))) (q (ReplayFast.packedGroup 6 0x2d0459d831d165a06bc015807b0c2e190405e8b33165e2d040d78499080206742e98e7f162102f65a0831d165a06bc597803d005601ec30b8641010e059c28181c51abe0c8459c81970f4607fc761824480f72ff459e81130ca100fe5a08b3b063a2bec01f8ad5017202f403d8115022e2ccc1958b3c80f71fcc596821b165e059c5a081af005600d46f0821b165e0304020807b0a1e2c441b782750d4e2cd205ec03f16821fcc27d8503093213d424d852b0ae607dc45f8243118d00fe57d8041006a02f4039803f0222184c588403f808200d403980bd15f62cec5a087f3165a06bc01f80bb1662083c10e81010c27143c593813b1b6e2cfa080cb35165a086c597816700e602f458882751d3218e40ba403f96f22d043f98b2d035e00ac59d831d007e368c34b86130cfa0d241b38bfd167e2bec18e849909362cf423083d70746040420c403f893200fc2008b3890032ccc5a085c110011fce5a087f316663bac24c849f17fa2cf42e08801064a36e411e8786900313ec27a852b0ae60f4a3f9cefb15f61fcc77f836716f11fce57d8147167d1436292850d16851f6e0e48d5e8a1b143426645318fb60b9a286caf70a1a14c23edc50109ea033475f47d5971a0dec5c2456b8a1a05720e3c499093615ac0e347af97220f8c59047a3893212741754749818a08ba292c4cd0a02163429287490f0e237421b4787964e04f456a47498a4a1d222a8cb9b0aa22e3a3a6c05302c91d267708dae8ddb11fc27246e189022e3a36cc04301be0a1a292c4cd1dd6149233bcafb167e051456a4525899a126c36c85251aca1b7c229815e8a4b19dc29286db9b2a3b5a292c48108ea3b5c02b8525050e037c59246778a0213ec04c83930b0e163407c8ed717fa365420184810cee2e1c5c7837b172a0f8c52146d9899a2ff404c84cd09f6140424c86d908020e4a36ccb3b167a1b6c26685870b1a126424d8d6516720dec36c828701be100c58883e3147628f43708b41099e2902370c4991f411b6636c8afb15aa05147da46d9899a036436c46db96762cf404c84fb0a02010c02386d516220e4c6e68b388db33b5c03480f08dab161c2c68043008e100a369c0411c651b361b1844a8d93049c19784228d7b3e1404746bb8ace138235cc3631e751ad609184e4847b010411e4309893612741844287893e12740178286843706e410d8d828d4f0874700469d825233e2323c477083913365be8ecd166d0c962c7858104ca0c92121c4cf099a0f4a0f6c1ed04861a7415088008aab0104022823084871a740f6829f0486191c0f642438d4e07b414e84fb0a06126c1218d41045218dc11f85ff0aa9090e121858f0b02098a354c2a110311a9e08c81ed053a140c2c7829311111a96066822e83db07b434ec9b3023221da2aac499093613842aa46918936127c0dc819e8d1311cc5a14687817e08ba246cb1102962bb211ec031093e127403d80d9004907b60f6896f023221a20f6c5810486163c1318499093e07b402a818702321f720f6c58f0a0612340f682990936160412182631a8213ec47589f5023218dc15b822883db163c28181ed0d1223aa0f6c2430b1e07b42c0826501b235e403d849b04c6350427d8503045618dc11e819d045e1a065998ed1165d123624d849f03fe068424682b50d022d42246c49b093e07fc0d0848d0d0e07fc12182bb16da09cc59a8b19023a33e2343c1ff0d0e1a4415d8b3516be3af41028af08d2307fc281858f1ed51a1e24d849f03fe068424646819026064c47545558aaa2e6a33bc499093a16046d682ea8ba7174c59c4243848639b476b45558aaa126424d83d31e822afa2e9cb2f09662d022d4c5d3173514360348ed6891b0aec5a842438486143473384fb09ea12342d486768cff2d241ec8afc8b5b2b7c57283d9159d16a612185a90c0204642d645a98486143433f85fd0dae16a233fc48d0486143473384fb09ea19de2b88a53024a18642d4c499093616a4538448d8a1a399c27d84f50cee123423b856e891b04b427d84f5091a294c2b94677825a0a2c03584248ba72d742598b868aa7123421242438aa614347338063038a2d042e98d4282ff13d4281817709f601b41218f3102fe07d22a9ce6713562d02286c49f0932154c0e08187023214343018db48a1b19dc2a9879304ba30042868b7d0c322c3c1ed846f173119de24f84990aa607040c381191cce17fc5cd45538cee15542a985ff1cce163c27a85810bb23b547118b2b168204f47858ae88cef154c3028553010629fa337cb9b16fa12845a6466d8b4e2d022a9ce6709322e6c5be8b4d0942154c559465784560aea2cfc59f16cd191e47282a10fe519165b7808e8b5b126424d85ad118918de24c849f0a6d186676e8b0e8c23378457d45ed86660c0a2f1c06500c60c0a2efc0831509174e27d84f50ae212442b9417f8066140c27a81f902fe032403645b5968a12845a945ad91a6133c46445a994f2133c54145a79dca2cb22d1c3911ac9167e58083d916c1155624d855309aa133456145538932126c5588ab68aa3153c5b54537837e061a298c0bf02b514ae5a086a916611496280849909ea1274194837305d5143e06f86b88a1b020c60044d789ae0562276c3310605137e27c84ff0ae1135e0bd8a6689a731cc09f8bba896f12dc60e44b982f6056225bc1451775) (q (ReplayFast.packedGroup 6 0x17dc04485f90f1a1e14275816509aa3272007c0af0566076c14b81db015e0acc05885e7016e01cc00740b780ba016c145805f0e961f4413f8083084a057c6138c988163152402d805900ba017c6de8d3f016208c2007c54900b2003c02e805f0bee022412784eb045a08a448b84c1033d02c602c800b08b602a2057c79b01171d443eb846d032a09443b140898b3a12c2039c1d10a4205da026c0450082141427e823080970aa4475404983ce31f2002c049000a057c588400580922c44002802705ae140427a847f163a02d45758b7906da122c59240498092013423f804a809b001402680af004e0b5c280858d09ea0db47408436809b012400280af0a02163402688f31d02046418b844a809b009c16b84f5055e012e0af8049800a012c0578499093e01340248b3b016a02ec5768b311b721a9c0804049800a02bc02681d702323cb459f804901b2051c57d404989360a1c0248057008a011c3e18aed0ba602cc0e38b30809b001401382d7093213d424f858100e602240248aed01662cc46dc81170cda013408c8f3b06c61762044c073000a14042c6801902e901ce00280af0a06163c59d80b501762bb4598821b0cca2cbc08c829900e62cd413a8974809b2c9c2468499107d0126017849f093a1b4a002c08b016e059c0cb80b9041e0c240028b63162a02dc5b383e3166202bc14180b701622bbc057802705ae2c042cf813701122ca411083791b35001605c8197041e0c240b3808b016202bc01382d70932126c08b80e9000a1a446a18b1115da2cf45a08b2f0ba62ce413a83e3166a2a2410e85a71c023bec308400581d2059c04580b1015e001410d8d4315d9001607480b9022e065c107830902ce0124026804b015e009c0d98d43167a2cbc2e98b3905960f8c17d81050cd200140cc41b381d2059c0578d43162103a605c8117032e083c1848167015e1a4407481b305b62cca0d9c691022e083c18481b30d6a0c3216dc49b167a2d042e985c1134d06ce0d9832481d31a4434080e91ac5083e2c3858d05b6100a074c691022e01a40918ee3064a0c24186831d004e163c24c8581163e2c8c57c8b17041e03a218ec31d06420c8c5ad827316e90c8e24c8a51041e03fc4174321804e126433f83d9184e2c3458284a115150c765b9827316ad0c36013849909360c8433f831d17020c345c943218b1e1604133890e863b009c1ec8c27160a264205cc19702ce022c05b80b1017202bc013858f0b022cec58e8af316ca2e2410d8b551a862dc4139816302462c1c192826707b2243a0cbc08b0172065c5c780b9167602dc7bf8b64861b12844cd4197815e059c6348196841f009c16b84a10b6a2d1c1398b12832f0cbc0b3808b016e02c40578aed16620e341e1856d1685059e045816708ee02e459d848f171d059e04580b90b0e16340cb840308a6059c3708b3a832f022c0cb820f063a0c84186847f16210c8623f8b3c863b009c16b850109ea0dd4244848716850c3622f80b70162012402680270932126c23f8aed16622ce408b821b05960f8c2e982fb14222a2433182d90d26105a107c197011602e401382d70a0213d41b88b3b163a2dfc5c483e308ea2e240138b8b06a20f544fe4197811602c405c849b093a0c24186839115e5022e568808b15c2083c56a80af004e0b5c28084f507e211d423f8ae506ea2b9c571834b07aa02d45668917103a065c56942db86463b8a107c08b15c2126c24e82db0612083c18642db81162b841f88ad5093612746ca83071dc6083e1c88ae3016a2b320cbc0af029a052c56e8acd032e0e4457180ab0176087456c408b841e009c1658ad115aa012416b831d159a0c8457180bb15b2086c56b832b05b6117c23a847b15ce16b4572834b07c6022a195cad1004e0b5c2c78581025204ac1928adb0b5a099c47a42db85b62b52190cad508fe057a18ec20f15a22b5405780b501662b8c56c847f063a059408b8ae90b1e1604034812902563b8c1928adb04ce190c572431d816a2b8c0598ad915aa11fc1f18eb915c9083e5688ad5041e0f8c572847b15aa048c16dc0af02c5083e01382cb041e2b8c56a8123009202bc01382db15ce0fe46ef8ae485b7048c515420f95aa02bc0d9c1231de501ce039821d014d065e1c4816682eb295c21b41678936127478e41178662071a08ac49909361aea073c499093e06cc6dc82da81af126424d84d509a21ed2060c31b07421a5420b40bd87c6147203dc7af170501be52f84cf14b900fe5c986cb1709009e266850d004e01bc01f84810ad501be24586da807f126424e80650a61009e29284cd093212745768dd31dd62d043f98b2d0936127c59d831d007e2ff459e807b166214ac40080270c763b2c0ba8b2e804f02ec11e8b270c3619f401380bd167d009e24c849d1db60bac56a834900de009a05ecbfd167a11841d18349069e2de456a407b807e2ff459e8b3b1682010401a849b093e127410d8b2f00f602e456a8073004a035c58880bd1666170413989a70b46174a05ec03f0082127424f8035167601ec05c8ad500e6009406b8b1117fa2cf43f98b2d04362cbc0b380c116820c740e28d5f06422ce41f180e680f71fcc596821b165e059c060803f17fa2cf45a08b3b063a06bc0158041006a127c24e807b15aa01cc01280d71622044c1b78273169e2cca03dcb2f007a) (ReplayFast.packedGroup 6 0x3240f4832196063c0a18fc0ff08350c760ed822a862f06fc02c431389763502186c33905a90c2604a80970032393a180c07502690bee07f8d871081002e00589d083bb002c0ee42f980163d6217ac00b0f150bc600583b685cf002c79242db80161642169c00b1d690ab600583cc850f002c4d64283801626ba13bc00b1bd909a600582d282c3002c0b0426780163702132c00b1a49098e0058342845b002c6ac422980163522012c00b004901b6005806c817b044c05e422188a2057a10ec53d1f35086e2c685890b06238a106c00b065e36ea103cbeb02a2313a060c11307c60dec060420582f62722101c5ab04ed02de04080b684030a8c35441018b2e04020e7c25100b1071e1e58300836700244c74199801238220cbc00904d10656004826483230024254418f80120c7a0bbcf271aad05d628a87ee8237002408d416780121afa0b2c5970b91058e2d0832c823f165c7a841018b4a3d2a07ec5971ead038e0168b4a8197120c01340b183d63cba04fc53f074a145419d84471ef20db416b8027000e0e4c32e84008137002c7dd8dae806f010402380e3006e026c1a083931e6614fc2a2809f01621ca43d081cf05621794373869b0f9619743c787c70d6e1eda058c0e3006e026c0238041013e0d041c985451e6602c439287ab0f62182437486b1019619743d440cb89e21d0a058c0e3006e026c02380410682040400b8057019636c4375860b023e0db407e80b10f49047e01b809b019636c4375860b1c861da410687668197038c023804106820e4c2a287c3006e038c023804101360d041c985450f3e367437486ab1e661c9c080801700ae032c3b6836d01fb383c2ce82e8816308343cc409f808e01041a083930a7e3ccc38086ff0de61c146ce86e90d56032c37c8709013e1654707409f808e01041a083930a7e1c146ce86e91e661bcc35580cb0df204041b682d70dce1a1437e843d0625026e22b80e280ff31840a58c02806f038c22b80470082038c03f84fd020200dc3ba836d0a8a14fc04d87a70f8a1f343d9805300aa015c3ec867b084613442078d1c81371ecc04d846101c601fc29f87cd0a961cac029805100aa015c0b1824d046a02c204dc07f01c614fc3e6854b0e56014c028805502c6093411a8c8e806f038c03f85450f8a14fc3e6854b0e561bbc38687b3073e115c3d3843f008e011401b80410086317466e8d0f17fe03ec07e8191031e0bc417a809f013501fe020804700fe038a08bc053008e010c02b857f0b0624ba080c4f309ee0e4a071c10101c60cec0b24109808e01040218bcf06f6311a071c11701c6047c0298051008205743b3843d02122fa20b2c0510022005c02b82e91e25045e071811f0202005c02b834905ce0e5c08b834900a601441c7816506a2058c657416580a601440b18bb4822f010408b411f8202038c00b80570ef2047c173876500a601440ae838f087e2ee465f834d1965047e00b80570676147c33c411797fe04260298051008e058c1f4410599720dec5f4410181c6040432e8779020a04243b9839700a601440ae843f197d042602880110a363a2c16e808e820b19743b041018cba1cf2071c4b90f05027619a839b013a0dfa05bc00b03be3c7a057c00904cd028e0518c2702b2101c41b40a3905a20ac20788308117047c083810b07fe038a044c4dd1bb1000e30f86590146000c17c40739e7602440f78b0280bf019403184e880bb081c1028cd880b72fcc5f7820317f101660048262806b002412a826880670e7c1cc89c080173d54005403182a230fa017c39d05ee3442005c73b001601cc044805b00be10947aa8031005e1cdc39784111862050c5e2400b806a002c02c802f006601742fb8f55049a07cc388408989461eb201ac035015d01ce01a807308a2022a039c03508a21e6a01ac073020a01cc005805900ba04041268035006635ec38c40738212002c02c805d0202093401a808900e600cc15380b71af61c52084c0350016016402e8101049a00cc3ae8d7b0e390416080875a806b04043e48073046a1f4401a8f830e3d00d608087c900e600d43dd81050cd500d602c8101001601741248035100e1cea082c2ad0e95040608285131eaa04040bb81d50e5904067aa871080e73d54391800b80163d5403987108017002c01780330ee21c7c0e88ec280170414044800b016e040439a400b801601cc38e400b8212002c08b81650b3608043a241659d2e01cc38c411782120b6402e805b051600d402f8dd70e2609fc67d85fd084a309c67b41098eaa040439741058ebe1cec080c251032903a660c8bb7026e31ba05ccc670da2310a058c41d1921003e60d8f9118e100366198137178d002e0078763001e02c4006800b026902c600780b101d211443c0805b00be109405c84590ef902e63a08791081e02e2074c0e9020211440ac410181d2016c02f817b08aa108402d800d021200c4017873f0eae1bdc20580ff18122e9c09b8c3881d3016c02c8031006a017c22f842501d102e602d805d017103a60b18fa681730a2c13f8d028163003c3ae800f016217dc3af40b1801e1d6c0078755127a003c02d805f08be10943aa80b109aa02de3ac80890ebd02c6208845f0c0e117c02d805900ba017c04484eb02c6331a007c0af001e0acc0ed80b10e82017c02d805d00b21e4413f828b0f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x182c31a81ff03b221f46488be7007211ac0a9818b196202cc0d680fb005a0c5411c409f813e1172098c131065609940978a87155a20f478c89988657277c098c1310c0618b431e826508ba0e1c1c5832b1ae60e9c0eb8382865718b419589c5199632ec21f8a168c7b04c4301863b199518b63168cca826304c445c864313be04c609888a6876b39ac6494283844e078a098c1310c0218b2098c63d0ca2099422e853f086a0b4c09883a507520eb41c38e0d0c020a0c2608dfd1abe1f6c0cc81bb098a16fa141c467193e159415f828319590ebe1da83af00d9194631e88868c9f01a4754463d8c7a190e6c7845c8c83117445d82b88c7b18ec22e83411e920ae4654804b102d18ee21e89ce8c730364399462f8c5e0b0415f8c8a8c5f325c1628c8c8c5b33242308cc28c37156430d443b904610ec418439389ee13f42ba426b8a7e0e941c98de2834b069413589551a81188674685748c3f15644674351804e0d441a58ae28c3715842834617829e054461d461386660cbc2b9431986660cbc2bb4311804e0c641888b848c2309fc4864393842e0e4a304c8f3178d0e5e4108397104d16b63038b428793085410f8506867f05640bd89fe82e305c401240038d5e000c3164339879234ca088c15902f620b2075c11101d50b8606285ac8047070c01142a586720b82147c48b1c29071e19f81c6850f0a3c1434031991a00c45ee404b854a012a1dbc581076d081610281588bcb153430245c9974a051460345c5973a05145e545b7985a04ec63d45b5904a110441944bb897616d2287c50f18360504606450f828e143a2cdc59b197d0d9679784c085cf0d94173400f801e16dc5d58145181916de09f813b1741142e285818e89a7134c66545b58c7a288a2d6cee70cbd168e0a38c1c817702d405d8bf487030e0403e45a18b4204b40ca45a1832a37bc0cb400d801a31fa255cc6d0956305a108c2ab04210dfe21584c085cf2c0c047427b84f631ca046c37f011a0b9a2cfc27504e633d2137cc5b18a209bc62a424d80aa093203fc07f18fd119e2338c948b3705245da459198e6313c0a68cac8ad72ef45e4854f1785152e2a58c1e8aab1144125454b986a153c61745459a3633b42a78d22896f33b460f83db19c9082625b8cca80bb31245f2814b18d9016e02e805b0412338a29ccc4d02a22fa2298cca518920534636451b975e0524649433d8a363a2a042c33d010914ae1288f928a4b05040a48baa8a3b13d4280836c86eb13d4280837486ff0dfc130420984123342287c13918e11436173819488430194030842089632c0c258440188023eac60644f180d63a52277cbb9027a31c202ec05d00b507ee27a850303f513a65da813d18d9079e0f381ef0a0d138e27a850303f11376789809089a313dc70b44cd89e61a8a260c4c11742052460d44c1828e050c5dc44bb89aa134450f44b186760242255c137176912a61008802894b219413f885683e307c4786440388060562251c65b130a2aba250c54d0d060e7449443f1851e164a05cc0b907e22f5c0a88c36892f09bc61e402b8056128418c8c04870b0e14642448f97ea31d40a58c52840f081c65641038966040a246cc0d180e052c5e54487873e0e7440d448398e62fac0a58c4e88db315463b814b17ed119e1628c9e87231534476839111e105be0b78d41032d114e2de8d40817b00ec05e4423846a1c3a20ec3fd0219106e28a8f96883300b4371441787c61e7a17ec5ef0c0100f65db813d18dd00e601e803917b5069e66b81a719c10bee0b58d6084370fdc10d410387c6040c31782fc837306e40cd42b18b5e0bea11bc2b1046d100e1e9839f073a27e2200c139027a2e821f8c0b9029e05345e743eb87d60fc45e3834b17810fc61a6834f1a190fae6858bc306a2346a1f4cbf506f6339a108c19305ee08421e6c39d18ad0e0e6658149177509ee665813b18390846050853904f6084432784ef07050f2e28084fb0725008e255802315fd067e1e385b71c4d05be0b7819e876f13d42e8439b863610620dec045037a01b21c8c901073223da1c6c4a1031d00ce01989bf13b500ce01989bb073a26d21c4c4f909e615521c2ccab094232821c0c225070a141a18fc2ff00b1063e1c0812f031e22c418f88c5089a1f944548f1910dd0e060c788b110fe1c5c461844504c9063e450843d031e0a7418f88c51c2622a422b889d0c4223021bfc253030d063e430887f04a20a54762818e863f0c7c22888b086df0f2442f431f91860dbc42987e5054a117c18f85f7117e091c0af82350bde32321b7c87f0fca116445482b308be21bc15080ff10c20944284815f1cbd0c7e22c886f1152114422d88b10fca227407f831f117e0e74460827f06de36fc6278eb7193d0dbe62f863119850c7e1b78853063e22f42dc8d8510fd0c7e454886f0fca116c44e8451116216dc1bf84cb092e1acc347831e86ff22a4460845b113a0bdc43787e501fe114445885b7081e0fac346868b0cea1a7c271889307020e54235436f918221bc13f845b113a07fc3f280a106de2fdc05580bf193d0dbe3f2886f050a39a400480ab15ee022c5ea80ff115211546a18bea863f0c7c4504343801219c2196c59908cd09f62cb86610d3612942e2817304fa0162195c069132d02be0e181c9015d0c967c587c0864707140e081f283d3) (q (ReplayFast.packedGroup 6 0x7747408e0b11be031c10e8190822305640bd84d7022219a451a85a502a90ed6215815f076a181c0d643b5803a0ed4300853d10ce134628b84351a9513362ba8f5f0a2a383225fcd0103ba075474644978a8a051c2a5436d886a0db20c8c5171e6205dc00f819101c90d5622c89c4815702ac1aa858f003a140c14c4049809209c424b40498092310a0f9c4cd03e61344324818886ab02ac0af828506aa16ac09e43558156007425f853f0bde0a542c285e702be17141e08df7017201841aa45c58156057c20045b1993e16ae3fa827f0ff914fe0af80ab0d0912fe055801d02be100472e85850b1627c2139cd8908b907660ec85ab0b6221220ecc8090b4a2032055c42b0155036e1238c2100620442055c15f03b1029e300838280e701cc5d981510b920e9a039c5c517d1007600e8858809309cc644401d8092007407a801901ee018403980a7012234c449240a7803a03d406d801901ee01846a78e29078201cc0af84ef007a10a40558d31097e17344f885e70c0a3d2405382b90172012c051845707ea193c64b8c450c2112fe039815f0d0902ae039815f09de10a400e8e29007a0f04342860705fa18047a4845b08b202ac250c0b90145007600e80498232249200ec07302be143c214837f0d52012422c86010c0a148469885cd1e920ae425084ff0ab6155c0fa801d0c3e024200ec01d003618bc77b81c105ca12fa250c15f00e60dfc354804908b218043028d310a1e10a47a482b90ce50126039815f0d52012422d89251a6217dc1dd84a10cd90126039815f06fe143c35484290c02181422e85211a623d2429f82b90092187c7b946a980e61a9e0af867a8d47145c29e8f7301922a3a339c3e703ce187e77c862e8b3f180433d448799b6167c62d407380e621621dac15f035b3bc416240739de210ac0af8073058a181422c824b035a121c48f407382be0dfc21a842b0d4e249408c85f71e920ae4039891f0d460ae42b683b5087a2472039c5f70572197403a8f8102be373c3398bfb1d02137430f80730c5d1a9e0af842b05891a8e025813087a3111c1e8467b8cf630721bfc37f0801174655d85d085073c8c141861a815b0f4c52a8a60815702b47ad80aa8d3f0d8c5f646978a2a3a2a34ac5750aee14ec273469381b20c02135cf8f066e1b7c13543079ab60c1a1afc1ef018e3dcc19d81e683c7078c1af45c78b4a3a842e3468f86f62f9a346c06909cd09d613a8cd68d0b2a8c63946839a0e30ac0a28bbe8c17182c0a4814717450ffe1ff8141028e303a340c1d518f919fe79681428cf704e463941439776050c60e43ff986604e463f40898112066a0d7c4f91ba9022604481a08093046406380491ee500ae0d7802a8643144c19043fd81ee03d40308e86864315640648320827b04f45d843f79a0a304209ec13d18c905c602183f707fe0ff418681710b2519861138d670cc9104628084108a4b19844a344ef8a4a13ba33ccc670276304a25ec5210a3e38320dec0750ce6023a02fc1bd097a017a331c1190cc519b66368139182d19a60ac817b11f1128625086828cc7075429084cd09a2141a330c27f121d128622f84a112611846308893a8093031c024835e8cbf1ad40918d630ae9190e22f83bb0c86330a32dc96d1f32246a32cc0510e99194612580388c87190c4fb839f147d190e1ce8e608973343c1f18c5c87a33bc407a83d11a65101e20384b88c7b326c31e8c648c83319464d813b182118f609f8bb08c2f16bc30b4373876214541b9461d8a2617f42e846178b4a16c44c8460b978e050c61945998b323f1a0e5c2f7039501c605a861d00e1168e0ed89d686b30d6430d44fd92ca0b12258c541047e3d7a09bcc11176204dc63240a59ad20292208c4f709fa12c20d8ca33082229020d4c1a90362334a193c00911c506f61938a75037910de16d84368b070a84297839f12e112e651b840f14650eb61d684b88a7301a403083c2897327f42088a14829b05345fc8c59029631e20a6c61717b205345e94487890e10442038950890f24fc207894686ab2fc41aa446b994e0afc64c4397890e0e5a230cc6f194e05346254323864607cc12e828c859f0ca4167404b809612a221dc5130bad0eb62078407140d0ea606c8024874f14e46544387943a110453242eb85da0bac0358a2680e7033c03941f183e20b9e06482e71e7501ce03981e705cd0cae1d483ad1abd0b162d18cca84bf147c7454215992608546474225887a29f210ac461192107760648e808263329c6548461194903ee2a081dc813f13e411540398072160427a85d90c022d0a01cc039026219c425c8009128100e609880390a3e027c07d40398072099409882250686085211cc4330331085607d85210429089601c82650262144c7478ef10c8638342604223989a32e41f18cc4807304c401c80fb0a3e148433886050b0601e41c142159c1a076677884c081f718142eb4039826219c4004858312be3bc401c81ad04be03ec52d41ad9832051c66240398cba144c04f86710b06257c0048ef10072204415482b7016732a40a38c128073160c4af80090b2a02cc01c40fb881e101c54140b3881e101c4e640398b5e331422e84350a7e141c01c843b0952178465386e70572085434d8c91058a171a01cc45d0a7e16bc097854d0552178465386eb0572190410a82250446) (ReplayFast.packedGroup 6 0x15cc0bf81ac82df126424d84e102fe08e2046c08d02de04ac0f884fb09ea0624309821b09ca15ca0c4c08d02de07c424c849b09c208e40bf81cd09c505fe2c78499093e07dc0c5416f811a08140f884fb0b1e126427a849f042e05bc0ca86070c2615cc129818b0312138c0fc84f082df07c4046820509f613d409682410c26094c0b78793038205fa129c4f509f615cc28181f5035b1ae40d642418c0e085a11cc58f032e007210bc4fb09ea15c42d64205811a126424d833316363bf20fcc4570d3d02360f8858f011a065400e408d8b1e023408c821702de065c142408d842e08140f8842b0a06163c14c84fb09ea181c2b9808d03f2221a10bc1f1042e365410dce15060507ee08c81fb1df9085e2158f06840b13d427d820503e213d427d8499093613842ba8ed309d908162b8802705ae18640ec84a683f7163c24c849f05fe065c77441d98932126c4de81d883ef05bc0ca41f188ea1a220f5c1c51cdd078e529805883b3126424d89ca817b0f5405e41838306009a0e7cb35057e2cca0d8c50309ea07dc01382d7093208e2055c58f00ce02aa0d6c1fb0207009c24c810283070f541ed8b0882df009c16b84f5093e07040c24163804e12643b4877f05b21e720aacefb1df904c60e18058820f163c24c849f02320c7a081cb2d071a2d02055c1c300b203ba046c6cd02321ae2045c119012d01de02b80510789016e25e85d8807b007401e80010012067404581950b161164193403d80020074004803d033a022c0d9403d800200f400e8009033a022c130819504aa041c030805b012e07ac081405b803a0024000808b033a065412a810700ce1074129821b04c200f402d850f000e010c1b3830d011a009433d81830c1e01dc2e180aa8207000401e801d0012022c0ce819504aa041c03083e70a820af4317405b81be0c0201ec03d033a100201ec42b033a1302000c01d000200f429e815500b609446148299052a3e4c03b85ef1d8e04c202dc001007a14f402d80c707ce1454581835f1d8d016e01e8001000e055400e8009020614f402d81630a2a15d42f780b9102d058e081853d08960f9c287806106122da42f386a280b700f400081550a7a032402d82e707ce143c28b835b014e099a0aac01d0a7a055425f81b104a214f400484cd1e5e02c41208e6f039d055603a853d001204d4349843504aa03940cb85e7016207c4266413d83d63ab2037c15902f601ba055c55702aa078a053c01300a603c201ec03d003a398c0008007007a081415b80b91032076425485e10dce1a6c40788030c1a205202dc0c906c60f9a01ec001007a007403a805b1d0a0184340809107e608746a8405b8856007400486710c020b1201ec00100ea0074004842b026a3e0400386930026095401a850d03821944488820502de0adc02d803d0ce218ea02dc1eb06c900f6330805a800300740048001020614f405580a709de112c21484590a2a085c125803d02c61282081c5131d5d0006053801d1cc60002024c15902f63cfa000c01d0156029c27786850ac6156c214850702da06b42b684e90ad2100410b80b90002096c09e80491005000605c801d00123ca401e831b09420f841fa84a91946310c6558c4517c232240008102835b1a142778563056a10a41e440ab814e13bc00e80ab04a20a540d680ab014e05e6731801c8157029c2778401003a002421380ab02f2096c2c985e70d0905e605580a70c5e058e2f786848157029c20082b7015603c4092862e81570adc00e8009014e1a14300851309de111c21484010042007c009801904aa03b4317825d064639a4736817902c61f6c14182e51b861504025826e814f10ac00e8009014e1f8c26080ab08660e0c2f38199110d02ae29e84d10155029e33880a684e312cc3cf426f870a063a02dc05b074e1fb211cc66f031d085602b8055060506f601382d70a0213d41b8844a8363179c11c41ad8be2109c0cc41a984de09c413a41a78a2235720d2c40f0805064627f84f90c7105c61b0844a81b7101c0d840ab81b214f428b8732803b007405580db093613d424c858f0a0613ec14c829303223cbc0eb8d0100ca018c27385731dbe05c20c8c0db0a06163c00e829302320bf46da417182be2d0c06dc0ab003a001c06d8191034a057c14281a907fa143c1fb85ab034e17ac2f785cf0b9a0a546e4829701722c0c12c836702e2386a0d3c0ab0322007406d81a5034e06a66cb85ef1ca106960c880db015600740d281a70c0a144c6988dc9043a3e520d3c3fd0d4d069600e80db1d3606440558d9703aa394429080070c0a0aec10e8273064238f411f8b7b1b860694749419190ce069c0af80db015600740038d9703aa17bc14c845901c206420d3c15f01b602ac00386010b3e0f040c8c483050a16c20bac1a9034d05562ab855f160504c628a86210aea075417341118672117206dc42b01560ed425e815f003a001c08881550bb2175c2c28edf0bd63ea470584bf1e5e075c0de806106aa04c406d415582be18140d64111876a02ac00e85130876055408880c71e5e15b42ad82410b460da41b6411182aa0ed421d85f70a2617642c2865d02be04bc055801d0322382c6fd8d01037a05d40888131842a0b04098419182aa0ed421d851301560074148832106da08741b44155876a10ec28985d90b0a15fc055801d1c1a))) (q (ReplayFast.packedGroup 6 0x351c4dc41e988561a120f3c2a30fbd07960048f5281af145c06b41e39ef614dc0f141d9851606ca00cc4450031073e6358152839b3a140d941bd8cfe19ea0dcc0c31b350016002826a832300140c84001800a00020d8c00506b100f6002803c835b00142e14199800a079a0c5c00505cd0626002861a830700141c0417f800a35520bbc00506dd05be00281e882d300141b44163800a104a0aac00503c904b60028f26824300147e0411b800a3d2208cc0051ae50456002819881cb00140724107800a3aea003c005000d040e0028e8c81eb0014143407d800a01f2073c00507e9038e00283ee81af00146a540d3800a05da065c0050a0d03060028592817b225420f886a8033110c00c409785ba1faa04ac465108900662288018811b00142f483f081172de404540198032205c046842b003230a43ff408d885611cc04b8019803211cc226842b011900660ce8473085602542398018807f15ec01f40b58a2e351c10e8168812f205c04b88668157049412e8da68117022c05c409b891a0f645f1409781361a1200dc0971eda018c00d40198856006461480a586121a1200cc0f701ea018400c80910d09025615b859080372de404a8097044e006c052409b985214aa046cddb16f2120c045c10b19820432044c2b7017101ee0dc808880f3038408d406f888e097a032c357059d00fe2d980d2804f02d40604005804e057c002402780de0014032802705ae00fa037c065000a14047668daf01ba2014305403f88fe1472002c02705ae126424d849f000a01540228047042a174c5a087b50b4e061c08c87c2800b019401382d700f20dd439c802700f62d04037806505ae01e428e832f0692041c01f850109ea126c24e8afb084a0f6c087812d024207645998005083606d40718307167101ee032802705ae01ec03cc03f020e022c037803f1c3217b45a0406f80ca009c16b808d06ea041c0378739030501be01382d700ca02341ba803f0936126403c806f1d9e026c08c8d011b5d026e01f80650936126403c806f15023b3c01382d7011a0dd46d786d9041e29442078b3c811b00fc03c81070117126c24c806f087a10fc06540799682019401382d700f201ee03d851c80f301e403dc115168501e6032803f1d9e0cfc0838351070e178c045403f80f2026c23b8215008e010c22f8065004e12642c086d500f60ec40558163007e023416c861d0f790236009801109320bd43ca84cf0f1101ee03d8065042a011c0228043004e0b5c2c384fb020602341ba80e7017a076406b83d517020c9205ec311000a009c0168b93164602f45c2407b8daa085402380450086019424d8b9716b22e0c03d8270813701e422f8065004e0b5c28e815502de026c0bf838f06a105fe24c849b0ede1db4267876a82ab019401382d70a3a0854023831100860014022802d0daa058c03d80ab06a20d2c0738b8916fe02f458e40ab808e010c10a86d502c600fc022849b0ede1db4065840b1701026e02080470796019401382d70a3a08545c68af506961f543b2407980ca01e41db847d00f201941db847900ca01e424d84990b021874270811901562d04032802705ae14740ec817f07aa026a055c065004e0b5c28e849b093213845c58b9702aa05fc1a6830915cd01e6055847700f105fe24d8499097628841218a24815701e4032802705ae14746d7844d08422594055416f80ca11e45cc4079968611f403c40cb8932126c501409b86962e2203cc065004e0b5c28e81071686032c2fd81ed09f6140c24c84f5093636bc04d807906a23c04742823d00d2019c2738573056e1a442da8231046e2cd203cc0651b5e009c16b851d09f6163403c8e81018e178c79840cb968611f4032802705ae14740bf816f093612642708daf01361a4c1a88b410946032c510417f9686019424d849909c22e5c0ec88810bfd05be24d849909c205540c181d91681055624d849909c201940138b91172e2c2c1ec81d8820f019459f40ab9d0219da032c06500a602ac02881fd020d040e0218047042a1b540b1803f0932040c0464107820e02ac32c8064820f02ac032848b02a902ae083811900ca0144008808f0155055636a8215008e0114021849b172a2c942d48417170d041e0328011020e295c055410796861a24032821500a613ec27a81070ae60bf452981ce820f2d0c34486068207035c06587b8811b1b5410a80470086126424d87a10f6e1efc121803e80cb01940f8801c80cb040c032808d03e239d42c786b50329040e0f8801d03e201940468e750b1e016431b811900ca126424f858f03e2023473a80591b7206f2055c42b0f0d02360f8801d00ca163c24c849f0b0210ac3c38db903d60162032c06503e2057a032c08d00ca0554081406583e2126424d80651c2a05fa032c08d02de126c24c80650312041c055868d01dd0196046816f00ca1e1a0c4c1251ce5019608c849909360ff408381251636019435e416f811a07c40b786b5031606240f884fb09ea15cc303418b811a05bc0f886b5031202340b781f103163654187418b89ea13ec2b8855107a62ddc77d895b03610626046816f03e213ec24c84f50936138432f849909360a3c0bfcd9509cd040e28184f503ea040a0b7cb43011a07c417e8efd0b1e140c14984f51df607d4443408d83e2057c04681f109ea046427d816f03f6) (q (ReplayFast.packedGroup 6 0x10d421580f3098213741c781690bd6081a084c089007601340288001049900ee044805300a201cc0ae80010022015402b8109085600dc01d83c307160464047824f02260484211851a82430114020831c822701cc02880570002042421580370786115c09787cd0f423c643a3410980e6014c028815d00020104021860509050226029805100e6057400980110082010c09a84830026004409a805300a201cc0ae8041008602e403980011dbd01ce00980110082010c075845101120424239807301d6014c028801300220514084847d08e601cc0758053002610d4090801780a6014400b805500ae0e3c32288fb07bd042603980eb00a2004400b805701a610d4215844f1a4203e423b80a705d2137426040f98002014402b81290925022609a808880e701cc237847901d6010402184fd0905034e075810880e704ac23e807308a203ac089844f0ef6034c07c4113825601cc23980eb008e010c0898222824303c4260411380e616bc09085290bba1bac31a80eb008e010402180a7022602e4246829d0276073a089c12f022504ae03980eb008e010c65d407381d60104021812b00e6000402880570856113422787a5026e11f4094412b825611343d2412b887204ac09b414587ba34d404780f3001d04de075800100a20044226844f0eee1e8409b80910ed204f61cc859a826f113428f8e8f0e6104ae000805100ae11f422781299aea0efa090c0010f9503a602380430972345a069c0ff0ea501ce0698de4800301cc32c800080e701cc3b0807301d204bc384844f0ef2113422887a50fba14d4089cd2b0e9d03a6039873d18521c82069c473090501ce0098073002204d4028805302b6144c06980010bfa044c0538411001d034e2228659088a00060218000813714f4065407380e6014c02a80a703b101ce029805100aa015c04d8073071e19142238d9080e7034c04d8053002603cc028815b0082010c37a842b00e5034e04d8053002603cc028815b0022365c04784008137007410e851300a2004c008801700ae17f46ba809105ca034c02a8053051a004c079805102b601040218137001e16ac292809b08de03a2089c4450ba1043e211871a809b0acc0264109808204f2026c04d07120482082c05300aa0a2a07cc04302123122075c05300a2056a06fc4db1ca9035613f80be81a30cdc29180ca817f36a405d896b0bae25ac222801c817700744b580bb1b5211142fe83d3090211f4226844f197e24ec1cc8933055e01bc6f88007020902ee4a3896b087a0564228896d0bfa0f4c2948441126611344a885af0bba1b9c34583d11b52120423c847d089e0abc037893b1be2001c60a83d71ad61a3c65e407188a2007202fc2a912ed013e65285ef198500ee0288057078a00da014c0070d09000e64a815f0006314c014802d19da04ec63a8c95000600ac629402d88ea0062015c0df1311000e64a847508be11fc0018ced08f633ac02f8c1f005600ec6728ce918ea113402781eb005a0d7406e404f86920d3c1708bbc807733a418d811318ea035407c83d507f21b1c165848f19ce3bbc016402b99d231d4015802d827e2ef2015c3e319ce31d407c80c51dde2fd405d848f00560d241a582cd19c900ae1f18ce707ca0f8418d8113024600ec03883791be233941ea80bf045233bc0158ccf005a06d4670825d1de900b601d8113005600b418d8e35009e371433e86530b820e8c0b282de817f01ac0d183050592106202fc00318ea04ec6764003817e11d4676805f0006307a02fc44f08ea33b405f8bf501d6017c672847f19d2117c4b28ceb0e922ef41a7802719ce11346f840bf817e001c5de822f01a2307a075cf45183e11d467683d708f633aa02fc2d71e8a017c7d68485096d017e7a28c1f00be001c5de80d1828a11d4676405f88fe33a47a28c1f01a2017c18a845f01760e8433e862501d503461bc8f1b08ea33b4001c145177a000c6a2405f86920d344028bbc8053067460f4003800611fc674400380d2117c08e8c53025633ac0918c1f0252043c0628bf501760c6c0148ce707d20f8c001848f08ea2014676834903e900a66758c1f00520f5c7d68ced06ce39f2014c31b017600a46708c53051203ac31186270c52017c3158da30d320d241cd8e810502123c068405f8636338431386671b460e8c0ba81b50a9a017c67741f587ae009a0f8c2bb043a08aa09ec0430905031e063813c83db05640bd8048811b0cbc2a94049913e29944e481d50092299c4a0800907e630a46f98e91085a0232024c5db009227244a08f8d113d05ce0af803c8093007453281591392094400481db1eba0a644c3804914ce04bc416816702e63c6452789111c1e297c4ff86cf14ba0b7444f40bd817a226c22c88790fc221ac1508235109e02f444d854904660acc6b681ed05661f8443581eb01fe1534284845108b6096444883bb111604341e641ed8fc221ac0f580ff05423634621845b1e3502f644c886b0a9a02f4373869b0bb6225c07e818f0cba34f4302864b003107ae50b888f03d63a4449641eb942e111450a81eb125a07b41a18a1683db283450c881f0b4a10e41d689c283d7285c0f688ef03d60acc4dc41ed83e208840f641f1942628544bd892d137209fc14f8235058e195434d888f01fa0b7450741ed942a25ec13f85f70af234ba0f5c92d111e) (ReplayFast.packedGroup 6 0x10c03381e5002e150479a822b086a041a00bc25105320fcc004821902d6350436285bd030e039400b404380c2094400485590ada159c2b0808d024a065c22b80e307e60a6409682bb015208ac0b58d41008638e2071c06703aa077c0c2847d0c9e18041b085d8811b019c1288059011a115c071408d8ac2156407c85670ada00246f485d90cc60232071c47d0c9d02360d8836103be0612029c2510b420944004812700a6013407186c880a709440938053028a023426f81c902610516093832f028a05643234145828a3caa0acc45508490516128813d024e014c2a081db1f5208ac79a8e5c827b06ec0db805880a704e40294137826e119a09cc1c5062d04de0678eac805300a42414135800e120a095c19d04f5025e04b87fe8253153429c40f781ee3b347b48f05008e057c090c02d0c15027e279809e810b02140ac411f805a00f208ac009003901160228114822f132475884c2810f021c089c5210bad043e15c80de821318b424981ec810f021c2208e5b10b9041623f801c810f332c0828349010e34840af8f6905da11fc1f541058692182466540fd874a3eba07dc3cf05a903e60b7818a81eb06a4243400f98f604e4616400d800e13bc343800f02be120400640f3833a19ea078c19d1e1202e2076cc2908660452075c115056d00fe10880ff05ee00fa074c1b5035609e206ac48900310346128827c817711440b940a791ae23a4360884c81231534044865b0a9a024430280a68123024436084490fee02fc154811f0cba2482048c54d01a2002405f854d01a216147058009053a16740ea83490a422a7c04886150dce1a6c48980d50a4e02ec226894c81bf19e465440d398ce04e460940c381ca0c0205dc5a518c639341964091812202ec06140d19ca634e430240c380e2196a05dcfbd009102462a680490bb602443028fb90039029e6f9801c812301246ba80490892147c7478091014e02ec4a187f9055219aa05dc4490a3e3a3c05d40a78122112428f8e8f0176112428f8e8f0ff208d4154885d11b2250c0e88a9e8123112432e404981221b9c34d89791412029c0248a0701fa3d84500404994120124053854d140e181407e8d3d1401024605380490122282a024c0c3009217e45044049903a034422c8049075a030c50380a70aaa15344bc827f05423b7c67840d188b201241d689fd0aaa25e4734881d1d6e350c1a940c388b215542288049075a380a05bc0c3030502d600c8492814f24ac4db8a0500022232048c41f12f1022600483df1ca6111430240178a82094400481db0a2e035c11f82c31e9a074c00b80311cf60304229822a810b05ec532407d89fe13e4061807c81030014000407b846a000a03bc45103d9000600080b480e7000421b406f800203ea036c001065500e6000803880af00042864055800202da029c0010419014600087da80170004005404d80020bc2023c0010c7d011600082da808700041564041800203d201bc00104ed00c60008268805f00040b040258002099200bc00104c500560008024802700040364005800200142f785e705b60452002c2510012004c0bb8004802709440048177000214f46f185150ae215d419880151ba236f472c8d9f0b12082c79a801316360a9405b401584a2002400885f10181004e000833104a214540ca805903863a0c1d784e7100e0c34076817d004a062c09681e10109004600082d2800b00041288fa90a7a14540028e9b18520a6403d8f7b03c6141452980df00b206fc12283af1d823a0c2b740058002001429e82f8800b14f46cf8e591ba216246de82511f5202046a38ec71d8a094428a80050002078c7bd82e314a60c2c0ca82a5075100060188015002e07b402980510dfe057400080110aaa17bc3838105081e11aa008c04100a6014400b815d0026004401b842b088e029c0488400800301040298051002e05740098011000200dc2158447014e02446ed4001802e00540f684150e06116c37d801500621bfc00087050026011c017401788c600543848043085610d4029805102b60054009844f0df600043828493002e01bc09e86f880870054029805100aa015c02184510e15010e00a8043089e1bea021c01500621bfc0008705008e01143838e9d0dd21b9c358869b19aa1c0c37e80430dba12d42658589098d010e00a86fd014e00c437f80010e0a004c028801101221be4220839901d211d42554031889a116401880010c0900c6020801100a2045c6a980910baa19640f4401380a601440ad80310026010423b844f08fa03e2018c013088a0102009c001008201dc22380150082004c0188f170de9004e000804100ee004c00881351a61010600a8708807706f41624031802a000401d805100ae0f0c0188013002204d4148807707160344378403b81d6014c009847108fa03c41624031806211fc32c803180a6004c07884010a1e0d8c1c740158002014402b80730076005422d83c2802b022401d804d00a60144039815d000201040218055002a0924069810f0061034e0288011002a023c01d808900a601cc0ae80130be2034c219811501e60dfa069c03b0bde034a00ac03b00a60144039815d0082010c08481130bde120c01d85f10be602240288011002a01542198119022a02440f941138112075401d805300a201cc0ae80130022010402180b91a8e)))) (q (q (ReplayFast.packedGroup 6 0x2c1c341318016128a096c00b0dad04960058518822f002c612411580161f3a089c00b0fa504360058600809b002c026410b8016180a084c00b1325041e00588388207002c414410180161fc207ec00b101503ee0058ab481f3002c51740e58016292a071c00b152d034e005884681a3002c55340cf80162a12066c00b10650326005884a818f002c40b40c38016210a060c00b158102f600589b0816f002c42240b180162a42057c00b152902b60058a488157002c48340a9801628c2053c00b1591029600589ee8147002c55e409f801627ea049c00b145902460058824811b002c4c0408980162152043c00b115d021600587ea8107002c466407f801620fa03ec00b151901ee0058a8080e7002c4c5406d801629f2035c00b14b101a600588a2805f002c51c4015805e095c039829b068a0d1c12c801480cf143c06184c080c706b408d809280b700346f24053801a01fa027cba902962eb2019cc0b02962f3200dc8870017002c00e80630066002c00d80530c0a057c428401b8016057c02d8063001200cc00581ed08b2006c005824b194e036c056839d009e383c1dd405b88b2018c00d800b0bde3ee41dd815f03da092c3218cc3034a3322029c00b068610ac731403380a60024707829d0036002c0af81ed006610ac78b805b0bb2144c1dd80690b3500ce005815f00a60024707829d0036388401e83bb00be11641258079006614c403340698b060e5a033c00b014632f200dc0670856014c00580670036057c22d84470016047c30280890149006e033800b02be116c00d82bb00d6012c034406b88b60aec033800b0856388400e401b8016019c0af845b088e0d044b9842b003605e415b401b80360dfa034c42b01a5019e031845b00cd017e100805f0951019e00586051cb60072031c00b02e501060048d47008230a202acc4117be054464b405380160072028cd031a0e0f5c615404381921084249400b80a2010c00584451cb6021c42d4051801611140894043801635d2010c24700f5002e005808308a2008436088a48043114400580831291002e021800b08e600842268873110a22b4012812f1e31010e00584731d2202fa005c5fd08e6010c748800b128a1fec48a89e1089a253a021c00b0bfa11cc22888830086218c15d8f168087218c4418871054619740c7827f1cca231c2a38d3500a604bc3f38f191155002e239865d08a20154748852100a23a4414283df0b2a161429085290cba0f740ea8e0b053a2a7c0058043080a09fc7488ef10a4219740488f6f05d6308c4a1405192420a9c05381d100a22a7a02cc27f0546040202ac4730cba063c031805500b1018e239865d031e135428585a5001234e402a86150cd61ba437380bd0d5a03447c3887a80b3129408040558552079a029c5bd031a059a028c2a90fed013649a85fe8043211c3f486c1017d007e085810d00ce008400f819b022d010e151827f0b8d00de0f6843d106500d608181dc80471534689401380d239b40e6400b8016004c4ce845f02e5002e4ca801300162672009c023134600d44cf8037131a008c4d185550026153422f840f0c0e380a01bc023006d004e01189a3002600d622889948027117c01189a30a9a004a011c9131342176c2a680228027057c4ca899d133e00d44c68555081e004c4be845b073e0eec65e403788b2268a01ac45902be244c01e80238112063a009c1151c1d002e4d084450bfa396c4894005801609440008005035e0a642bc80b5010a10ac316400b84a2000400285770632002c093801300c639e400284668027004c02881308017094400080050aee02bc73c8194800b0944002800b18520a6427781e11d8d002e002825102720e0c05881e4800b00141288139001602ac0f24017885630a2005c25112c6094402c800b03b60a440638684801710ac710400584a2065409c800518520a640ed8f74800b0004002842b021100161288195027239e2000c251000215742b2808d02fe0a62000c017000a15e4000800b00a6094400484670046137c1f98299006a09747a78f0f006e3334643838d196900de0928329006e0eac1dc81b9045a07c201bc171007100d60cb80350cfe00e201ac4df075606e410e82bb0ae2252c0d3822a8047001400b84670046097401d4023800a005c23381c9066200040058251032e014403683b908b9005e0668d4d0d4a06ca002c00508fa00f2002c2510922033435a8d430329000600b85f1002e001400082510b72162400583f31c42141404680550bce137c228845b1e72236c16a80630046079200bc25100120044060400b84a200240bb8037002e13dc128803505320fcc10e800a802f00d4083825105320fcc10e82bb01963cd404f813d002e079201bc0350ac215b42ac825105320fcc01b80b70086013409e8656808715840c480091b16180201ac08d03b60aec01b82511c42033c0358035089a018c0f081df002a00dc3768e211a52076c03e81d5008602a43f540cf8dda0a2c31740439c420024707804302cd00d606c803503820652054c601040d023612880cf0272168a021c013077a060407e81c6806f0944004808d006e16f40ed81d50086018403380a91c42038c7378f6309be3a0c1288009006e141402a83fb01f5038e04681db04a2075402181b300b2048c09b40a99c0a023679582510532) (q (ReplayFast.packedGroup 6 0x1ec0728113017a04541e3853501fe0ac40cf809d081a102406080bf001200ac07484d8805701ec07c8c8301f602240558093015212bc17d8d08803f007c013802d000601946654027804611fc23a848107fe048c06e8cf9016d008e23a8481100a3d14305401d81fe01ca00ac04f173d004e095813509a5000e22880ec800300040ea801d005a113422f815d050a005c7b48ed901ee120408286310246005400980210122026c16880f70246340c5fb8c5519fe01440018cfd0692009a009c023002e000407b8123020a0074240828502ba00b400981d50576087c341800303de00960b482ae804700040ae8285002e03dc091801d005a120400a844d0c6202c40054013802e000407b811d0246057c142815d001600b42408105002a004c2364015800e1a0a009c001050a057400581d5002a024406680b701360aec00940158002075400a401780020a140ae800b03aa0074016844d002e008c64d802500aa05240a38bb1182201d40778451086a018415d8063009a327a012c0071de225a2011c00b1bba001c31e4017878236343204015805a0b143058105018a2014361852300b20aba009cbf719ea02c40a78c770056327a002c13b0065000e07b812300c20ffc740860a8003075461483f30006013404880010026030c05081d30082001c00b80cf012e00c400280eb0626005200bc1d5015a0fca009c003009a0214002c1d507e6020415d40038006001434e8cf9024606ca002c0031e0a057c7b482dd005a11fc002801181220382002cf051ed201c42a28147029200943a4856a8007005c002802103aa0fcc1288c290576000c11d821f03ca10d40aa400380ee004c002802103aa0fcc00185bf0021000e0098005000607541f980210576094416e8547190204f401180af199a153c66184770495008e002802103aa30a401c80b5006a0e0a009c1d507e6001401082bb04a20b74614800901ce01dc036895d1902004c0114077800e0e0a036c06d0262333202cc095092d00962a58024808b0134076400b80b2002c02280d280b303b4005c00b01fa01dc03f805901a500566798014804315340104045808a005207ac1630029028e051801481db05cc00a406380c60052070c6950029000600080148137026c00a4005800a005206bc11f002903467cf80148103020400a40cf81ae0052066c4b10029032e1b9801481931a5c00a403d807a0052063c1af0029030e217801480df01bc00a40bb835a005205bc393002902be2a68e48815b087400a40ab9cee0052054c8e70029029e7bc8014814b046c00a40a19e9e005204bcf31002902562a68a688127136c00a404d8a9a0132048c5170029023628a80148113144400a4085847e0052041c3b1002901c62a684ea80db1534270403f87720052012c57700290086228802508b601c401082b3004a00541dd83910bde057c6614025807e009408c85f300d900de01b813680e31144010801508b6057c1dd80710a920e442f58cc280e303d402685f480db351c038403f809a2a4a012c089004301340388015004203d4076402183fe008200fc4510289005600f8015004a10ac22680d1021604e46d54025814a0254012401f88b2005629780b7014a01b40538451015e03fc00a82b3003e0a84109401f81c236342844015802a021401f401581560aac03680a7010602bc07f845b0a8602ac07a80ad003e02842f7846517a237e400a4083815e01b4053845101a203fc0528a9301560aac04280ad007e02842a181570c6619d46f380830232024a042c06d08b6029a036c3d3015e2784036407d811a02a415881ea80cb02a422080ce8017002c0644045808a1144032812d106901962268107019a166407e4045808a034c227844d020e002c06481031aee1b9c372868b0d360194288807f092a165c07e80cd0b4a172c042406580fa041c00580c9020635dc3748675066a019403f800b0192172c24a8d770dca165c373869b0d16169407e80cd010b0f1c7168f6704da15f2032c53b0016032429a8ea30d8a136c1ca837d05de3c44262857f02da12b403280ca80fb041c00580c9020635dc373868b00f90116069800b0192024428a83b1067611347ce844f020e040c6bb86e70d16011403f8ea300fb03340e580c2808b002c0648d770dd21ac41bb80c30a7621b40cc8084801702ec022811700161aac05b81010a5a034c03b8ea500fd01de04b80c6801701dc05d80b700160e7403e400b8d4211a422f800a808b152406382b3008901f622d8102806f10fc01b404588a201f400e85e7008a031a03ec4510bea01f4063410999960504639403f807e02ba051c00501dd00fe29780b7015602b401f80a281eb114403e40b199ea2fdc0a88c5480fb07b4058807d01ea103c05e40f581ea057c2f38cc881eb16ec2aa40b18bce17c42dc85bb0b163ea470582931d8a0a546c681a101ea39a40af8c7d1c46050a03ec07708be16e42dd80e3021202c413f8167020e0a840af81651cda021c16e8d4700fa2c6c2f484cf1999059e14285bb0212038c13f845f020e0a840af8165993e17a464b403f832614cc01f4163856e058c15d4037887a0122008c2b7002203aa005c00b006d058600589ce812f002c04b415d8016246204ac00b0129056e005886682b3002c492414b801627520a2c00b0bbd04e60058224826f) (ReplayFast.packedGroup 5 0x17c05940058012003c009801d000600946148007000a11cc00b8020800b001400e4007802600946148009003a000c003844d005a11fc240800b0c62033415e804b0b6e0032012c01300020562010c0070096043a009c00f02b6389400d400f8a0a0024009800f0042004c021815a8043000405280030095007600480ec802700240018e050012000c282803a801f001c007801308e6120406f4013808a003e0078007802600b40034013800e00240af80d6800f001c3a48012800f004c004801d0006002c0ce8021000e199405c8037015a0aec0ed8309011a009201bc19d0016004c00386650172002400182b6800f0024005800300020adc00380b88043113400580090006020c01f8f3b01161044000809100de0af200ec0210026005400e8ec90012002c4af80f100b610c407a80368043001c009401d8016067402d8339006d005600480028027002400980a7002a002406840158012000c0884013802600dc009819d0016057c02d4013803a00260268009005a005416280090042005405a89650025005600a8f45002500560098015018a3c546a68001005701d40ac8f8100ad0056090800880270024002c00b005a004c002868707fd0016016800b002611343188053000a0ffc3a48149175900160058005027e1d2400a402986d60ba419e82e48043008423f80088043002c00480d5005e004a004c15f001210ac02680288013011c00484c10706179401c859b08b604a47424009808e00241628f470055002602385e500421a4c2f38008808f013408440439c42006a004c1590012019a020c0cb00390036006814c8023011c04880c71a760042014c0f3005100ee00d80a5056900e622c8038805300a40054039800600840ac800b0aaa116c03c803903da0e7406d815f08c217bc664403980060084215815f008a0e0c34982c4802f02ec00b403585220642017c47d08fe00ec23e847f005a0e0c01781dc80670824005819d040d00c64b28492805f00b41d9847d070600ae349800103ad007e0648016803b009c00b800b089a0064009838300863a0200bc017003a03e4220807a803b007c22686170016113c15485e10dd618d4373868b0c9a005c23c848108fa00ac024802f00d600c4019801d07da15ec101807280670f8c0a98157025e04ec04c837b182e067402e4031997a0d3c1a58bb7196239ec6f882f28057113400b8125003e1134005844f002e000c0158441013d00ae20583c70a6a110403e4017803e113430b800b089e0aa42f086e70d16193437486750d5a11e4239848108fa00ac0188161002e01a2018c8b5089a052c00b808680570aa430b80f901c6))) (q (ReplayFast.packedGroup 2 0x8a003c009002a00f400c8005000e0364004800b001a1a4c7d8802f003e00ca006c005000e00340178030801b001c002802f00120004099801f1e8e023a005c2b7000e001401a80090016005c15d400b800a00240518127005e02d2003c007000a00040058e6903ae1302005c007000206cc0ad4007856e) (q (ReplayFast.packedGroup 1 0x1c004800b001a10ac21a874900810036003812302b200246ca8e15021a1ad46b180110035002e00380050856057c7828f691f0211fc4d5802b0052) (ReplayFast.packedGroup 0 0xe057c00180050002002478a80d1004d000e0048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21332 : (runProg 6 (evenMask 217) (s21332,get4 s21332 0) p21332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s21332 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4951 u26 26) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1132,(R Z5666 u106 106),Z1132,Z1132⟩,⟨Z2235,(R Z7030 u64 64),Z2235,Z2235⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u65 Z218 65),(R (R Z5110 u22 22) u29 29),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1403,(R (R (R Z5786 u62 62) u106 106) u124 124),Z1403,Z1403⟩,⟨(R u111 Z2490 111),(R Z7398 u16 16),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3707⟩,⟨⟨Z514,Z5294,Z514,Z514⟩,⟨Z1802,Z6122,Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z7723,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4096 u79 79)⟩,⟨⟨Z905,(R (R Z5452 u62 62) u91 91),Z905,Z905⟩,⟨(R Z2002 u47 47),Z6634,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2932 121),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4998 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,Z5694,Z1165,Z1165⟩,⟨(R (R Z2292 u106 106) u124 124),Z7119,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3390⟩,⟨⟨Z301,(R (R Z5151 u22 22) u106 106),Z301,Z301⟩,⟨(R u32 Z1559 32),(R Z5844 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2576,(R Z7453 u16 16),Z2576,Z2576⟩,Z3761⟩,⟨⟨(R u68 Z581 68),(R (R Z5334 u26 26) u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1848 68),Z6218,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z7848 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4184 u22 22) u62 62)⟩,⟨⟨(R Z969 u91 91),(R (R Z5497 u62 62) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2052,(R Z6733 u16 16),Z2052,Z2052⟩,(R u121 Z2981 121),Z4608⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5047 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1221,(R Z5722 u124 124),Z1221,Z1221⟩,⟨(R u14 Z2366 14),(R Z7191 u16 16),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3505⟩,⟨⟨(R u68 Z366 68),(R (R Z5180 u22 22) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5866 u62 62) u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2660,(R Z7477 u16 16),Z2660,Z2660⟩,Z3828⟩,⟨⟨(R u30 (R u14 Z662 14) 30),(R (R Z5375 u26 26) u106 106),(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6342 u16 16),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2836 117),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z5535 u29 29),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2080,(R Z6862 u64 64),Z2080,Z2080⟩,Z3072,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5082 u22 22) u26 26),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1335 u94 94),(R Z5770 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2465,(R Z7289 u64 64),Z2465,Z2465⟩,Z3641⟩,⟨⟨(R u65 Z427 65),(R Z5210 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨(R Z2713 u124 124),(R Z7642 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3880⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z5407 u26 26),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1961,Z6462,Z1961,Z1961⟩,Z2899,(R (R Z4416 u29 29) u62 62)⟩,⟨⟨(R u117 Z1069 117),(R Z5571 u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2189,(R Z6937 u16 16),Z2189,Z2189⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4909 u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z5670 u62 62) u106 106),Z1146,Z1146⟩,⟨Z2244,Z7048,Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u14 Z243 14),(R (R Z5114 u22 22) u29 29),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5802,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2495,(R Z7414 u16 16),Z2495,Z2495⟩,Z3716⟩,⟨⟨(R Z543 u91 91),(R (R Z5310 u62 62) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨Z2753,Z7792,Z2753,Z2753⟩,(R (R Z4116 u62 62) u79 79)⟩,⟨⟨Z914,(R (R Z5469 u91 91) u106 106),Z914,Z914⟩,⟨Z2010,Z6654,Z2010,Z2010⟩,(R u121 Z2937 121),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5010 u62 62) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1177,(R Z5700 u62 62),Z1177,Z1177⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7126,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3420⟩,⟨⟨(R Z329 u79 79),(R Z5159 u22 22),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1563 32),(R (R Z5850 u62 62) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2601,(R Z7457 u16 16),Z2601,Z2601⟩,Z3776⟩,⟨⟨(R u68 Z589 68),(R Z5352 u26 26),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1857 68),Z6246,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2808 53),Z4240⟩,⟨⟨(R u4 Z978 4),(R (R Z5501 u62 62) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2062,(R Z6763 u64 64),Z2062,Z2062⟩,(R u57 Z3002 57),Z4652⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5055 u79 79) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1231,(R Z5748 u62 62),Z1231,Z1231⟩,⟨Z2388,(R Z7196 u16 16),Z2388,Z2388⟩,Z3543⟩,⟨⟨(R u68 Z373 68),(R Z5186 u22 22),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1659,(R Z5871 u62 62),Z1659,Z1659⟩,⟨Z2665,(R (R Z7482 u16 16) u64 64),Z2665,Z2665⟩,Z3837⟩,⟨⟨(R u30 (R u14 Z672 14) 30),(R (R Z5381 u26 26) u106 106),(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,⟨Z1924,Z6382,Z1924,Z1924⟩,(R u117 Z2847 117),(R (R Z4361 u62 62) u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5544 u29 29) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6883 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z3078 u64 64),(R Z4714 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5087 u22 22) u26 26),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1339 u94 94),(R Z5774 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z7299 u16 16),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,Z3649⟩,⟨⟨Z440,(R (R Z5233 u29 29) u62 62),Z440,Z440⟩,⟨(R Z1762 u106 106),Z6022,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2717 u124 124),(R Z7677 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3884⟩,⟨⟨(R u1 Z825 1),(R Z5414 u26 26),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1969,Z6486,Z1969,Z1969⟩,Z2903,Z4480⟩,⟨⟨Z1108,(R (R Z5579 u29 29) u62 62),Z1108,Z1108⟩,⟨(R Z2212 u47 47),(R Z6942 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3244,(R (R (R Z4918 u22 22) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4970 u29 29) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z5675,Z1155,Z1155⟩,⟨Z2254,(R Z7071 u16 16),Z2254,Z2254⟩,Z3351⟩,⟨⟨(R Z276 u78 78),(R Z5131 u22 22),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1487,(R Z5809 u62 62),Z1487,Z1487⟩,⟨Z2500,(R Z7429 u16 16),Z2500,Z2500⟩,Z3724⟩,⟨⟨(R u4 Z548 4),(R (R Z5320 u26 26) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1822 4),(R Z6174 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2780 117),(R Z7822 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4126 u22 22) u26 26)⟩,⟨⟨Z930,(R (R Z5478 u91 91) u124 124),Z930,Z930⟩,⟨(R u111 Z2021 111),Z6674,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2944 121),(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5018 u79 79) u106 106) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,(R Z5707 u62 62),Z1181,Z1181⟩,⟨(R u111 (R u109 Z2332 109) 111),(R Z7166 u64 64),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3463⟩,⟨⟨(R u4 Z335 4),(R Z5172 u22 22),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1573,Z5856,Z1573,Z1573⟩,⟨Z2611,(R Z7463 u16 16),Z2611,Z2611⟩,Z3789⟩,⟨⟨(R u109 Z644 109),(R Z5359 u26 26),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u68 Z1863 68),(R Z6302 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2818 53),(R Z4280 u26 26)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5506 u62 62) u91 91) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2070,(R Z6782 u16 16),Z2070,Z2070⟩,(R u57 Z3012 57),(R Z4668 u62 62)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5066 u22 22),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1268 121),(R Z5755 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z7226 u64 64),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3585⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5190 u22 22) u62 62) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z7574,Z2671,Z2671⟩,Z3860⟩,⟨⟨Z722,(R (R Z5387 u26 26) u124 124),Z722,Z722⟩,⟨Z1942,Z6414,Z1942,Z1942⟩,(R Z2880 u64 64),(R Z4366 u91 91)⟩,⟨⟨(R u117 Z1053 117),(R Z5552 u29 29),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6908,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z3205 u125 125),(R (R Z4722 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5098 u22 22) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1347,(R Z5778 u106 106),Z1347,Z1347⟩,⟨(R u111 Z2482 111),(R Z7303 u16 16),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3675⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5251,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1773,Z6066,Z1773,Z1773⟩,⟨(R u53 Z2736 53),Z7700,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4052 u22 22) u79 79)⟩,⟨⟨(R u65 Z854 65),(R (R Z5419 u29 29) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,Z6510,Z1973,Z1973⟩,Z2907,(R Z4506 u62 62)⟩,⟨⟨Z1121,(R Z5583 u29 29),Z1121,Z1121⟩,⟨(R u111 Z2220 111),(R Z6970 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u111 Z3256 111),(R (R Z4935 u62 62) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4978 u29 29) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z5679,Z1160,Z1160⟩,⟨Z2268,(R Z7077 u16 16),Z2268,Z2268⟩,Z3359⟩,⟨⟨Z281,(R (R Z5136 u22 22) u62 62),Z281,Z281⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5815 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7439 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3732⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5325 u26 26) u62 62) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1834 4),Z6198,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),(R Z7836 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4174 u22 22)⟩,⟨⟨Z941,(R (R Z5492 u62 62) u91 91),Z941,Z941⟩,⟨Z2033,(R Z6698 u64 64),Z2033,Z2033⟩,(R u57 Z2949 57),(R (R Z4584 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5027 u62 62) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1205 u22 22),(R (R Z5715 u62 62) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,Z7183,Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u4 Z347 4),(R (R Z5176 u22 22) u62 62),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5862 u62 62),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2639,(R Z7470 u16 16),Z2639,Z2639⟩,Z3809⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R Z5369 u26 26),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨(R u117 Z1903 117),(R Z6322 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2822 53),(R (R Z4303 u26 26) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z5523 u29 29),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2076,(R Z6789 u16 16),Z2076,Z2076⟩,(R u121 Z3036 121),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5074 u22 22) u26 26) u29 29),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1280 121),(R (R Z5759 u62 62) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7261,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R (R Z5198 u26 26) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨Z2691,Z7601,Z2691,Z2691⟩,Z3864⟩,⟨⟨(R Z731 u47 47),(R (R Z5400 u26 26) u124 124),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1952,Z6434,Z1952,Z1952⟩,Z2893,(R Z4398 u29 29)⟩,⟨⟨(R u117 Z1062 117),(R Z5567 u29 29),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2151,Z6928,Z2151,Z2151⟩,(R (R Z3209 u94 94) u125 125),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5103 u22 22) u29 29),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1366,(R Z5782 u106 106),Z1366,Z1366⟩,⟨(R u111 Z2486 111),Z7366,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3688⟩,⟨⟨Z493,(R Z5270 u106 106),Z493,Z493⟩,⟨Z1787,Z6102,Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z7708,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4076 u79 79)⟩,⟨⟨Z895,(R (R Z5444 u91 91) u106 106),Z895,Z895⟩,⟨Z1977,Z6594,Z1977,Z1977⟩,Z2911,(R Z4548 u62 62)⟩,⟨⟨(R Z1126 u94 94),(R Z5660 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2230,Z7005,Z2230,Z2230⟩,Z3293,(R (R (R Z4942 u26 26) u79 79) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4952 u29 29) u79 79) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R Z5667 u106 106),Z1134,Z1134⟩,⟨Z2239,(R Z7033 u64 64),Z2239,Z2239⟩,(R Z3314 u96 96)⟩,⟨⟨(R u65 Z219 65),(R (R Z5111 u22 22) u29 29),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1418 u26 26),(R (R Z5787 u106 106) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2492,(R Z7400 u16 16),Z2492,Z2492⟩,Z3708⟩,⟨⟨Z515,(R Z5295 u124 124),Z515,Z515⟩,⟨Z1808,Z6126,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z7726 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4104 u79 79)⟩,⟨⟨Z908,(R Z5460 u91 91),Z908,Z908⟩,⟨(R Z2003 u47 47),Z6638,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2933 121),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4999 u79 79) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1166,(R Z5695 u124 124),Z1166,Z1166⟩,⟨(R Z2293 u124 124),Z7120,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3412⟩,⟨⟨Z303,(R (R (R Z5155 u22 22) u62 62) u106 106),Z303,Z303⟩,⟨(R u32 Z1560 32),(R Z5845 u62 62),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2581,(R Z7454 u16 16),Z2581,Z2581⟩,Z3762⟩,⟨⟨(R u68 Z583 68),(R (R Z5335 u26 26) u29 29),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1851 68),Z6226,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),(R Z7851 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4190 u26 26)⟩,⟨⟨Z970,(R Z5498 u91 91),Z970,Z970⟩,⟨Z2056,(R Z6747 u64 64),Z2056,Z2056⟩,Z2999,(R Z4614 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5049 u62 62) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1224,(R Z5723 u62 62),Z1224,Z1224⟩,⟨(R u109 Z2376 109),(R Z7193 u16 16),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3506⟩,⟨⟨(R u68 Z367 68),(R (R Z5181 u22 22) u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1611 32),(R Z5867 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,(R (R Z7478 u16 16) u64 64),Z2661,Z2661⟩,Z3829⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R (R Z5376 u26 26) u106 106),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨(R u117 Z1913 117),(R (R Z6346 u16 16) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2843 117),(R Z4344 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z5537 u29 29),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2081,(R Z6873 u64 64),Z2081,Z2081⟩,(R Z3073 u64 64),(R Z4704 u62 62)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5084 u22 22) u26 26),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1336 u94 94),(R (R Z5771 u106 106) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7292 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3642⟩,⟨⟨(R u65 Z428 65),(R Z5218 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R Z2714 u124 124),Z7656,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3881⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5408 u26 26),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1965,Z6466,Z1965,Z1965⟩,Z2900,(R Z4418 u29 29)⟩,⟨⟨Z1070,(R Z5572 u29 29),Z1070,Z1070⟩,⟨Z2198,(R Z6938 u16 16),Z2198,Z2198⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4914 u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4964 u62 62) u79 79) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,(R Z5671 u106 106),Z1151,Z1151⟩,⟨Z2245,(R Z7052 u64 64),Z2245,Z2245⟩,Z3337⟩,⟨⟨(R Z251 u22 22),(R Z5127 u22 22),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5804 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2496,(R Z7423 u16 16),Z2496,Z2496⟩,Z3719⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5312 u62 62),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1816,Z6154,Z1816,Z1816⟩,⟨(R u53 Z2754 53),(R Z7807 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4118 u79 79)⟩,⟨⟨Z915,(R (R (R Z5471 u62 62) u91 91) u106 106),Z915,Z915⟩,⟨(R u111 Z2011 111),Z6658,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u121 Z2938 121),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5012 u79 79) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,(R Z5702 u124 124),Z1178,Z1178⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7127 u64 64),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3422⟩,⟨⟨(R Z332 u79 79),(R Z5161 u22 22),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1570,(R Z5851 u124 124),Z1570,Z1570⟩,⟨Z2602,(R Z7459 u16 16),Z2602,Z2602⟩,Z3778⟩,⟨⟨(R u68 Z590 68),(R (R Z5353 u26 26) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1859 68),Z6286,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2809 53),Z4252⟩,⟨⟨(R u4 Z980 4),(R (R Z5503 u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2064,(R Z6764 u16 16),Z2064,Z2064⟩,(R u57 Z3003 57),Z4656⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5056 u62 62) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1232 u96 96),(R (R Z5750 u62 62) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7197 u16 16),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3550⟩,⟨⟨(R u68 Z377 68),(R (R Z5187 u22 22) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u1 Z1663 1),(R (R Z5872 u62 62) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R (R Z7485 u16 16) u64 64),Z2666,Z2666⟩,Z3854⟩,⟨⟨Z716,(R Z5383 u26 26),Z716,Z716⟩,⟨Z1935,Z6394,Z1935,Z1935⟩,(R u117 Z2848 117),(R (R Z4362 u62 62) u91 91)⟩,⟨⟨Z1023,(R (R Z5546 u29 29) u106 106),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6886 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4716 u62 62)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5090 u22 22) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1340 u94 94),(R Z5775 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z7300 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3651⟩,⟨⟨(R Z464 u26 26),(R Z5234 u29 29),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1763 u106 106),Z6034,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2718 u124 124),(R Z7681 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3885⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5415 u26 26) u62 62) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1970,(R Z6490 u64 64),Z1970,Z1970⟩,Z2904,Z4492⟩,⟨⟨Z1114,(R Z5580 u29 29),Z1114,Z1114⟩,⟨(R Z2214 u47 47),(R (R Z6945 u16 16) u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u111 Z3245 111),(R (R (R Z4919 u22 22) u62 62) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4974 u29 29) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,Z5676,Z1156,Z1156⟩,⟨Z2256,(R Z7073 u16 16),Z2256,Z2256⟩,Z3353⟩,⟨⟨Z277,(R Z5132 u22 22),Z277,Z277⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5811 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2506,(R Z7430 u16 16),Z2506,Z2506⟩,Z3725⟩,⟨⟨(R u4 Z555 4),(R (R Z5321 u26 26) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1825 4),Z6178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2781 117),(R Z7826 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R (R Z4130 u22 22) u91 91)⟩,⟨⟨Z935,(R (R Z5479 u62 62) u91 91),Z935,Z935⟩,⟨Z2026,Z6682,Z2026,Z2026⟩,(R (R u121 Z2945 121) u125 125),(R (R Z4579 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5019 u62 62) u79 79) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,(R Z5708 u106 106),Z1182,Z1182⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z7169 u64 64),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3464⟩,⟨⟨(R u4 Z340 4),(R Z5173 u22 22),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1594,Z5859,Z1594,Z1594⟩,⟨Z2623,(R Z7464 u16 16),Z2623,Z2623⟩,Z3791⟩,⟨⟨(R u109 Z645 109),(R (R Z5360 u26 26) u124 124),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u68 Z1864 68),(R Z6306 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2819 53),(R Z4288 u26 26)⟩,⟨⟨(R u4 Z989 4),(R (R Z5508 u62 62) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2071,(R Z6784 u16 16),Z2071,Z2071⟩,(R u57 Z3013 57),Z4672⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5067 u22 22),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),(R Z5756 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2432 111),(R Z7237 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3613⟩,⟨⟨(R u1 Z395 1),(R (R Z5191 u22 22) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1703 65),Z5966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z7577 u64 64),Z2674,Z2674⟩,Z3861⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z5397 u26 26),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1945,Z6418,Z1945,Z1945⟩,(R Z2881 u64 64),(R Z4368 u91 91)⟩,⟨⟨(R u117 Z1056 117),(R Z5554 u29 29),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2138,Z6913,Z2138,Z2138⟩,(R (R Z3206 u94 94) u125 125),(R (R Z4723 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5099 u22 22) u91 91) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1349,(R Z5779 u106 106),Z1349,Z1349⟩,⟨(R u111 Z2483 111),(R (R Z7306 u16 16) u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3680⟩,⟨⟨(R Z490 u106 106),Z5254,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1776,Z6078,Z1776,Z1776⟩,⟨(R u117 Z2737 117),Z7701,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4056 u79 79)⟩,⟨⟨Z864,(R (R Z5424 u29 29) u91 91),Z864,Z864⟩,⟨Z1974,Z6514,Z1974,Z1974⟩,Z2908,(R Z4508 u62 62)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5584 u29 29) u62 62) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u111 Z2221 111),Z6978,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u111 Z3257 111),(R Z4936 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4991 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z5690 u124 124),Z1161,Z1161⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7078 u16 16),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3375⟩,⟨⟨Z289,(R Z5137 u22 22),Z289,Z289⟩,⟨(R Z1499 u125 125),(R Z5816 u62 62),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7440 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩,⟨⟨(R u68 Z574 68),(R (R Z5326 u26 26) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1836 4),Z6202,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),(R Z7839 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4176 u22 22)⟩,⟨⟨(R Z964 u91 91),(R Z5494 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2034,(R Z6710 u64 64),Z2034,Z2034⟩,(R u57 Z2954 57),(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5039 u79 79) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1209,Z5719,Z1209,Z1209⟩,⟨Z2359,Z7184,Z2359,Z2359⟩,Z3491⟩,⟨⟨(R u4 Z353 4),(R Z5177 u22 22),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5863 u124 124),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2648,(R (R Z7473 u16 16) u64 64),Z2648,Z2648⟩,Z3823⟩,⟨⟨(R u14 Z659 14),(R (R Z5370 u26 26) u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6326 u16 16),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2833 117),(R (R Z4306 u26 26) u62 62)⟩,⟨⟨(R u68 Z1004 68),(R Z5525 u29 29),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2077,(R (R Z6792 u16 16) u64 64),Z2077,Z2077⟩,(R u121 Z3037 121),(R Z4686 u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5076 u22 22) u26 26),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1317,(R Z5760 u106 106),Z1317,Z1317⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z7264 u64 64),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3633⟩,⟨⟨(R u65 Z421 65),(R Z5201 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨Z2693,(R Z7604 u64 64),Z2693,Z2693⟩,Z3866⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5401 u26 26) u62 62),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,Z2894,(R Z4406 u29 29)⟩,⟨⟨(R u117 Z1064 117),(R Z5568 u29 29),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2154,(R Z6933 u16 16),Z2154,Z2154⟩,Z3211,(R Z4730 u62 62)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5105 u22 22) u29 29) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1367,(R (R Z5783 u106 106) u124 124),Z1367,Z1367⟩,⟨(R u111 Z2487 111),(R Z7369 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3689⟩,⟨⟨Z500,(R Z5273 u106 106),Z500,Z500⟩,⟨Z1789,(R Z6110 u16 16),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z7711 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4080 u79 79)⟩,⟨⟨Z897,(R Z5445 u91 91),Z897,Z897⟩,⟨Z1984,Z6610,Z1984,Z1984⟩,(R u57 Z2928 57),Z4552⟩,⟨⟨(R Z1127 u94 94),(R Z5661 u62 62),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u111 Z2232 111),(R Z7015 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3298,(R (R Z4948 u26 26) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4959 u79 79) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R Z5668 u106 106),Z1135,Z1135⟩,⟨Z2242,(R Z7036 u64 64),Z2242,Z2242⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z225,(R (R (R Z5112 u22 22) u29 29) u124 124),Z225,Z225⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5788 u62 62) u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2493,(R Z7402 u16 16),Z2493,Z2493⟩,Z3710⟩,⟨⟨Z517,(R Z5305 u62 62),Z517,Z517⟩,⟨Z1813,Z6142,Z1813,Z1813⟩,⟨(R u117 Z2751 117),Z7728,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4108 u79 79)⟩,⟨⟨Z911,(R Z5463 u91 91),Z911,Z911⟩,⟨Z2007,Z6646,Z2007,Z2007⟩,(R u121 Z2934 121),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5000 u62 62) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1169,Z5698,Z1169,Z1169⟩,⟨(R (R Z2294 u106 106) u124 124),Z7123,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3415⟩,⟨⟨Z310,(R (R Z5156 u22 22) u106 106),Z310,Z310⟩,⟨(R u32 Z1561 32),(R Z5847 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2582,(R Z7455 u16 16),Z2582,Z2582⟩,Z3763⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5338 u26 26) u29 29) u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1853 68),(R Z6230 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2806,Z4228⟩,⟨⟨(R u4 Z973 4),(R Z5499 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2059,(R Z6749 u16 16),Z2059,Z2059⟩,(R u57 Z3000 57),(R Z4616 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5052 u62 62) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1229 u96 96),(R Z5735 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u109 Z2377 109),(R Z7194 u16 16),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3540⟩,⟨⟨(R u68 Z371 68),(R Z5182 u22 22),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5868 u62 62),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2662,(R Z7479 u16 16),Z2662,Z2662⟩,Z3830⟩,⟨⟨(R u14 Z670 14),(R (R Z5378 u26 26) u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6350,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2844 117),(R Z4354 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5538 u29 29),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2082,(R Z6877 u64 64),Z2082,Z2082⟩,(R Z3074 u64 64),Z4708⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5085 u22 22) u26 26) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1337 u94 94),(R (R Z5772 u62 62) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2476 u16 16) u47 47),(R Z7296 u16 16),(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,Z3644⟩,⟨⟨(R u65 Z430 65),(R Z5221 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1760 u106 106),Z6010,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2715,(R Z7666 u64 64),Z2715,Z2715⟩,Z3882⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5409 u26 26) u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1966,Z6470,Z1966,Z1966⟩,Z2901,Z4472⟩,⟨⟨Z1103,(R Z5577 u29 29),Z1103,Z1103⟩,⟨Z2199,(R Z6940 u16 16),Z2199,Z2199⟩,(R Z3237 u47 47),(R (R Z4915 u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4965 u79 79) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,Z5673,Z1152,Z1152⟩,⟨Z2246,(R Z7053 u16 16),Z2246,Z2246⟩,Z3339⟩,⟨⟨Z264,(R (R Z5128 u22 22) u106 106),Z264,Z264⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5805 u62 62),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2497,(R Z7425 u16 16),Z2497,Z2497⟩,Z3721⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5316 u26 26) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨(R u53 Z2756 53),(R Z7814 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4120 u79 79)⟩,⟨⟨Z917,(R Z5475 u91 91),Z917,Z917⟩,⟨(R u111 Z2012 111),Z6666,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z2942 121),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5014 u79 79) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,(R Z5703 u62 62),Z1179,Z1179⟩,⟨(R u109 Z2328 109),(R Z7144 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3427⟩,⟨⟨(R Z333 u79 79),(R (R Z5162 u22 22) u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1571,(R Z5852 u62 62),Z1571,Z1571⟩,⟨Z2607,(R (R Z7460 u16 16) u64 64),Z2607,Z2607⟩,Z3780⟩,⟨⟨(R u68 Z592 68),(R Z5354 u26 26),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1860 68),(R Z6294 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2810 53),(R (R Z4258 u26 26) u29 29)⟩,⟨⟨(R u4 Z982 4),(R (R Z5504 u62 62) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2066,(R Z6778 u64 64),Z2066,Z2066⟩,(R u57 Z3010 57),(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5059 u22 22) u29 29),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1233 u96 96),(R Z5752 u62 62),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R Z7198 u16 16),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3575⟩,⟨⟨(R u68 Z378 68),(R (R Z5188 u22 22) u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z1689 65),Z5954,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R (R Z7488 u16 16) u64 64),Z2667,Z2667⟩,Z3858⟩,⟨⟨Z717,(R Z5384 u26 26),Z717,Z717⟩,⟨Z1937,(R Z6398 u64 64),Z1937,Z1937⟩,Z2859,(R (R Z4363 u62 62) u91 91)⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z5548 u29 29) u106 106) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2125 121),(R Z6900 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3196,Z4720⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5095 u22 22) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1344,(R (R Z5776 u106 106) u124 124),Z1344,Z1344⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7301 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3671⟩,⟨⟨Z469,Z5247,Z469,Z469⟩,⟨(R Z1764 u106 106),(R Z6042 u16 16),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7684 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3886⟩,⟨⟨(R u65 Z849 65),(R (R Z5416 u26 26) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,Z6498,Z1971,Z1971⟩,Z2905,Z4496⟩,⟨⟨Z1115,(R (R Z5581 u29 29) u124 124),Z1115,Z1115⟩,⟨(R Z2215 u47 47),(R Z6958 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3246,(R (R Z4923 u29 29) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4976 u29 29) u79 79) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,(R Z5677 u124 124),Z1157,Z1157⟩,⟨Z2258,(R Z7075 u16 16),Z2258,Z2258⟩,Z3355⟩,⟨⟨(R Z279 u78 78),(R Z5134 u22 22),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5812 u62 62),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7433 u16 16) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3727⟩,⟨⟨(R u4 Z560 4),(R (R Z5323 u26 26) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1831 4),Z6186,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2782 117),(R Z7832 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4166 u22 22)⟩,⟨⟨Z938,(R Z5488 u91 91),Z938,Z938⟩,⟨Z2030,(R Z6686 u64 64),Z2030,Z2030⟩,Z2946,(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5020 u79 79) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1191 32),(R Z5710 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7172 u64 64),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3465⟩,⟨⟨(R u4 Z341 4),(R Z5174 u22 22),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5860 u62 62) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2634,(R (R Z7467 u16 16) u64 64),Z2634,Z2634⟩,Z3799⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5362 u26 26),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u53 Z1874 53),(R Z6314 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),(R Z4290 u26 26)⟩,⟨⟨(R u4 Z990 4),(R Z5521 u29 29),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2072,(R Z6787 u16 16),Z2072,Z2072⟩,(R u57 Z3014 57),Z4676⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5071 u22 22) u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),(R Z5757 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2433 111),(R Z7247 u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5192 u22 22) u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z5970 u16 16),Z1706,Z1706⟩,⟨Z2677,Z7579,Z2677,Z2677⟩,Z3862⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z5398 u26 26),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1949,Z6426,Z1949,Z1949⟩,(R Z2883 u64 64),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5557 u29 29) u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2147,(R Z6916 u64 64),Z2147,Z2147⟩,(R (R Z3207 u94 94) u125 125),(R (R Z4724 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5100 u22 22) u62 62) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1358,(R (R Z5780 u106 106) u124 124),Z1358,Z1358⟩,⟨(R u111 Z2484 111),(R Z7342 u64 64),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3684⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5255 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1779,Z6094,Z1779,Z1779⟩,⟨(R u117 Z2738 117),(R Z7704 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4060 u26 26) u79 79)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5429 u29 29) u62 62) u91 91),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1975,Z6526,Z1975,Z1975⟩,Z2909,Z4512⟩,⟨⟨(R Z1124 u94 94),(R (R Z5586 u29 29) u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u111 Z2226 111),(R Z6981 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3259 u125 125),(R (R (R Z4937 u26 26) u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4992 u79 79) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1163,(R Z5691 u62 62),Z1163,Z1163⟩,⟨(R Z2290 u106 106),(R (R Z7081 u16 16) u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3382⟩,⟨⟨Z290,(R Z5142 u22 22),Z290,Z290⟩,⟨Z1553,(R Z5840 u124 124),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7442 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3758⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5330 u26 26) u29 29) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),Z7844,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4178 u22 22) u124 124)⟩,⟨⟨Z966,(R Z5495 u91 91),Z966,Z966⟩,⟨Z2038,(R Z6716 u16 16),Z2038,Z2038⟩,(R u121 Z2977 121),Z4600⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5040 u62 62) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1211,Z5720,Z1211,Z1211⟩,⟨(R u14 Z2361 14),(R Z7189 u16 16),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3495⟩,⟨⟨(R u68 Z361 68),(R Z5178 u22 22),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5864 u62 62),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2649,(R Z7474 u16 16),Z2649,Z2649⟩,Z3826⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z5372 u26 26),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨(R u117 Z1907 117),(R Z6330 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2834 117),(R (R Z4308 u26 26) u62 62)⟩,⟨⟨(R u68 Z1006 68),(R Z5527 u29 29),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2078,(R Z6828 u64 64),Z2078,Z2078⟩,(R u121 Z3039 121),(R Z4688 u62 62)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5078 u22 22) u26 26) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1328,(R Z5768 u106 106),Z1328,Z1328⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7279,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3637⟩,⟨⟨(R u65 Z422 65),(R (R Z5205 u26 26) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨Z2699,Z7619,Z2699,Z2699⟩,Z3868⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5402 u26 26),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1957,(R Z6446 u64 64),Z1957,Z1957⟩,Z2895,(R (R Z4410 u29 29) u124 124)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5569 u29 29) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2157,(R Z6934 u16 16),Z2157,Z2157⟩,(R (R Z3232 u47 47) u64 64),(R Z4732 u62 62)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5108 u22 22) u29 29),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1394,(R (R Z5784 u62 62) u106 106),Z1394,Z1394⟩,⟨(R u111 Z2488 111),(R Z7391 u64 64),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3691⟩,⟨⟨Z506,(R (R Z5275 u62 62) u106 106),Z506,Z506⟩,⟨Z1790,Z6114,Z1790,Z1790⟩,⟨(R u117 Z2744 117),(R Z7717 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4084 u79 79) u106 106)⟩,⟨⟨Z899,(R Z5448 u91 91),Z899,Z899⟩,⟨(R Z1998 u47 47),(R Z6626 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2929 57),(R Z4554 u106 106)⟩,⟨⟨(R Z1128 u94 94),(R Z5663 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 Z2233 111),(R Z7021 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3304,(R (R (R Z4949 u26 26) u79 79) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4962 u79 79) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,(R (R Z5669 u106 106) u124 124),Z1137,Z1137⟩,⟨Z2243,(R Z7038 u16 16),Z2243,Z2243⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z228,(R (R (R Z5113 u22 22) u29 29) u62 62),Z228,Z228⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5800 u62 62),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2494,(R (R Z7410 u16 16) u64 64),Z2494,Z2494⟩,Z3712⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5308 u62 62),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1814,Z6146,Z1814,Z1814⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7729 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R (R Z4112 u79 79) u124 124)⟩,⟨⟨Z913,(R (R Z5466 u91 91) u106 106),Z913,Z913⟩,⟨(R u111 Z2008 111),(R Z6650 u64 64),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u121 Z2936 121),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5008 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,(R Z5699 u124 124),Z1176,Z1176⟩,⟨(R u111 (R u109 Z2322 109) 111),Z7124,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3417⟩,⟨⟨(R Z328 u79 79),(R Z5158 u22 22),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1562 32),(R Z5848 u62 62),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2585,(R Z7456 u16 16),Z2585,Z2585⟩,Z3775⟩,⟨⟨(R u68 Z587 68),(R (R Z5339 u26 26) u29 29),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1854 68),(R Z6234 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2807 53),Z4236⟩,⟨⟨(R u4 Z976 4),(R (R Z5500 u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2060,Z6759,Z2060,Z2060⟩,(R u57 Z3001 57),Z4620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5054 u62 62) u79 79) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1230 u96 96),(R Z5745 u62 62),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u109 Z2382 109),(R Z7195 u16 16),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3542⟩,⟨⟨(R u68 Z372 68),(R Z5183 u22 22),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5869 u62 62) u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2663,(R Z7481 u16 16),Z2663,Z2663⟩,Z3835⟩,⟨⟨(R u30 (R u14 Z671 14) 30),(R (R (R Z5379 u26 26) u106 106) u124 124),(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6358,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2845 117),(R Z4356 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5540 u29 29) u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2086 57),(R Z6880 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3075 u64 64),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5086 u22 22) u26 26) u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1338,(R Z5773 u106 106),Z1338,Z1338⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z7298 u16 16),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,Z3647⟩,⟨⟨(R u65 Z431 65),(R Z5228 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨(R Z2716 u124 124),(R Z7672 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R (R Z5412 u26 26) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,Z6474,Z1968,Z1968⟩,Z2902,(R Z4476 u106 106)⟩,⟨⟨Z1105,(R (R Z5578 u29 29) u124 124),Z1105,Z1105⟩,⟨(R Z2210 u47 47),(R Z6941 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u111 Z3243 111),(R (R Z4917 u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4969 u29 29) u79 79) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z5674,Z1154,Z1154⟩,⟨Z2248,(R Z7067 u64 64),Z2248,Z2248⟩,Z3341⟩,⟨⟨(R Z275 u78 78),(R Z5129 u22 22),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1485,(R Z5808 u124 124),Z1485,Z1485⟩,⟨Z2499,(R Z7428 u16 16),Z2499,Z2499⟩,Z3722⟩,⟨⟨Z546,(R (R (R Z5317 u26 26) u91 91) u106 106),Z546,Z546⟩,⟨Z1818,(R Z6166 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z7819,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4124 u22 22)⟩,⟨⟨Z924,(R Z5477 u91 91),Z924,Z924⟩,⟨(R u111 Z2014 111),(R Z6670 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2943 121),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5015 u79 79) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,(R (R Z5705 u62 62) u124 124),Z1180,Z1180⟩,⟨(R u109 Z2330 109),(R Z7162 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3430⟩,⟨⟨Z334,(R (R Z5163 u22 22) u62 62),Z334,Z334⟩,⟨Z1572,(R Z5855 u62 62),Z1572,Z1572⟩,⟨Z2608,(R Z7462 u16 16),Z2608,Z2608⟩,Z3784⟩,⟨⟨Z599,(R Z5356 u26 26),Z599,Z599⟩,⟨(R u68 Z1862 68),(R Z6298 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2817 53),(R (R Z4274 u26 26) u106 106)⟩,⟨⟨(R u4 Z986 4),(R Z5505 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2068,(R Z6781 u16 16),Z2068,Z2068⟩,(R u57 Z3011 57),(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5061 u22 22),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1234 u96 96),(R Z5754 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z7201 u16 16) u64 64),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3577⟩,⟨⟨(R u68 Z379 68),(R Z5189 u22 22),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7511 u64 64),Z2668,Z2668⟩,Z3859⟩,⟨⟨Z719,(R Z5386 u26 26),Z719,Z719⟩,⟨Z1939,Z6402,Z1939,Z1939⟩,Z2878,(R (R Z4364 u62 62) u91 91)⟩,⟨⟨(R u53 Z1039 53),(R (R (R Z5549 u29 29) u62 62) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6902 u16 16),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3198,(R (R Z4721 u62 62) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5096 u22 22) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1346,(R (R Z5777 u62 62) u106 106),Z1346,Z1346⟩,⟨(R u111 Z2481 111),(R Z7302 u16 16),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3674⟩,⟨⟨(R Z487 u78 78),Z5249,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z7687 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3970⟩,⟨⟨(R u65 Z851 65),(R (R Z5417 u26 26) u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,Z6502,Z1972,Z1972⟩,Z2906,(R Z4504 u124 124)⟩,⟨⟨Z1118,(R (R Z5582 u29 29) u62 62),Z1118,Z1118⟩,⟨(R u111 Z2216 111),Z6967,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u111 Z3247 111),(R Z4930 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4977 u29 29) u62 62) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R Z5678 u62 62),Z1158,Z1158⟩,⟨Z2264,(R Z7076 u16 16),Z2264,Z2264⟩,Z3357⟩,⟨⟨(R Z280 u78 78),(R (R Z5135 u22 22) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5814 u62 62) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7435 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3729⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5324 u26 26) u91 91) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1833 4),Z6190,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2783 117),Z7833,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4168 u22 22)⟩,⟨⟨Z940,(R Z5490 u91 91),Z940,Z940⟩,⟨Z2032,Z6694,Z2032,Z2032⟩,(R u57 Z2948 57),(R (R Z4582 u62 62) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5026 u79 79) u124 124),Z88,Z88⟩,⟨(R u32 Z1202 32),(R (R Z5714 u106 106) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7173 u16 16),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3467⟩,⟨⟨(R u4 Z346 4),(R (R Z5175 u22 22) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5861 u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2635,(R Z7469 u16 16),Z2635,Z2635⟩,Z3806⟩,⟨⟨(R u14 Z657 14),(R Z5366 u26 26),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u117 Z1900 117),(R Z6318 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2821 53),(R (R Z4302 u26 26) u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z5522 u29 29) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2073,(R Z6788 u16 16),Z2073,Z2073⟩,(R u57 Z3015 57),Z4680⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5073 u22 22) u26 26) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1279 121),(R (R Z5758 u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7259,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3619⟩,⟨⟨(R u65 Z415 65),(R (R Z5194 u26 26) u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨Z2679,(R Z7587 u64 64),Z2679,Z2679⟩,Z3863⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z5399 u26 26),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,Z2890,(R Z4386 u29 29)⟩,⟨⟨(R u117 Z1059 117),(R Z5566 u29 29),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2149,(R Z6917 u16 16),Z2149,Z2149⟩,(R (R Z3208 u94 94) u125 125),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5101 u22 22) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1364,(R (R Z5781 u62 62) u106 106),Z1364,Z1364⟩,⟨(R u111 Z2485 111),(R Z7352 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3686⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5261,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1782,(R Z6098 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z7707,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4066 u29 29) u79 79)⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R (R Z5430 u29 29) u91 91),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,⟨Z1976,(R Z6530 u64 64),Z1976,Z1976⟩,Z2910,Z4520⟩,⟨⟨Z1125,Z5654,Z1125,Z1125⟩,⟨(R u111 Z2228 111),(R Z6991 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3292,(R (R (R Z4938 u26 26) u29 29) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4993 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1164,Z5693,Z1164,Z1164⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7117 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3386⟩,⟨⟨Z295,(R (R Z5150 u22 22) u106 106),Z295,Z295⟩,⟨(R u32 Z1558 32),Z5843,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7443 u16 16) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3760⟩,⟨⟨(R u68 Z580 68),(R (R Z5333 u26 26) u29 29),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1838 4),Z6214,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7845 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4182 u22 22) u62 62)⟩,⟨⟨(R Z967 u91 91),(R (R Z5496 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2044,(R Z6730 u64 64),Z2044,Z2044⟩,(R u121 Z2979 121),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5045 u62 62) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1212,Z5721,Z1212,Z1212⟩,⟨(R u14 Z2363 14),(R Z7190 u16 16),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3498⟩,⟨⟨(R u68 Z365 68),(R Z5179 u22 22),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5865,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2659,(R Z7475 u16 16),Z2659,Z2659⟩,Z3827⟩,⟨⟨(R u14 Z661 14),(R (R Z5373 u26 26) u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u117 Z1909 117),(R Z6334 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2835 117),(R (R Z4314 u29 29) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R Z5528 u29 29),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2079,(R Z6838 u64 64),Z2079,Z2079⟩,(R (R Z3050 u91 91) u124 124),Z4696⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5081 u22 22) u26 26),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1329,(R Z5769 u106 106),Z1329,Z1329⟩,⟨Z2454,(R Z7282 u64 64),Z2454,Z2454⟩,Z3639⟩,⟨⟨(R u65 Z424 65),(R (R Z5208 u29 29) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,Z5998,Z1738,Z1738⟩,⟨Z2704,(R Z7626 u64 64),Z2704,Z2704⟩,Z3875⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5405 u26 26) u124 124),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1959,Z6458,Z1959,Z1959⟩,Z2896,(R (R Z4414 u29 29) u62 62)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5570 u29 29) u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2160,(R Z6935 u16 16),Z2160,Z2160⟩,(R Z3233 u64 64),(R (R (R Z4906 u22 22) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5109 u22 22) u29 29),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1401 32),(R Z5785 u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2489 111),(R Z7394 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3692⟩,⟨⟨Z512,(R Z5283 u62 62),Z512,Z512⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u117 Z2745 117),(R Z7722 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4088 u79 79)⟩,⟨⟨Z901,(R Z5450 u91 91),Z901,Z901⟩,⟨(R Z2001 u47 47),Z6630,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2930 121),(R Z4556 u106 106)⟩,⟨⟨Z1129,(R Z5665 u106 106),Z1129,Z1129⟩,⟨(R u111 Z2234 111),Z7023,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R (R Z3312 u96 96) u124 124),(R (R (R Z4950 u26 26) u62 62) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21332 ok21332)
