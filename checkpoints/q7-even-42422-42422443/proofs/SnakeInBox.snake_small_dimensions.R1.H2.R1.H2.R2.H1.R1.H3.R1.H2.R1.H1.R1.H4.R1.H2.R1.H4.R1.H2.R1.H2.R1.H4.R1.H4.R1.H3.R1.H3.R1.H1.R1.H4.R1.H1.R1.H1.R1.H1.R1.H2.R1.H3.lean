import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36436 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277113) (lf 7674737335355692335136) (lf 155653)) (node (lf 15637749927) (lf 1117004866700378188) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 1135020364117164084) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642281) (lf 14496325720) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3506533) (lf 990910677089189936) (lf 1006739467)) (node (lf 11879702697) (lf 11677319212) (lf 11879702697) (lf 11879702697)) (node (lf 114912858316945) (lf 1080976068271833164) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 126457662455886) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 9372063007504822370404) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131061) (lf 5903633724897170210836) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 138546786959365) (lf 2214764557) (lf 2214764557)) (node (lf 125907840311491) (lf 1080976068271767596) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 1022425977399590938) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260675) (lf 14765162516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3342661) (lf 990888686051000356) (lf 1204363)) (node (lf 11745452171) (lf 125353251864660) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1035951066443415604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 78074720927756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020005387) (lf 3441009) (lf 107764756545596) (lf 3020005387)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966672) (lf 9371981929517390020684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 6493920524759159963662) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704687637) (lf 15033171973) (lf 5704687637) (lf 5704687637)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150593986187843141784) (lf 882782501033508876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 102258474123269) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1135030259721961516) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 124809335013408) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 118757322850326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3342673) (lf 990910676283883556) (lf 122887)) (node (lf 26941189349391) (lf 1035945571099918422) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007659) (lf 6789095450437302304780) (lf 1007659) (lf 1007659))) (node (node (lf 96216999387275) (lf 3473785) (lf 127556100358206) (lf 96216999387275)) (node (lf 12013854871) (lf 15033172020) (lf 12013854871) (lf 12013854871)) (node (lf 12544182333624451366932) (lf 1035953265466703956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507057856721) (lf 87970459942926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 16643981319) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 136354877866086) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 15234875406) (lf 16980353229) (lf 16980353229)) (node (lf 1121530463204868280) (lf 6936768486617095995412) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 92370051022980) (lf 136347495333893) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047094345) (lf 8412553062806469427246) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 1044959919260631078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 990893083426488346) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1106053) (lf 3342681) (lf 127554489745446) (lf 1106053)) (node (lf 131403384938639) (lf 1117018059967332357) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 8412679170193105797178) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 990882087370522636) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 3506559) (lf 990910679236673616) (lf 5435957261)) (node (lf 1515673) (lf 138550948364346) (lf 1515673) (lf 1515673)) (node (lf 118211661586583) (lf 8855464093750886432854) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 990895281644470286) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 112159112134700) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 113254932578348) (lf 104465954111648) (lf 104465954111648)) (node (lf 14967038159) (lf 1044959918052671508) (lf 14967038159) (lf 14967038159)) (node (lf 139104597278908) (lf 103364025614356) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15503581351) (lf 1080966174076698682) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 8855473078959908634670) (lf 13758980291) (lf 13758980291)) (node (lf 1071983720075411622) (lf 936853182742134846) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440941) (lf 127553684439066) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 108862389141536) (lf 548875)) (node (lf 12416589993) (lf 1144026464464650316) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 126450682986548) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 1859804) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2885902347) (lf 3457383) (lf 127555160834096) (lf 2885902347)) (node (lf 16174686353) (lf 13825065004) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573265) (lf 8855401037858544992332) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 13691297868) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221082) (lf 139651802185806) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103972048137830297584074776) (lf 9372063008604333998182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564565) (lf 5903651739295679725588) (lf 7852564565) (lf 7852564565))) (node (node (lf 1279055281669750804) (lf 95666437521454) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 1026930679425286276) (lf 1135020364117164076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025113761) (lf 1022439171539320858) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3260743) (lf 990893084097576996) (lf 1597587)) (node (lf 26941055131685) (lf 131950455947348) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784583) (lf 1035953265466703924) (lf 52232238784583) (lf 52232238784583)) (node (lf 8855486620552901755048) (lf 6493920523659648335884) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167751181) (lf 3539313) (lf 8191327249606954909756) (lf 5167751181)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 8486466157483194499150) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 8559955861018387841038) (lf 16040714415) (lf 16040714415))) (node (node (lf 10000416900) (lf 15301640197) (lf 10000416900) (lf 10000416900)) (node (lf 16912982202) (lf 125359358771296) (lf 16912982202) (lf 16912982202)) (node (lf 14967087259) (lf 124809334849548) (lf 14967087259) (lf 14967087259)) (node (lf 66527500640313) (lf 6493992585651732906004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87650737709102135901454371) (lf 5637570565) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486430125394151096454) (lf 1117019159478976556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 1022408385884373028) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 6936696432321592819738) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3473749) (lf 127554355527716) (lf 1171591)) (node (lf 34637770743823) (lf 1117010364392734806) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439695047) (lf 8412634134196832010298) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941731) (lf 990876589812301836) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3375485) (lf 990906280384790596) (lf 783705509597364358)) (node (lf 101167016493206) (lf 16643981364) (lf 101167016493206) (lf 101167016493206)) (node (lf 1761367) (lf 1080990361923141716) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 7674593210272011567118) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (node (lf 12819341489) (lf 138554572243056) (lf 12819341489) (lf 12819341489)) (node (lf 53332690001999) (lf 1022413882368851988) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007675) (lf 8191147083631627206676) (lf 1007675) (lf 1007675))) (node (node (lf 125355601207428) (lf 139646432870405) (lf 125355601207428) (lf 125355601207428)) (node (lf 14564270279) (lf 918829987132964910) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 15235153968) (lf 1892455) (lf 1892455)) (node (lf 3522851) (lf 990895282449776666) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1646727) (lf 3318163) (lf 7231970450385677025328) (lf 1646727)) (node (lf 8781505959783715651726) (lf 1144039658604183652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 8486511182484352008250) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693645) (lf 7231916387398939181068) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 139647037456389) (lf 127557308317776) (lf 9731956877)) (node (lf 16711622809) (lf 117661435084876) (lf 16711622809) (lf 16711622809)) (node (lf 972895731106496662) (lf 8855464099248444571744) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 111830139851395718072385586) (lf 8191210130727875624974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7969822190145161576596) (lf 5637505029) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5033730115) (lf 131948911951916) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621446862) (lf 1022425977131155478) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 69826975096895) (lf 7674728321559367811092) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 1695947) (lf 1026922976333217844) (lf 1695947) (lf 1695947)) (node (lf 57731273498665) (lf 124809335324742) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 7674638256163890004000) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 118757993938976) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1035941172919189582) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 139646433132596) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 5460875833932270125068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3342697) (lf 114361557975096) (lf 13624254603)) (node (lf 3557187619) (lf 15301640236) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353741) (lf 8486511192379956658252) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 108861046964236) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 13825064967) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 15435874388) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 1022395190134030348) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 7969687075554907602964) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 927837189676056622) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 131948912214060) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 1022408385615937568) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 101165136543766) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3457357) (lf 7969840206738331500580) (lf 106501)) (node (lf 33538393350157) (lf 138546787287045) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 1080990361923141684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909421) (lf 7674512144379207122956) (lf 909421) (lf 909421))) (node (node (lf 112159649513604) (lf 3473779) (lf 122058407919676) (lf 112159649513604)) (node (lf 93091568025196665124454420) (lf 136351119769646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 9371972923417646891086) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 82472901722126) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 15436128358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 174830805049402) (lf 138553498501216) (lf 174830805049402) (lf 174830805049402)) (node (lf 14966939803) (lf 1022398488803180558) (lf 14966939803) (lf 14966939803)) (node (lf 113643491687329514818043960) (lf 7969732111551181389844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8338730055520019054755) (lf 123151745187845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1144050653250650156) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 6936714446720102334490) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3408215) (lf 7969822193439333613606) (lf 139271)) (node (lf 97318524510375) (lf 1080987063388209159) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297862) (lf 8412643141396086767674) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 3473789) (lf 127556503011396) (lf 927837190347636870)) (node (lf 66524279119913) (lf 113262180548666) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641372183) (lf 1135039055815114836) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367650955440) (lf 91268994875406) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 12685090993) (lf 139654889193596) (lf 12685090993) (lf 12685090993)) (node (lf 1576312652513853518) (lf 1022425976996937748) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 1711436586065756220) (lf 7969822183543728963604) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88859811084653856798556166) (lf 927843783054671877) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 9371873826633658515502) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 1022424880169648188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 104463939911706) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3440993) (lf 990896383437815856) (lf 1646725)) (node (lf 62125695688749) (lf 1117019160351539302) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 8855464078357723643962) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315497005) (lf 8560081960708442816524) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 1105964) (lf 127557845188696) (lf 10805715085)) (node (lf 32439015923739) (lf 131955086458956) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348821) (lf 9298240000213807661152) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 990900779202691086) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 123154228576300) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 102260219002924) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1044959918186889238) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544365527102) (lf 107762072190996) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 112159112200268) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1008918473160097844) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 1022435876628267088) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 7674692299359418548256) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 91270471270436) (lf 1597573)) (node (lf 3959775267) (lf 1144027564110495822) (lf 3959775267) (lf 3959775267)) (node (lf 130306960629901) (lf 1117010363385823284) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 7010402336126691033100) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3506539) (lf 127555697705016) (lf 11476885643)) (node (lf 1466515) (lf 16912449580) (lf 1466515) (lf 1466515)) (node (lf 132506252353681) (lf 8855464088253328293964) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 14765096972) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1106004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124077) (lf 17046683732) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570696) (lf 1022407284762116108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147495) (lf 84672327663636) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813465) (lf 1116988374025961518) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1080981565829988396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714698912) (lf 1022421579755667488) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195149) (lf 108861718052886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3178833) (lf 990896382632509476) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 1008923970718318599) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945547) (lf 1135039055815114804) (lf 122609573945547) (lf 122609573945547)) (node (lf 909411) (lf 8559955859918876213260) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3375481) (lf 990906279982137406) (lf 9961448974183116652550)) (node (lf 12819308695) (lf 13690830900) (lf 12819308695) (lf 12819308695)) (node (lf 48933972369477) (lf 1080981565829988436) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488242360368) (lf 84671925010446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429659287) (lf 16107044871) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 136354743648356) (lf 17114325179) (lf 17114325179)) (node (lf 120960373571738) (lf 1022420479036063758) (lf 120960373571738) (lf 120960373571738)) (node (lf 136904835801273) (lf 6494001592850987663380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078370853) (lf 125351036878855) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 1026916379263402030) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 1022413883576811558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277083) (lf 7969786158045244817434) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3211609) (lf 8191210143922015158310) (lf 335889)) (node (lf 131403519221927) (lf 1035953267681312868) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 1026922976333430842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 87970325725196) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3383707) (lf 118760544075846) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 125356808634426) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 8486511197877514797142) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 8560081961807954444302) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 8925904940) (lf 12416393367) (lf 12416393367)) (node (lf 855787295642878112) (lf 95663149137964) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114603743) (lf 1022435872601735188) (lf 17114603743) (lf 17114603743)) (node (lf 139104664395965) (lf 7969840197942238478356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15503532199) (lf 1008908577555300357) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 8265105211006091182126) (lf 1663051) (lf 1663051)) (node (lf 1071984270166999238) (lf 124809335242812) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3326247) (lf 990910675612794906) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384601) (lf 3375461) (lf 107763951239216) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1135039056419192944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 9372062984415078187066) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484325) (lf 101164465455116) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 425989) (lf 14027071633) (lf 14027071633)) (node (lf 94905178115550791936065562) (lf 13825114190) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 9371981942711529554020) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 4093911067) (lf 131948911886341) (lf 4093911067) (lf 4093911067)) (node (lf 55531042054213) (lf 1144016568389681196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 1022413882771505178) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17114579134) (lf 114359142055956) (lf 17114579134) (lf 17114579134))) (node (node (lf 7046897705) (lf 1080976068271767557) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1144026463994478644) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454227497) (lf 15235416144) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506485) (lf 104464342564896) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 7969885240535582031904) (lf 548869)) (node (lf 11879653541) (lf 1135019264605519877) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 117653516222516) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108807751456828358694338600) (lf 15235481688) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3539301) (lf 118759067680816) (lf 2885787659)) (node (lf 11879702673) (lf 426028) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 1144026463994544204) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 7969849200743446724620) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 9372081021903331885156) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566565) (lf 6789077440436839301140) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911061) (lf 138547391594540) (lf 4093911061) (lf 4093911061)) (node (lf 125907840344261) (lf 113255335444524) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212065) (lf 1022431474957811738) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 122055723565076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8560081973902582349860) (lf 1335435)) (node (lf 12550758563) (lf 126452763508820) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 1080987063388209204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 5682263784414951669772) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5167489035) (lf 3457393) (lf 108864268189756) (lf 5167489035)) (node (lf 29140480991253) (lf 113261375242286) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 9372026965513663807564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911023) (lf 7010429358823966933006) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 15033475168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107765) (lf 136353804124246) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454455960) (lf 1022425976460066828) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 102263507337268) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 1144037459110920236) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1022439171941974048) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 14765178902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3375445) (lf 118758262374436) (lf 188423)) (node (lf 34637904994343) (lf 1080981567239487574) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606508239) (lf 918836584202731578) (lf 131406606508239) (lf 131406606508239)) (node (lf 614443) (lf 6936669403027247153164) (lf 614443) (lf 614443))) (node (node (lf 113809185431691) (lf 3506553) (lf 7674737355146901635140) (lf 113809185431691)) (node (lf 12819161239) (lf 15301640244) (lf 12819161239) (lf 12819161239)) (node (lf 12544308436063486623764) (lf 1080989262411497556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057856689) (lf 8560027918612425900046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797335) (lf 16644104312) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 138553901154406) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 1022401787740766228) (lf 139103322218701) (lf 139103322218701)) (node (lf 136904768684216) (lf 7010555462912068419604) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1026913085091496068) (lf 136348368306228) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 9297996778346138517550) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 15235072038) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 101165404979226) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3162463) (lf 6936804530807277813808) (lf 1187975)) (node (lf 7010555477762724118670) (lf 1117018060839911524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434569) (lf 8855401027962940342330) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194637) (lf 90169349013516) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 3539327) (lf 118761215164496) (lf 3288604689)) (node (lf 2039993) (lf 139650460008506) (lf 2039993) (lf 2039993)) (node (lf 122609976533143) (lf 9298185951520720978006) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 8560136005003482988558) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 112159246352428) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 5637570604) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114587351) (lf 9932922900) (lf 17114587351) (lf 17114587351)) (node (lf 139104060407996) (lf 7969849205141493235732) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 8486285992611741450374) (lf 1116994970222804997) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 918836583665713204) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 15235317828) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 6936714450018637217824) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 7969930276531855818784) (lf 286739)) (node (lf 15637815465) (lf 113255335444485) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 131948912214068) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835916005) (lf 1044959923018727518) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9597722763) (lf 3178857) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 1080961229026295952) (lf 688172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595473) (lf 9150548943038434689100) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735143) (lf 990899679556829196) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844155546) (lf 14362001492) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622509769) (lf 9372081023002843512934) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852564533) (lf 6789095454835348815892) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279055281669750796) (lf 837765192095219717) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1026932878448541828) (lf 117653516222508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1044959918455324698) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3342663) (lf 101166076067876) (lf 1597603)) (node (lf 24741897609229) (lf 136347495596037) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 1080989262411497524) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150634525732254580904) (lf 6789068428839538032652) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 118759872987196) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 125356003328046) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933443) (lf 9298122896727891165262) (lf 5704933443) (lf 5704933443)) (node (lf 9372026984762097385646) (lf 81373390077966) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10201768068) (lf 15301910628) (lf 10201768068) (lf 10201768068)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 14832787611) (lf 1022439170599796748) (lf 14832787611) (lf 14832787611)) (node (lf 13872496543863466164312) (lf 6936714443421567451156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 8926167092) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1144040757645852716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1022413883442593828) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 7674566195271317061658) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3490133) (lf 990888686185218086) (lf 1237127)) (node (lf 34637770711055) (lf 1026943867054456837) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491847) (lf 8855355991966666555450) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941707) (lf 8191048000041778364428) (lf 1941707) (lf 1941707))) (node (node (lf 927820697673220230) (lf 3391869) (lf 114362363281476) (lf 927820697673220230)) (node (lf 104465954029718) (lf 16912449588) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232775721031) (lf 1117019159478976596) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587504) (lf 990883187016384526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 12819341473) (lf 139654083887216) (lf 12819341473) (lf 12819341473)) (node (lf 69825498701911) (lf 1022418280415428628) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 96766955749396) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 139646903238708) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8265060175009817395246) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 8560136011600552755226) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3342687) (lf 7969840213335401267248) (lf 1187973)) (node (lf 8781505959783715618958) (lf 1144039658738401380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 8855446063959214129210) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 360453) (lf 999920078051590232) (lf 10805715087)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 9371972933313251541088) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007267) (lf 8560145012202737745934) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 8926167084) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 139646432870444) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1022435872735952918) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 7969876226739257507860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825541159) (lf 1144016568389681157) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 1080966172666970164) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 1022439174492110918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 96767761055776) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 14765260832) (lf 1138821)) (node (lf 3959791659) (lf 1080977169192976462) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 1008923970718318644) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 5903597691702104670220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 3359083) (lf 990910677626060856) (lf 10403045515)) (node (lf 3557187603) (lf 15435874348) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 8855446073854818779212) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 114358605185036) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 13825531982) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 16107044948) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 1022398488668962828) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 990876590349172756) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830169) (lf 95666437783598) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 136347495596076) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764496) (lf 1022413883174158368) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 990895282181341206) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3490125) (lf 990895283120865316) (lf 172037)) (node (lf 33538124849165) (lf 138547391594580) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 1117019159478976564) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 893027) (lf 7969660049559096819724) (lf 893027) (lf 893027))) (node (node (lf 112159850864772) (lf 3506547) (lf 127555966140476) (lf 112159850864772)) (node (lf 93091568025198314593222676) (lf 138550143057966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 9150621001731984375886) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 6125012664882062114830) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1252047977019793414) (lf 15436144742) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 174830805049390) (lf 139653010145376) (lf 174830805049390) (lf 174830805049390)) (node (lf 122060556353738) (lf 1022401787338113038) (lf 122060556353738) (lf 122060556353738)) (node (lf 136905641238745) (lf 990882087907393556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 123154228576308) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1144052852273938476) (lf 5436416071) (lf 5436416071)) (node (lf 107598382910851810972958756) (lf 936838889090973732) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 90170288537626) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3424599) (lf 101166210285606) (lf 204807)) (node (lf 97318524510351) (lf 1080987064931844192) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191291231262545068174) (lf 8855364999165921312826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3506557) (lf 990906280519008326) (lf 1187857)) (node (lf 66524279119897) (lf 12482936890) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215151174) (lf 1144046255204073556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085497268139327664) (lf 7674638246268285353998) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 12685090977) (lf 95661001654316) (lf 12685090977) (lf 12685090977)) (node (lf 1576329145255452758) (lf 936830092997951508) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1711436586065690684) (lf 990893083023835156) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10847144904496058220550) (lf 102260219002885) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 1008901980485746734) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 1022425979681292348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 7969885237237047148570) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3473761) (lf 8191210149419573297200) (lf 1253521)) (node (lf 62125695688745) (lf 1135033558861054054) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553310987325458780586000) (lf 9371972912422530613306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177957) (lf 96766418878476) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 11678031918) (lf 14899970142) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 136353133035596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 9372026976508780085344) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 108861181181966) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 125351036813317) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 1008908577555300396) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 15234940950) (lf 53332287299617) (lf 53332287299617)) (node (lf 115457101795695841518534718) (lf 8191246162823429537812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 1026932871938015237) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 1026932871938015284) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500754985) (lf 124809335406672) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 7969840204539308245024) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 6789194542823244169252) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 123151745449989) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1135024762163740724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 3285391) (lf 104466221613116) (lf 13624369291)) (node (lf 12550824099) (lf 17046683692) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 9150611993433217990732) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 122055186694156) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 14362001413) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 1022408384273760268) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 6789122476433113088020) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813457) (lf 1135002772535476270) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 1117010363385823276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976446263456) (lf 1022425977802244128) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 990906277297782806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3211601) (lf 104464611000356) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 1008923973335646294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 1144046255204073524) (lf 114912858300559) (lf 114912858300559)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 3408249) (lf 114361960628286) (lf 9961593089371192508422)) (node (lf 12416508055) (lf 13825065012) (lf 12416508055) (lf 12416508055)) (node (lf 46734814781461) (lf 1135024762163740756) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312604388730732592) (lf 6125039686479826386958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642899) (lf 16107233392) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 138553766936676) (lf 1564847) (lf 1564847)) (node (lf 122059885199514) (lf 936826794463068174) (lf 122059885199514) (lf 122059885199514)) (node (lf 136905574121688) (lf 7010510426915794632724) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 55528894341157) (lf 126452763508788) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1035923578652360750) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 1022420480646676518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375389) (lf 96767358402586) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598033) (lf 3227993) (lf 104464745218086) (lf 598033)) (node (lf 105015240155279) (lf 1080989262411497477) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 1080966172667183162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1071986468854513834) (lf 6936714439023520940044) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5435957263) (lf 3408255) (lf 14765572166) (lf 5435957263)) (node (lf 1405189058262794264) (lf 126456320278586) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610110881943) (lf 8855446079352376918102) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 96766553096206) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 102258474057733) (lf 14563877015) (lf 14563877015)) (node (lf 104466222612656) (lf 1008901980485435436) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025162959) (lf 120956211978260) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104127525053) (lf 990895282047123476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419427) (lf 1026922976333217797) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 8412724199592309817390) (lf 5302231115) (lf 5302231115)) (node (lf 1071984270166999206) (lf 1044959920737026108) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162411) (lf 118757591285786) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1646745) (lf 3391845) (lf 108863462883376) (lf 1646745)) (node (lf 91882494582086001678942224) (lf 1144046255204073477) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858317001) (lf 9372080998813587701818) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676941) (lf 7969840193544191967244) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1089588) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559979) (lf 117661569302606) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882073) (lf 9298240002412830916708) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389599349) (lf 14765113358) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812111373) (lf 131950321729580) (lf 1812111373) (lf 1812111373)) (node (lf 55531042086981) (lf 112155823800364) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1022418280818081818) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 140203706269886) (lf 990910675210141716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 11342766245) (lf 1080976069681348684) (lf 11342766245) (lf 11342766245)) (node (lf 12248998395249496195084) (lf 113255335444532) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66527500738633) (lf 124809335472216) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 7305793446681575456800) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 8191246169420499304480) (lf 155659)) (node (lf 12416524453) (lf 1135019265209892940) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 123151745450036) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487591464) (lf 124809469722718) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5033271307) (lf 3359079) (lf 14765391920) (lf 5033271307)) (node (lf 16174686383) (lf 12482723884) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 8265105227498765598796) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523751535) (lf 990896381021896716) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 136353267253326) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 9298240003512342544486) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911053) (lf 139646432804869) (lf 4093911053) (lf 4093911053)) (node (lf 918844288368394372) (lf 963883575726948396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 1022435873004388378) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 127553281785876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3211591) (lf 96768029491236) (lf 1597579)) (node (lf 12550758539) (lf 131948912214021) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 1135030259721961524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 5903624713299868942348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020038157) (lf 3482023) (lf 114361826410556) (lf 3020038157)) (node (lf 33538930286629) (lf 11677630510) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609772716176) (lf 8265105228598277226574) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718415) (lf 7969660050658608447502) (lf 17114718415) (lf 17114718415))) (node (node (lf 83572884127876) (lf 15033171975) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389107757) (lf 138552827412566) (lf 8389107757) (lf 8389107757)) (node (lf 14967087315) (lf 1022431474018287628) (lf 14967087315) (lf 14967087315)) (node (lf 66528440295513) (lf 990879888884105236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422855203) (lf 112155286732805) (lf 3422855203) (lf 3422855203)) (node (lf 127008023109831) (lf 1144039658134208556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 122055857782806) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3391829) (lf 14765293604) (lf 319495)) (node (lf 26941189316623) (lf 1080981567373705302) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945487) (lf 7896125300132025040954) (lf 122609573945487) (lf 122609573945487)) (node (lf 109412288176133264657432618) (lf 7674539165976971395084) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3187075) (lf 8560181070686570725444) (lf 113811198713999)) (node (lf 104465954128038) (lf 15435874356) (lf 104465954128038) (lf 104465954128038)) (node (lf 12544308434414017740820) (lf 1117018059967332436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410071) (lf 16912449541) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 139653412798566) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 1022405086275698708) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024123) (lf 7969786154746709934100) (lf 1024123) (lf 1024123))) (node (node (lf 1026913085091496068) (lf 136347495333895) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 9371783754641110941742) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 846773493613166640) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 7674692296060883664922) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3277151) (lf 990893084902883376) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1135032459349426276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 9298122885732774887482) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 7010510422517748121612) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 1089543) (lf 14765654096) (lf 5436088337)) (node (lf 16711622825) (lf 113263388508236) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 9371972927815693402198) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 811059) (lf 103363622961166) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 113254932512773) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 117653515960364) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 15234924564) (lf 17114587343) (lf 17114587343)) (node (lf 1139544861982818492) (lf 8191210134026410508308) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1384489) (lf 1116994971095728186) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 102260219002932) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 1022431477910601798) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 90170691190816) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 114359947362336) (lf 548883)) (node (lf 15637881001) (lf 1026933971449659397) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 136347495596084) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 15235530846) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3228009) (lf 103366441533496) (lf 10403029131)) (node (lf 1466419) (lf 14362001452) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 9298122895628379537484) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 107761535320076) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 13825064965) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 15033172052) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852433461) (lf 6936669407425293664276) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279055281267048460) (lf 837765197128482862) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1026932878649892996) (lf 123151745450028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961569) (lf 15234973722) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 87970996813846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7231970443788607258660) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 136348368306260) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784527) (lf 1117018059967332404) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579047833768) (lf 6936642381429482881036) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79174300680324) (lf 3391859) (lf 999920076172542012) (lf 79174300680324)) (node (lf 93091568025198314593337380) (lf 126455514972206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 8486529207877977800782) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 6936651389728249266190) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 131956428636256) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832722075) (lf 1044959917515800588) (lf 14832722075) (lf 14832722075)) (node (lf 13872496543863466164280) (lf 7231862348601457147924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476967587) (lf 5637570567) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 1135039055815114796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 990879889286758426) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3539285) (lf 8191147093527231856678) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1080987063388209157) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 9371864826031473524794) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941675) (lf 8559982881516640485388) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 118760409858116) (lf 7600842263877932630150)) (node (lf 104465551376534) (lf 17046683700) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232775720983) (lf 1144040757645852756) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 8191102044336818536462) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 12819308705) (lf 138555109113976) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701903) (lf 1022420479438716948) (lf 69825498701903) (lf 69825498701903)) (node (lf 1711436586065756268) (lf 6936804515414115024916) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 56628003266595) (lf 918836583665713157) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399365) (lf 8412634127599762243630) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 936849884207251512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 103364428267546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3375457) (lf 8560136023695180660784) (lf 1253509)) (node (lf 8781505959233624260750) (lf 1080990363332509798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 9298167921729048674362) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501005) (lf 7969786150348663422988) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 1089580) (lf 14765719640) (lf 11879456911)) (node (lf 33539064422427) (lf 125358016593996) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917328870719638) (lf 8855473106447699329120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007251) (lf 104463134605326) (lf 2007251) (lf 2007251))) (node (node (lf 1270046982567772170) (lf 117656670355500) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624713411) (lf 918836583665713196) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 124809334931478) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529086) (lf 990899680093700116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046766631) (lf 1144016568860000314) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 1144016568389681204) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 1044959921408114758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211569) (lf 7969822190140798730272) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 122056528871456) (lf 1204357)) (node (lf 3154468899) (lf 1117005966212005966) (lf 3154468899) (lf 3154468899)) (node (lf 130306960629957) (lf 1026938369496236084) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915945) (lf 6124958620587021942796) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3391851) (lf 118759604551736) (lf 11476787339)) (node (lf 1532083) (lf 16107044908) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 9371954907919625748556) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449731119) (lf 990910674673270796) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 688133) (lf 12013756563) (lf 12013756563)) (node (lf 4094124085) (lf 16643981396) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930377) (lf 1022401787203895308) (lf 136904298930377) (lf 136904298930377)) (node (lf 138555110105316) (lf 8191048004439824875540) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 6509830161) (lf 1026916381478387758) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 139646433132588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8302034753247350751392) (lf 1022418281220735008) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293449) (lf 103364159832086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3539277) (lf 8191201135623248773156) (lf 303109)) (node (lf 90673421238059478307651620) (lf 139646903238740) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1144040757645852724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893003) (lf 990873291277369356) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3539315) (lf 990899682912272446) (lf 1171471)) (node (lf 12416606359) (lf 139649654702126) (lf 12416606359) (lf 12416606359)) (node (lf 1728707) (lf 1008923970718318676) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 7010456380421731205134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893331) (lf 16107044869) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 126459138850916) (lf 1564859) (lf 1564859)) (node (lf 122060556353690) (lf 1022405085873045518) (lf 122060556353690) (lf 122060556353690)) (node (lf 136905641238713) (lf 8560027921910960783380) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078338083) (lf 125351036878853) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286983) (lf 837765192095268910) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1044959919126413348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 7010510430214329516058) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3473751) (lf 103365233573926) (lf 335879)) (node (lf 105015240155303) (lf 1135030259721961477) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 963872580610719802) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 7674566187574735667212) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3539325) (lf 114362497499206) (lf 1140973581)) (node (lf 1405154423310975000) (lf 117660227125306) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103367511432038939215151126) (lf 1144050653250650196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 990888684574605326) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 95666437472300) (lf 10268893333) (lf 10268893333)) (node (lf 12685025441) (lf 918829986595848236) (lf 12685025441) (lf 12685025441)) (node (lf 15101321431) (lf 1022431474555158548) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 101165002326036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342766243) (lf 102263507550266) (lf 11342766243) (lf 11342766243)) (node (lf 15638077641) (lf 1026916379263664174) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1022431477239513148) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260711) (lf 7969930273233320935450) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3490145) (lf 7674728336952530599984) (lf 1384593)) (node (lf 62125695688721) (lf 1144040758115811430) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 9298239979323086733370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980517101) (lf 6936804511016068513804) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 11677319175) (lf 15571058792) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 138552156323916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 9150621013826612281444) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 990906276760911886) (lf 1728691) (lf 1728691))) (node (node (lf 2214813717) (lf 125353251864620) (lf 2214813717) (lf 2214813717)) (node (lf 8338874188302428700867) (lf 1080966172666970156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1022405086678351898) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114710238) (lf 108861583835156) (lf 17114710238) (lf 17114710238))) (node (node (lf 3825606697) (lf 1026932874152804428) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 1080976068271767604) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 1022439175163199568) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 990895282852429856) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 6936768495413189017636) (lf 1204359)) (node (lf 11745452195) (lf 123154228576340) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 1144031961552699444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 7969633027961332547596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7674728343549600366652) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 11677368366) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 9371972922318135263308) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 127552744914956) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704458261) (lf 14362386518) (lf 5704458261) (lf 5704458261)) (node (lf 8389107771) (lf 125358687682646) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454570648) (lf 1022418279878557708) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800679) (lf 6936696429023057936404) (lf 8523800679) (lf 8523800679))) (node (node (lf 123156108083344) (lf 1144009971319816197) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211393167559) (lf 1144031961552699436) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013430876934635680) (lf 1022431475360464928) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162383) (lf 114359276273686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3244369) (lf 107763145932836) (lf 1351813)) (node (lf 1433647) (lf 1026938371710943318) (lf 1433647) (lf 1433647)) (node (lf 122609573945543) (lf 1144050653250650164) (lf 122609573945543) (lf 122609573945543)) (node (lf 811083) (lf 82472767504396) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 14765506622) (lf 81605370723237347941498886)) (node (lf 12819259559) (lf 688180) (lf 12819259559) (lf 12819259559)) (node (lf 48933972254741) (lf 1080987063388209236) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 6493974567954688507918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 16643981317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2089151) (lf 139653278580836) (lf 2089151) (lf 2089151)) (node (lf 15101305037) (lf 1022431474152505358) (lf 15101305037) (lf 15101305037)) (node (lf 136905574121656) (lf 91269397528596) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88253503491431971867082756) (lf 131948911951877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1135002771930906670) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 1022425978204897318) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490077) (lf 6936804518712649908250) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598057) (lf 3277145) (lf 114360350015526) (lf 598057)) (node (lf 131403519221903) (lf 1080989263820882020) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1144016568389894202) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 7231862344203410636812) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 3441023) (lf 122059079008326) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 131953878499386) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 8560117990604973473806) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 102263507337260) (lf 10805780629) (lf 10805780629)) (node (lf 104466222612640) (lf 1144009971319816236) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862871) (lf 124809334915092) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104597410012) (lf 8191201126827155750932) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 127005338427555) (lf 1026922978548154426) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214723) (lf 8855446057362144362542) (lf 5302214723) (lf 5302214723)) (node (lf 8781695141208057757862) (lf 12617277500) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375405) (lf 14765211674) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646761) (lf 3424613) (lf 990906279042613296) (lf 1646761)) (node (lf 11216124826914795094032) (lf 1144046255673950320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 963882476215369804) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484301) (lf 990895281510252556) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 425991) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105016045559963) (lf 123159127523406) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 9372026978707803340900) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 122055320911886) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093861909) (lf 136347495268357) (lf 4093861909) (lf 4093861909)) (node (lf 97926090784102505085681668) (lf 963882476215304236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401054597152) (lf 1022420479841370138) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371))) (node (node (lf 11879653543) (lf 1080976069815566412) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 1008919572671742004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500738601) (lf 1022439175700070488) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178809) (lf 8560172043696106668064) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286731) (lf 3391803) (lf 8560181050895361425440) (lf 286731)) (node (lf 15637749925) (lf 1144026463994478597) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 125351037141044) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205353373736) (lf 1802339) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812062219) (lf 3424615) (lf 122057602613296) (lf 1812062219)) (node (lf 16174686377) (lf 13690830892) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353743) (lf 8412679180088710447180) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 104463000387596) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 13690830853) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 138552290541646) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103972048106303450790821912) (lf 9298276032309361573990) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566517) (lf 82473304375316) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093812749) (lf 139646903238700) (lf 4093812749) (lf 4093812749)) (node (lf 8412634141899923931268) (lf 1008919572671741996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179297) (lf 124809334964250) (lf 123710025179297) (lf 123710025179297)) (node (lf 3449251) (lf 84672461881366) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3227975) (lf 7674674287159932289060) (lf 1335443)) (node (lf 837765199679471754) (lf 131950321729620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1144037459110920244) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 6051198665889813790732) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167521805) (lf 3506545) (lf 990910677894496316) (lf 5167521805)) (node (lf 33538930286613) (lf 117659421818926) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 8412679181188222074958) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 8191020979543525720078) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 15033491552) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 139652339056726) (lf 16980091067) (lf 16980091067)) (node (lf 14967087307) (lf 1022435872064864268) (lf 14967087307) (lf 14967087307)) (node (lf 66528440164409) (lf 87970862596116) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2886000675) (lf 112159112134708) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 1080990361923141676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 15235022880) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 127553416003606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3424597) (lf 122056797306916) (lf 581639)) (node (lf 34637904994319) (lf 1117010364258517078) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 8265060181606887161914) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958125) (lf 7969687071156861091852) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 3219847) (lf 108864805060676) (lf 113811198697611)) (node (lf 104465954128022) (lf 16107044916) (lf 104465954128022) (lf 104465954128022)) (node (lf 12544308436063486509076) (lf 1144039658134208596) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132506789224625) (lf 7305658328797149446158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 16912523388) (lf 5972893719) (lf 5972893719)) (node (lf 12819341497) (lf 136355548954736) (lf 12819341497) (lf 12819341497)) (node (lf 1826911) (lf 1022407285298987028) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 990888684977258516) (lf 1040507) (lf 1040507))) (node (node (lf 125355399856260) (lf 138547391594548) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 7600977388355065577518) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 7969840201240773361690) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3293535) (lf 101166881374256) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1144039658134208517) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 8412724206189379584058) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501029) (lf 91268860657676) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 8925839367) (lf 122059750096976) (lf 5436219409)) (node (lf 16711622825) (lf 13690896460) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176150) (lf 8486529217773582450784) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 679987) (lf 990896381156114446) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 113258623778860) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 123151745187884) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1022407285433204758) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 104463537258516) (lf 2089087) (lf 2089087))) (node (node (lf 2751782949) (lf 1135009369000722437) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 1008908577555300404) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 1022435875957178438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 91270202834976) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 990910676015448096) (lf 548899)) (node (lf 1400875) (lf 1026933973664432206) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 138546787287092) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 15571116136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3309929) (lf 107764488110136) (lf 11476770955)) (node (lf 3959857203) (lf 15033172012) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 8412724216084984234060) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 8191246158425383026700) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 13825515598) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 15301640276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509721) (lf 9372081032898448162936) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980582645) (lf 7674539170375017906196) (lf 16980582645) (lf 16980582645))) (node (node (lf 1279055281669701644) (lf 918829990421299246) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1630279) (lf 126450682986540) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1022407286104293408) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 96767089967126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3440973) (lf 7674692301558441803812) (lf 1089541)) (node (lf 26941055082509) (lf 136347495596039) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1144039658134208564) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052578913616040) (lf 7231790286609372577804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918813498284261508) (lf 3424627) (lf 14765490236) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 9150611994532729618510) (lf 1761491) (lf 1761491)) (node (lf 62129856716849) (lf 7305586271203111387150) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1252013892092182534) (lf 15435874309) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 174826577149998) (lf 136354475212896) (lf 174826577149998) (lf 174826577149998)) (node (lf 14967005339) (lf 15234859020) (lf 14967005339) (lf 14967005339)) (node (lf 13872496543863466033208) (lf 7674584206371291693076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013838499) (lf 117656670355508) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1144046255204073516) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1022420480512458788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 87971265249306) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3359063) (lf 96768163708966) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 1080987064797626464) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131406606491791) (lf 8265069188806141919290) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958115) (lf 84671790792716) (lf 1958115) (lf 1958115))) (node (node (lf 927837190414786694) (lf 3441021) (lf 14765555780) (lf 927837190414786694)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1117024657037197396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 8560036925811680657422) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825475609) (lf 17046741118) (lf 3825475609) (lf 3825475609)) (node (lf 12819243169) (lf 139654620758136) (lf 12819243169) (lf 12819243169)) (node (lf 69825364418639) (lf 1022421578950361108) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347516) (lf 7674674278363839266836) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 918836587491065914) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 8265069182209072152622) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 15235219512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326245) (lf 7969849208440028119066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384581) (lf 3408225) (lf 103365904662576) (lf 1384581)) (node (lf 1450033) (lf 1080990363466727526) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 9371954898024021098554) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389500973) (lf 990888684440387596) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 360455) (lf 122060286967896) (lf 14026940559)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 9371981940512506298464) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 107761669537806) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 123151745122309) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 927843783054671916) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1022439171270885398) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 8560172037099036901396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288670245) (lf 112155823800325) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 927853678659469364) (lf 1663115) (lf 1663115)) (node (lf 62129454243881) (lf 15235334214) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244337) (lf 101165807632416) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 127554087092256) (lf 1335429)) (node (lf 3959808043) (lf 1144027563506122757) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1080981565829988404) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803301) (lf 6493893502061884063756) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 3457387) (lf 14765457464) (lf 13624270987)) (node (lf 1466531) (lf 16643981356) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 8486529206778466173004) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 118756651761676) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1089620) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 16912449620) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930329) (lf 1022405085738827788) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523817079) (lf 8559982885914686996500) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297089471455625232) (lf 1080959577006932014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 1008923970718318636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764448) (lf 1022420480244023328) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 8560172038198548529174) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3457359) (lf 103365099356196) (lf 565253)) (node (lf 90673421184014633310388236) (lf 1008923970718318597) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300615) (lf 1117024657037197364) (lf 114912858300615) (lf 114912858300615)) (node (lf 892971) (lf 8191020978444014092300) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3252619) (lf 990900782423916606) (lf 43433863553039)) (node (lf 12819308711) (lf 12482723892) (lf 12819308711) (lf 12819308711)) (node (lf 1728659) (lf 1026938369496236116) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 7969687072256372719630) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 16107217008) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 131956697071716) (lf 12819325103) (lf 12819325103)) (node (lf 122060556288154) (lf 1022407284896333838) (lf 122060556288154) (lf 122060556288154)) (node (lf 136905641107641) (lf 90169885884436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894275619) (lf 125353251864628) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 918829986595897390) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644037) (lf 15235055652) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326231) (lf 91269800181786) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3178841) (lf 990896382766727206) (lf 204817)) (node (lf 97318524477583) (lf 1035953267547095140) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 1008908577555513402) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859755) (lf 990879888347234316) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3359103) (lf 990910678565584966) (lf 2214731791)) (node (lf 1405189058262892568) (lf 123157785346106) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 119311441748119) (lf 1144052852273938516) (lf 119311441748119) (lf 119311441748119)) (node (lf 958563) (lf 8191147080333092323342) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 3490021381) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 927837185984806956) (lf 12416589985) (lf 12416589985)) (node (lf 15101321423) (lf 972858890016981012) (lf 15101321423) (lf 15101321423)) (node (lf 1711436585663037500) (lf 7674692292762348781588) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11745435815) (lf 102263641767994) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 1080959575597416494) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 1022435875286089788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 114359544709146) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3514795) (lf 990899681972748336) (lf 1646737)) (node (lf 62125695672361) (lf 1135039055815114757) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 9372026955618059157562) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177933) (lf 990893082486964236) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 11678048302) (lf 127558247841886) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 139651667968076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 9298194966416557129828) (lf 53332287348809) (lf 53332287348809)) (node (lf 134155586912434) (lf 114358739402766) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 2214813709) (lf 126452763508780) (lf 2214813709) (lf 2214813709)) (node (lf 1613893) (lf 1116994970222805036) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 1022407285701640218) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17114710206) (lf 990906277163565076) (lf 17114710206) (lf 17114710206))) (node (node (lf 7046832169) (lf 1035940073407561804) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1117004865827602484) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 1044959922079203408) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 103364830920736) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 7969786163542802956324) (lf 1597575)) (node (lf 12550791339) (lf 125351037140997) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 1026943867054456884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 990869992742436876) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3408241) (lf 7969876248729490063420) (lf 1155085)) (node (lf 31339638579237) (lf 102266258800686) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 9150621000632472748108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 6124985643284297842702) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 126458199326806) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962432152) (lf 1022420478901846028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 7231844334202947633172) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 1144009971790233646) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1080987063388209196) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 990910675344359446) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3260753) (lf 114360215797796) (lf 1613957)) (node (lf 26941189349415) (lf 1026938371845161046) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 1144052852273938484) (lf 131405666967751) (lf 131405666967751)) (node (lf 811051) (lf 5903651734897633214476) (lf 811051) (lf 811051))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 122058542137406) (lf 9961593105863934074886)) (node (lf 12819259543) (lf 14362001460) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486623812) (lf 1144037459110920276) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507191877809) (lf 7674566188674247294990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 131956831289446) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 1044959917650018318) (lf 16980386013) (lf 16980386013)) (node (lf 136905573990584) (lf 6789194534027151147028) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 88255274378863047984037892) (lf 131950321729588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 837765193840148526) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 936839988602601510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522845) (lf 7969822186842263846938) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014184452) (lf 3293529) (lf 14765309990) (lf 79791760605869320014184452)) (node (lf 105015105904807) (lf 1080989263955099748) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412365) (lf 8265105217603160948794) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 7969732107153134878732) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 3473791) (lf 127556637229126) (lf 3288473613)) (node (lf 1515689) (lf 136351925076026) (lf 1515689) (lf 1515689)) (node (lf 122609976631447) (lf 8486529212276024311894) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 101164599672846) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 112155286667269) (lf 12416393365) (lf 12416393365)) (node (lf 104466222547104) (lf 112155286732844) (lf 104466222547104) (lf 104466222547104)) (node (lf 140202833862863) (lf 1022439171136667668) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104597409980) (lf 8560136008302017871892) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 15503515811) (lf 1080966172666970117) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 9371972905825460846638) (lf 13893214411) (lf 13893214411)) (node (lf 1044962122311188646) (lf 15235252284) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391789) (lf 122056126218266) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7379454317793767374980) (lf 3457381) (lf 114361021104176) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 1144050653720461432) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 1035940071327039564) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135039063399366860) (lf 8560136003903971360780) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1204243) (lf 1105972) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 125358150811726) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 9298276031209849946212) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131093) (lf 127552879132686) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093861901) (lf 136348368306220) (lf 4093861901) (lf 4093861901)) (node (lf 97926681079912863791333380) (lf 1035940071326973996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 1022421579353014298) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 1044956069761974292) (lf 3227907) (lf 3227907))) (node (node (lf 12416524455) (lf 1117004865827602437) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 1080977167783411764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642313) (lf 1044959922616074328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227961) (lf 107762877497376) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p36436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d42888c217222149fe793817b1cb149f63069252a4f749cc0e5826f049949e679392779cb205ec7d752758d36121c36752738c1a49c634b86caa2ff06ec8124fa98e9e235e8bf88d6906f229441b4e539c86394c0bd8fa89c8705d40c08e42a2c34584402526f91c64722936c285067649ae1718360a4d30ab443fc87f114a1fda933c87d117e1f82932c6530d9d498e2ad859aa4c306ec6d7525f83ce370292ec03f21a1496e34d84870d91496617183350589495e23f86c8a4ab1a643bb52538d2e176a928c50d0e75493e34e82850d9549362d187110c2e16fa925c8a510fd02ee02080baa4931f140cb52478d1617323c8c8b70f22017a922c4772433486402f524390fa22fc467425584aa078a920d22b24521cfa42bc8570f5b23143d6523f8a2e01fa914c163245122b646688ad0dd11ea646387a8a47b0c5c5b9523b96d648e618b8b78a46f040409852358a2e48ce24c807ea463012c02682cca45f1c2c457c8bf115e1ba242dc8b710b51e76462879ca45b0b8c39f51898e42134c8c485cc907720ec3ccc8c70f3148ae0b2922981ee01fa913c04b009a0b22912c31b062e2562911c2e30e79488607c807ea43f06441b1521d9086130a3c9c05f0f26217290cd2190f21486e42d9219916e20f23e5c8b70f9529ae5348a6b00fd485e077807ea42b059c03f521385120a1c03f5211828a054c26a520f859a0b140878159027906f60f781bca37f1a9c8df520d8d3e1dda429c8bf10a5482e07d807ea41320644074889914a222246bc8d7100a1db63a3876d0dc20bca903d1411191481635a826f04c9480e1939138a4032334437518b8b42462a8ffc71d0d161daa8fec0ed019547ee32a86f10a7147e610f91aaa3ef0e4c2e651f58cea1d7a89fc671015244fa8f9c0a906f610028f8c4e3059947be1ef841aa36f0f4403f50fda1f60c3487e829b053a46da89cc7610ec61bbc89c51ed8f26017a87dc6590446089487d47ff916e1ffa8f5c3270ec5217e42f880390d2200a3c5c78b0fb947a6342876aa3cf1a743674897912e19128f2c6990ee947361f491cca3c71a7413251e18a7e1d848efc6ed0a651d4e3a28752a3671bd414d829d236614ea8eec4b5005914d629a86f5061d1e163c288caa3b7118435b51d9843e196a8ebd1b10cb51dc63a38770a3ab01dc03d819ca3a70e9431351d18d361b2243ac6910ee11e263c48874a38313c426a451d8cde47043b545198a3201ec28e51cf86861dea8e6c69b0cb5472e1f583e700591d363a3874d231a47263a3871d0d161db22e8c5a10ba1471e2d286a1074a17828e2c7051819470e33687578e0a1d5a8e0d18d0ea546fe1a28776a37b08040fd85c0a37716942d481e2a207440c3b548938f16224c32247558eaa191446488d9112546e641988770fc946de1f791b2a36b026c0b791b387da00b2891c295224546c61f283e1005946be44388dca35b169c2d4802ca3570cd414a830ea3531c7c2a7876aa34f2344418c8a5106146962a1867d0ec5468e332846107b602a41ff51a18d6a467e46588cd113d467687f889ca3371a148ccc7470ed9465e33d865aa32b168c38986790b81464e7fc8f6703023a1a8c8c21f04d1463e13886b6a31b45fc46b4887917e221a44ac8950c89462e1c985d0a31322244528854a30f18dc32186b7048210d28c2c4a909a5460e33091818e8a1d323b5c7470ed545fe46c88c88fd322943f4517d85c61d02400c2db00be20043c9c89b0f2545ee14c86f702260b1a8bcc36b075145de02685d504b2078a0e1c03d03f6070a8bac4af0a6945ce086810b0ded04ae01d812aa0171bd42725003a002400c1d9900aa0030ed41df9000a00f00ec0af807e835706ac0e041c38356070a1b8c04f06e20f7c1d34ffd8b46169c1c34ffb9ff6401c1d88ffc9ff70edc1de8ffa889311241b883a6824b0424092517183ea0b528b7c173060a14c432d516d8212057c092516b87c6196a8b4c3c7087a128a8b3c04f079601fa8b2d0170d624032056c0390159208e4628822a2c7123403f51618f16457e4648754a2bb1a9c19f8776a2b706ec18f8786a2b319e4389875ea2af0b9c174807ea2ab0f5403f51538e0a1d1c38f84a922a345443aa88c90f16201445582f30c7e1ba28a8c6330c6e1ba417988af117e20228a7c1070251447e2ab911e8f0f0dec38480a90b3e16d443e8787229b1f8441791130c8610028a5c0730a35452641986450f1222628a3c4a909e2134a8a2c6a908b5441625791050a76450e1f683a8a283236440241d5852e0b7c0ea82c4894344942ba449b893601dc250513f88be44f61ed83fea1f343e429d51138ce2444a885c59f0e1619ac885513b8242130a89cc64d060d44de2788574a26b168c2df51338f6222dc3d0513187c614e2897c67d07c61d94896c6ed0a7144ae18f81bb02423caa894c3cf0e75449e14a86f6a24b43fc4365123866a0c1a890c4af0ac2447e1f48532a23b12bc2b0911b87d214ea88cc7070cde0c843a75117852a0c1a88ac8db100f23344035113815208ea888c28f05e5443e14a910d843e0c1a885c1bb0b69442622f8574a20f1e744628838a20b0fa4257853aa207191446d8895919a2252880c36b078a1c441c450ff91b2235a87ec5390dea0c3287dc53921f312d425b802c8c4f169435181e10bc11896312807d0c4d) (ReplayFast.packedGroup 6 0x15043ae52c9842e4b22966c4f321dd4b2e1f4853f0a654b2618e874f240e0bda963c67d0ebd4b1627c90eea58703e40ce52b98f1215d295bc53d0a654a3e352855f0ee91d563a28217063a1d5292cc1f51001491e10181c8a46f1c3c39e5235841618a2914c6ff09fa1caa907c555095e14ca900c7110c5147de1bd85aea3131a943ba518781da033a8a8c2111121114e3288452a2870dac1d551118bce1caa882c77d0f01390e279872a91b31c2c94748cd808e4ae2463c695230d14763a2851c918b1d148a848bf80924ada45ec299240122de2d09188916b125c91a48b3a462483a0d5c03d035516fe2d185be91631c848fb48ab809e44123c3c6710f0d22962d091429147060c721489b8e92444244cc043246d225e2d0924684ab013412a488d841248a2442c29524b106f601a81bc85ef1d2417b45af8b3e16ba2e6c5a10b9906fe01a81be86ff00dc1bf437d806e0df2055c031015504c602181308267010c099412f808604ba091c033024502e602080b8817b010405e40bf808202fa0e8c04503a1074e02281d2839f01140e74397808e0e5a1ccc04707310e5602383948737011c1cd476f8e8e1dba2e7c5a10b9d1f7e46687de908b2334422487b919a21ea3cac8d90f2921de46c8884909f23644274011913600423eac89b0fa91e8e44d87a2907f226c41f4829913620a23bfc8b70efd209e45b888c903b22dc40e47d3916e1f4a3d8c8b70f61206645b8826835320640d447fb90321fea3f3c8190fcd1efe40c87be909721dc425483390ee20ca3dec8770f7922464528896911f2294451487d917e22f23fac8bf0fe9211e45f884690d722fc43e4817902e21aa410c817104121a640b889090c3205c4304841902e2102415c8171055218e434888e902b21a440a47f190d21fc23ebc8690fad1f3643487cc9037231c40d421b918a086a3bec8c50ef9204646288628fb7231440847d1918a1f42374c8b50dd11f2645986e88f2f22c4374479591561ba2322c8990c89086e3ed821a83531f240d4405f8f2e017a3c7c79500bd1e363c7805e8f031e3402f40118f0200423c1c78300211dfe3bf8010a583238c3b948758e8e21d2179c74905e50bd63a482f485f31d2417c47738e8e1dca2d8c59f0b6116ce2cf85b28b6b167c2da515b8ce2456a21bc04f086d4aa602492a8a52b169c94a51fd809247f2929c5a524a549be23f926ea2c319dc8b052858cee4a128bbc1fd22ed4afe07980aca37b168c8de5179809e45e28d4c691235111260278448a2db00ec8b641258076049295ec08d0159078e02681e28757013c1d543a9809e0ea21d3c04f074d0eb602783aca25f150489740b1807202c20d8c5a903610dd62d38374825300ec09440cd80920332068c04901a117862d285e0a29f00ec8a7413d809604f2067c049019d032602480c88197012406540af807202ba059c0390165049e01d81268b83168c2e045c58b4617122efc5a50bbd17762d285dc8bb716942ed45d98b4a17620e0c03d0381072601e81c8838b00f40e241c7807a071a1c3c03f070d0e1601f8384871700fc1c54389807e0e221c6c03f071944663a291188b87168c2e145c78b46171a21dc04908754936339924ca37701348dd4ffd807e3ff2880c03f22014aee118822d1cc51df63be8010a573039c1d99244a56f032404a92b5812e196a959c3ab0b4e0dcc37b52ab8dee046495552b18cae089411186f7255f12c4259802ca55b3fdc852857321554aae32b8655013a46b28a1c68b0b9d10ee077843b255110de21b91428e771bac39d52a9812e032a953c21f068209a2952cb070a9e2c92951c66b037608d2950c04f09d5416e1ed845f08693bb6776824520b516fe38891290b7d489609c9224a53f3eec0bb8e72a53b3d540ba8fc2a537139c94cc6ed0e7d4a5e91f859ca52b0f241e78374a47f145491f529382ea0604724528b82b6056439f52898a2613a2937c69b07be115a912c51309d548069188027021e078c16642e58c460b9439e51618d3611fc36750198d36122c36744858d36188424286c8901f203c40c926e900b1d148b0406180c2004c035806d100a0a1434e86cf20320b8c19d9224a0330a1434e821f066e09a41718361033a121c0654805928e4a2c01f924d22be201492a9201131226dc4d189cb0cce1c0c10b832d203148064a3928b22be4802912c32906b548061718329251115f62be88cba402232a402c947251620148afd22513460c844ae480586564a2c01f924d252619bc4028989136e268c1088703067a272c80cc6931f531d147d4498d82962002402c32b0e8a00fc926898d132a2774888880511b2232488c498d86561d1480c898d051e084c179880511b2457a80cc1bb002601ac03080c905c6005c01e806f203240dc0f1834924e5406601e8ec525120d2480c824520491e2e3c58804a52723ec195928b0e0e1d1401f924d12aa25744ba91110cce4582948c6ed09ae1cfa945c06100de005c038801900da4a2a947c59f10f21fcc2d882ad0bc60b3c39e515f8e06199c3a2915ea51b1c0c333874f8e8a1d3a93ec5a524f94a2e1718295066a496416391bb03c6183434b86c90e86176426e851b090e0e9a3fbc7f70fc722943f15289807600f4943d0371ec20aa48465285807200fc2488424a50705ec6ba52818d36121c22c47518e8a)) (q (ReplayFast.packedGroup 6 0x11ac359548f84260bcaa46c5e304de1ad2a45c47d23dd5206a4088dea913155427254878cc21d4c8c083250e0a2d62a00d40111b952162fa85ae90f721ec45d48a98fce22a2a41c5e50b5d520644786b4a8ff43fc3b5547d8e0e0c5c3a7547ba24a1daa8ced19d0ed551e62e590f4a8ef1c148c05475a8de056c09e84d7057e4fbaa39c62300c201faa38c49b094a03bc22d546f8222044c9f7c7330ded04de0138021026e4fbaa36c24b039d51ae1d583a706e24f3aa34c11302221bdaa33c08b01d202b2a32c6a304c9518e0ad84dd027951860808122884b191c328841e883b1094325841ca8bf1064204865aa8bb057409347d990561f62a2dc03101c21e02a2cc16301d646daa2bc027004605caa2ac3d5094a1af636086bd0cb5514e39c943728a319cc315544f8b161b3aa26c82b0f6d116625e836706f9114e2298458a8971a7c3bd427b8f1e1fc413d54498ae643baa23c0fb094951160398520a8871044252544181ea128aa1fc12f0016073aa1ec3cb07592e6e323865108412e4e5c984fd09f22e2a5c9cb9309e22e6a87bc6b121ed50ee03e8075094550e62f2837ea86f1ce431651a18cc24682a1ac3b70f2150ce35181e10bb550c620384130cb550be2678130a85b502441e542b822a1bdaa14c207004e45cc2dc81c4a84f132428d5425856a1bdaa11c2c10ded50862058384a83f10f427183a6a83b0234057541b8a32185c2525419853200b205ec08101794fc69f887a0a82f2aa4551854d156950562db8388a827022c07480ca8edb43fc8a0876ca8231bcc164540f8e92503c448880b11be1db2a07c6dd0dca50368cc940ba22a0bca8d0d1a1230150263d88130a36f00fc8db5407a3da017c3d9882b026200341ca5405877e15cc0729244a80712bc273540190fa1cb29ffc72f27fb1e5445c53fba48616ba9fcc6e105e54fde06c80d71fd14fd604380baa7e7039406d8ebca7e31ec40974df7877e37da303c0db0f1e218c30353efa55e139a991c7072645450e1e29142a7db21f446e53eb9ac20aac6da53e98712106a9f3d1250af54f960b0812aa7c733848ad8b9899fb059428d8077033930ee6698ca3187633f48ad8baea7c346343a953df8152063a9eec291036a0ac29edc4f102424f6625484c2a7af03c405953d581d6033a9e9c6a103be17829e8c7a90f5d4f3e350865aa79b171c0d99112a79703a405953c983c222ca9e3c121055d4f1614a82c6a78707cc8f653c1864e4ef29dfc6fb0ea14ef614a833506114eee19293b98e0a4baa9d4c29506864ea49d5537f8cd24dfa9dad1ed27694ede6118ce903762e7a9dac85d0a0d4ece27c84f1199d4ec60f082cc907720ec05553af8cda1d4a9d6c10f0279314e629845f18954eae1a18776a753194c18753a783660ddc2e353778e2e4dda9d2c12103194e8e0398126a7331c349cc53a1864e4e7e3269122a7334e64605539d8d420e942ec539b83761c2c2d853998e1230aa9cbc6e10ee54e5618b889aa7270b8c1ae53918e0a1d429c7c7110b8d4d5e19c832726ae4d643af538d85c61c3c39f538b8e3222ba9c4c0f703394e1e14b81e2a70b18dc17c53838c6e1d3a9c0c45d083d4db6336936ca6ff0dec2da537d97ea117c5ff537b86021bda9bcd1cb0cb54dde8c0918d0edd4dd642288daa6771a8499d5373811600b29b8c66f23012f863498be0a6271c1c98944d589e613529b7c4f3097d4db63378b80a2a31a548a84415882a196a9b5c32326d31c1c3a853678c6646029b2c6fb0e0a333a9b1c79511914d863c887a0a6bf01f403c8522a43f09bc167921ea38312a48e04c758df64b4261cd35f18720c5463a535f86460c745f5535d80ea01e40ce535b8bc617029acc6470eed4d5e37787770ca60c1a5d6d35706460c7c5d6535798720c945b4535580ee0e1a9a9c6390ed54d4603984a4a6570c8c995530d89524c329a7c67b07114d36354865aa69712a425f5349864a14729a3c84710fa22bc26182a10e5d4d161e081f92433486423a534391b61e148c053418cce1c0c8c0533f812a034299ec08f01594ade1f192b6a6770e9422853398d421bb41d285d90e66139299bc7050e3e13c499ac86d0af14cce37b933186de0e12886c337221921be40c883c90db21bc436878521fe4cbe8c086310ed54cb62f1838f0bb14cae0908188a65346343a753278e1e182c33c92370b820b9c992c1af03814c8e0908323098a1d3c990c84b11a54c7e1b583a6a5734ae4469531d8a864b8298dc221018209a298cd00d201210ac760531790360dfa98ac4af073a142c272531386461d3a988c70525a14c3e1be882100bd4c3627984d2a61719e4389875ca61322c43958877117118768089009099e3e322dfc61d0b7d4c1e33d838322694b8e33c92e2a60b024c06453038e1e48dc1eb873ea6031e1445d475587b61d5297fc6fd0bce1cb297ec20d0c594bee3f8878ea5f3057c09352f78376236297ac09301a14bce80b90110e523fba978c78f0fe209f2977c5e723ef19a48fb52ed8a861662975c66f0e9d4ba60fc81eb11494b9e09892e58f5a1e02971c7132269480603c85130e86480439f52e18cfa1d7296fc09323f94b7604980caa5b7043c0b952d98b1a1d0a96bc47d07be1142141c283050201fa19fc33f0d4e1dea96ac5af25a712fc4258880a5a319b48c052cf8cfa) (q (ReplayFast.packedGroup 6 0x4f2ac3c953129e01faa1ac0472869561600a801d00fd560e009801b00fd56068b98126aaff0ecc2148472aafb01cc03b85228873162421c9100aaf7105c1c25579841a18aaabbc6a10bb555d604780910cb555ce26d956ea8130404a0441fb8b760e1a0d5c1fb035555c621580baaadf056c9d6483b807203c403f44758772036c1fb8081107611d2412c3b106ce0e541be881b104955b61b7838aa4b719cc92d425384a6097432d556b81ea101cab4c091015d559e11780aaaacb01e403d85d70c59558e2c1819caac3056c26d813caabf1e3caaec80305a9137e26f81130279556e0f882d4a29701dc8a55559841a08142e0444d889a4b72001c82923da000c1ca555781c64beaaaac4a3093a508633b8422a2ab03ec8aa4e23879a5082451c8a31c4605e47164d7d9afa06140bc8d14aaa7133c6b84e0b9bfe15bc7055551812646b2aa0cd850ae6360a6e5d5411b5a372c1558d4a9a7b035c69e554f9a8a05346cf554d8bd63302aa5c141020204ba64fc5e5193d497e2d185a5185b30a461685eb185536a66d4925f1b6955260a881491ab1551e074808b019135f66be81771a3d55160108126aa8705842914c37879e0e22619cc3718655506aa08d4d054a351aaa0c2a7055236ba6d4c1f303da36a26d8c037006a36c2a9fd53f030605e46a1553f9a9a05d46be553d81ba0394692553b882e0e2a6e0cdc11a3e06046a64dc183063702a9cc01b00c602baa9bc08b019937060c28d129b7336e46e381e91b8136e60fb81ed1b7154361e4950c9bfb37f46cf8da30ada36726fecdfd1be215bc6fa4dfd8ae615c46fe55359ab215cc6aa55338f6604c2a98cd9d02ea360aa97c89110160be2a96c58f0eb9332e0ae812a998b33142f28ccaaa5704c442b85048b7b132c2de5529821204a261bc5e5186d549e06a91ecaa4b04940328ec4aa471e7405c4d6f8b4616a46b74cedaa42339c2fa8cecaa43179c2f58ce8aa3f45043f9551d808e010c6b4551b8de216942d384e909ce10f41d455199c1e380c3948dceaa2f168c2d49515840e071296ac66906f64b52a89cde3097a380aa88c5a30b4e0e22a87c8630f1d54362d285a709b20eaaa85ce031bf215cc6d3550988160f341c352278de6489a762c03b1d89541e0af812aaa0b168c2d2806900ce18a2a21c32d101e226a694cd2903023572a0fc0f528854bee3c89502a5674bec13c510181ea1272777c1e30591363e2a78afc9adf08140e242919b2a363c1548d44839b37ac6fe84cf1add06a610a81cd036e0a440d44edf88562332762c109011a46b2517c5a30b4a271603d80790c5126e607d84a28ecb1c4c3b249ad8d0a1c5c8cc40518086014475847938f26141242fc2db10be141a2dec3bf0ada10a41ca886f08e50dce323864d04d101560ad84dd0792147a028c0451da20aec76f8051008e3bcc8a78eab06e63be40ad84dd0792147c88087110e663bbc0e180551dfd0dce8a78eab008a3b4415d8edf00a2011c77985bd097a3bbc1e283728b7b011476889ad05523b140e185b90e223bfc3948a2e86e7453c7558051008e3bcc880836b09c216dc1b98efe89c30dac1c4437380a2011476882bb1dbe1ca451789c5097a0aa47778ec50b7a0e2202acec5055216b44dc4051808a3b440238ef300a2056c26e83c90a3e012c16082bb0e7a175c9594051808a3b44161805105763b7a029c3e908ad014616780511d82055c0228ed1008e3bcc6a082c122f604f427086f680a3011476880471de6350402884e12845014677c941f008a3b440238ef300a2014c02a83730bae3bfc15d8edf0e520b6c3ff95038f86065a1b9c0451da2011c7798d4106e60b0c15d917b02790dce03d83730755507e0228ed1008e3bcc6a085730ade3bdc77e83c7283e0dce1b9942297731c1c3818bb8860f0a6c1118306aa03171c1039134978f11ac2328bc69f633ec472d817b1e5553fe0b08124a90b1bf4a4254fd8cee12540788420a8f713f438b947b0af153ee0759304a9f31b1435f865aa9ef2a8c2a68aa8a3bb196411191dd0a6553d61f1853d0a6d46ce37a91b2a9e71964111822521f1473e34c91cea9e30cd41b054ef8da20d5c3a154e9a2ae01fc3118742886f1434a748499092e455c39f87430dda183421b84e4a9d31944325859b0d9e1b240cc94e8a8ff51fc45c54ed87c614caa75c205039153a63109212a9cf4ca43b546d3a4261b4636986470da1539633b84910d9122c62d088b0a9c71a649d554e182ae04f2a6fc6f50a4a14bc87d830ea9bb4604a6dd3010e5553662e6872b071e13bc272477b8ac61deaa6bd1ad224d52b6a5686b2a9ab0e3c22e8450a6131a1c2d085eb2611534e352877aa9a321dc46454cf91a2223c35954cd86721de28d9c53b07de46caa65c4af09c953261d284e4a98f178c35954c58bea1caa9a1c6612685530e046830aa9830c9c89154bf83be00b2a5ec33d241952ee2aa9174a973078c16254b787d21142a5ac555256d52ce43d872aa73f4e7c3b154b1a33218ec17954af8e5a52b643e88a0a95718fc17888aca953182434b86c8a94f4cc41c2836b09c94cce99985c6a94b0d5c39f54a38b5e0fe4a50c833110144a61c683d12251527e2ac8774a93b081c0e4549b87a20e32a4cc60b0e81525e19e8776a92b0b3c277873ea9270e4c45b48a79066229aa48c6850cc6) (ReplayFast.packedGroup 6 0x5212b67c1e1058959c6a1996710c4d5b3641e957ead971aa42284e438e36390a454c8a90d6d5b2603d96c780f218bab62cf412d3e38b2b61c4610d655b061c78432ad7f1c8445756bd83960b3c16256bb89e6130ab5cc3cf0709157e2af94d29a1b0f7c68656b7804a00a40b944d58e361352b5ac48d07115ace1e88384a2d719dc8b556b1815219c411c56af87b61002b56cf5b1cfa06047fa56ab8ce22242b54c1871fe9233621488cca3b71a1c8ed51b38bd61ad2686c47d08ad3416a7991b3061933ee6868cfb0bce3412683c5f51a0d5a9e28f8594ad4b16843ca56a3aaea02bab50c79510f15a7e07980b2ad3b191cb4dc65108355a6634486b4a21f0d048875697acee59f41c25695aaea4afab49c05f108211cab48c5c10b8a0f141b5867b07093f0638d84f30e5d21a643486029ea73d4c7e0817b1ced5a3e02783a3005907fe0ff81e2ad1b03d495e568b82b604f2a32c1e128c95a262798f7a99f317ac67c45358a6a196429b56878dea0c0429c568584ca47f413656838c5a1702a80d5010c5a44d2b40c51f02b6059c165567dacee01f41e8967ca37b46f40f1567f83c60b2ab3ec1c10b8159ee3328238a6131bfc9845679a9e646cc18756778b8e54040e05675852a47e42578171096a22cc0ed802c9e8f42047a384bd20ed59ce04680b0ace308341e5862eacdf0784b2c82cd058a00a4b36c159027959ae0f09433058a178c167872ca91b1a8c132948d0bb559a613786d0accf199c38185b0accb0f8c29b566387de00b20d8c1df0361598625a83ed0a65458e2499162acbf1a6c2ab8456a80350044d6552f8e9254bab2ec20d0c5d5206342865f135a17d4a40565b84224a8a902c6a3286607842f19204ac8f232431d9646a4f749ec93e56598c4e50cc1e583a6a96b12bca5a51e18ec6192c8f054afa95e1ad2a61c0b1011e530ab2bc321042209c488c92a32cab1f9c46a5329a6524662919c4972465481ea3e92072729594e1478313291d55362fa954ca8130504a04485f82a6217aa39c62128e5506e1eb941a80030ed400051dd844a4772a02c151280958ae0398124abb30efcb15534b8e0a4d2aaddc7172bb152ae08195ba826f01b409b46418c8252aa900c07b240148860259220abeb1044afa557181b655c2ab3c0df2acd50be0a3942eabc30fb4af04439880e10e20d4c59f03515166106945888b30ed422c545387ae514aa1bc20d286d4bfe38c92fea62b155c98a5651879e147ab19c3cb2c6556260aa958883f70f440fd557b879e55eaa42c65f290922c634688b0a95319cca54541587a2505205ec0d50179593e10181c4a7ef036c9fb53f381ce4fca974c71d25d14db6330936ca597155c96548a58e3a229244cc1411131225e38e889684ab07f412a552381b209f4a9187eaa80f03a4a03564d82ba0492028c04100a113861e284e0aa6f03a4a9b564b879e544298fc3c5263d45e61e29178ac93482446a8750ac8f450417953078c324c1ab22d59d0bb118de31886372819590e30b96418e22488ab1fc4110d9d58f61eb8522a3e3189c0f091f0a42b082490a563b841618bab1cc3bf01ce1e02b1bc0f501650eb61e3843d0759501e04594130d520322001d2dd0d524c12000c047099e501c00180012a6558d638885c084c3088413092b4a97f0134a5f56338bae0ea205fc42d017d58c6077844525b958be3258456ac5b1aa422a562b8ada10b4239562981e64af2b13c0ed260958968838472ac47008c8bb9574ac43194c32c845aac3f03d4208941cab7f0584adf812686db0db41c2515584164552b0ec09b0132196ab0dc3f12b39586607d820b0d8e0a2ab0bc0f9094956de07a95b6ac2b1114077849cac271a6c1ef96118cee196ab07d0f92c1b05bc016522182ae4882b05c67707be49bcb04c25301da22fab03c3db07f158168cf86b6ac071c3c98e560189d64a4427255ff878e0ea2a81c0d72a054fc69fa810327e151163ce87ad01760014097426b80ee5112131c26b0ca6098aafec5a10d06224aafdc60b28651d9633c8764abf30cec16355f78a6e14e42578568abeb104c04691fb2ae957ce306874289bf055c26f813d096e14caaf8c33d0ef157be19e9254abdb4d3c21055eb91a2492c2da55e9852a576e19a95daa907197ca4155e78b4e168c03d8388abcb03ac96e44df82ae137c9d68538abc712bc2b18532abc3009401484b502e614e2aefc6ef058d577607892bca6131c842799308abb70b8c16355d98df6539aaebc0ad0839575634b85d8aba70e4c2f388b6ab170ee41b384292b15574626f86f6ab9f138c09e55cda3da217428455cb88a6450cace83710d42115aae4d593025d50ae08b942aab8f003c0df559986ce5662ae2c3bd23d9570e0d081ceab8300dc1dc91ecab7f007400a816107a601faadec3c900fd55c60439570ab7700c40728143008656baa90d521167d56e6415805eab6f10340575361a6c24fd2360c6c10c5d56d615482dcaab70aa4aad55b38b1a56c60b28522ab5f47b43d9812eab5b008405655ab87a20e22ad4c3cb0755569e07895a5882e02baad1c1670e720f5c28f55a181e202baacfc0f1015956761b583c50709566e2b394d2ab330ecc1ca5597841a01faacac14503f204bc16d959390061ed2ac8c08101aa02eaac7d469027956361e483a6ab1713441ca5589820e)))) (q (q (ReplayFast.packedGroup 6 0x5ec6050930b16515ebebd7979199e60cf4bc857afabde2ccabd6c28f0e2e5032bd5c1751ef950361968693042e5032bd4c4af224d5e9e59480a10e2647d459657a5ac3a05cabd1c6ff095213cc90ec79524390a7e2fa865f0e2e1bfc46f88dd0bfa492c43e85b1053e1cb22fdc3130bf517f62fa859f0e2e1d1c37f88df11ba492c43e96f9115d17ee14782130e2e1d1c2cf866b03761e5c374924b0fc61fec904939b254608ec15682f30bfa17ec06f82d3065a4bc2bd0c6750ec55e7e17c979da28221e2bcdd6bd2dd95e6646d88072ca55e5e3e08196af271a541ed8892af232ccc92a8b2c91670a1413140a19662028419a80a1065622cc37f8b3306762aa456b8693042e0c7446b978481431bfc0508b1b095213cc560977f05264daabc7c66f2e1f1a4cadd4c2182420a4a492c1db0589248637a941907da14ea29ac66f2b750a4e467884709850286b8787170dfe1324bc88295151e5e3c560866f064a233c46488d3024221f487f87bd2f265e54bcc8aa90d261dac0508afd0aa24474408816b2f2d0286b8786ff2f220a54bc788c921fe1c5c54783251582048446987bd0cde233c43e97932f2a5e6455486930ed6151c10887f527ba23444928923124248c425787450e4614d42a283e30a7605ac0b8816f031206348d680dd0142449c0cb87150f861f141498b2b18420b3c397872d056614049e14c21858a077ca5f877fad1e0f761c0837485271684b6c83dd0efe12b414988ae8a6b14d4299952907b23082bccc2eb047a47e4197816b0fb65e5e0c4818d0f8203740cb57958dfe140c169872eaf271c5c3a6932916561a4cb358aa8af2312bcb8787170dfe2b5c5609791063a4dac090828f065a234446788c91552222442387f510fa43fc8a082b1055e06ccbc9829705325e542a385610ed61a4457e579595ae249c49196630a8a0f8c29d816b05f2084c5475663acc2598c2995793859e1c5c37f966b058a2cac0e5978b114a5bc459485e30e522cb426386732de55e4656b8ac1063a4dac14788c921fe4504a58578fa3021d44337832316cd5e2e2f388a4ae1f22cc59956d98b425b62b44c5e72735402e34585d09ab704a47c04cdb865a5d6a459c8b3166130866ad91509167402c1a1877920160d0c906834324aa5e2c3918519052a1bfc9d4816f0a5222cca94970f03965e34188875111a2233c444884718422b04b7881212d12336abc6d10f060e078abc5c3432e7d5c3e03c82df2e1d402e19e8b310dfe5e2c5f38323024249543a88c6b11a2233c444884710fa402cb5d8c5ea0175db462786870ac6512c63487192de217acb7681cb0b9a1cac16782c5071e13bc805578bae7e5e2a610c6ff1842336409096baaf171bfc18e8751119e211c56081212d762c6abc4c28f042e0be2bc3c5f519cd5e1618e8750af071c6c27984a910a621f4269932d1c855d4618d93b8ad070c5cba85363851e4d8ca3e567d838259f4b41578181d6032a5fec0f703fa0a2a5f8cbfd17e15dfe0908ac0a8330a5ca0c577da15642cc394908c97fb308c2308bfcaef702c4b3980910a715de6b1b969f0d9d5dde33a875caeeb01dc1c25773895e158c29d5771992a33ac8ad8c269fe72dcc62380a91cf602cc058967327ae01cc0108fc71fe6049c0ba8f58aedf1a9c3bd576d8aca534abb5c16b22395da637382f2aecf02a4a9496731c695d964168400ac8b1a5c304964522695d8e575837b16515d867c090ed097a433abafcfdd02ea3e02baec69b08fe1b32badc6932331363e6c78b1aaeb3168c3899126aeaf1a143309328aeab04847c057538d0a56eaba8d6491135476634e91d8ae9f42ac85084bd1ec15d3604080d501555d2e1e78522ae9304e4b1e57478d4e4762ba2c17102de46b2ba1d61d2dc95d0638985c6ae7f158c3bc51898aca4622b9ed0131f02060474c573b891e0e22b9cc3030cb51ee630486cc802300443dc573788fe0f7c20f5735879a0e32b99c6e7098538fe0c38e3ead8f58f41eb96c6ae631a7c2ec53fd8e364ff4721572f879e0e328a4d1492c0d5cb64478872ae571c4c33c85c6a5a713f437f96d10bea4b4c92586df11821caab94c03f007a171a969c6ff06f64b4cb68572781d622fa453c8a70d6d5aee25496ba89ab12a426a5725ad0a076c8da57238a7a5c861f18420ae3f1824a19538b8b424e2ab8ec7fb11a9584e3789612ae3755d405856b588425ad42115713a2825c4ab8cc6550ded5c5e35085d8ae2b1c143a296bf89525afab89c63f0dca0bcaa46c3e90a6d500e286940283bb0774a4657118b5a0dfab87c13d058d5c363889676ae170f043c854d782de14bca6b57098242272ab83c6a908ad5c162f1837722695c0e1dd95ccae0313bc26156ff8cf658d2b7ec3db11211d5633686950ea95bee21485ccadf31cac25c9484adef178ca1956f5809a013c2f047d5839e1f543d951b38d0646cab79c3770b855bc634185eb0e32173ab77c033006e1312b76c5eb0e321cb240bc67b0b851f1e40b87c6add70efc0a995ccad7f1684b5f5173a2e604a2b74c3e90aae14dab73c4612c0d5b96a158172adc719ac2d756e1897e212c3e456df8b421a3444856dd895e1bdab6dc55529955b663468892adaf00ac1c09676adab05ac17c4e438dfe390a7e0c6ff1f814dbe254936ead871a1cb6156d38d520fa432d56d186f6) (ReplayFast.packedGroup 6 0x119435b57e788d6198c35b57e58d0a1aca45cc69111711ee634b87b8afc721b42ba53798d364de2a95c1472a555c16359970507f95bf633696fcafc30fa42ab853aafbf4e9c88954c58dfa5312beec54d0ae92fbe2358bee90eb153443a57db8d221534a3d569b8cee12441eb83cf2d365392a29c20d28a516c637e86690b615f6618c831516d15f5e2438730a3c314fc8f052ff83424bfabe0c4912f8144f6054867122795f562f588b0afa719d493a52ff8fae1f340e892ff037d5f4629f8c04a213153488457cf874a13b292bc69b0cee495abe6c54d08ca15d2be5c675249d5f26348854f0ee55f1e7b08f2702f2061478c941d1c755f1632586510d952ef618a8bbcaf871a8c2ed57c18cee1cc2bdfc17f1cb15ef624886d0adc3167c1bd96e0af771a143488b02a3632b449ce8ada8eff4abc8d8877f00590e0633d91b1070200b2bdcc5eb112d0e061c0841aaf6f0c7cbdac21104e25ac23b1c67d0a821d8abd9c5450a65317e43e86ff0b3e317ab3dc217063202a413882f30f1659eabd8c6372651317e62f88aeaf5f1694b6e57ad8d461762bd3c5ff0c02555a8f3d1e718cd477e8ef875caf471a5c30485d8af3346349a042af82420c541575713803a5c4a609c6ff06f6304abc8c7f505595dfeb4785e0aee30c7cbb2c0a91c595aee37f96baae27019409350078412401ab7cc07305155b461cf8374ad57058c0ce567d87b22932b34d79913595916090887eaba70f8c2a091df258d17f62fe89acaab3179c335887eaa3f4b448c691a8a90b12bc29d948522e9077610e81dca707201c3c2938305e552161f18544a7fb158ca2552ef87aa12728dec2172f25317e37f85f52df1304e2fa94b329092e5ea948129053a0c2251cc749042622e61ed96aa908b1bfc97745fb8bd617322e0c2711e95140e348876a853f1c5c8f441bd8cd619120d2c15d0339028605085030b820a7c2fd91bd14721a143a385f50cbe167c37f84a909e6390c71988c1117622e4925888f108a43fcb6894850b621ad435989ad23520de40d280e708e620f441c87cb0fb60cbc13881bd0546130a51cc5ab18be304ca6093c1064e0484111952914722e5a634c28f1c6517ee14f85c101424ff42fd935718be12a4279833d2eda1de49068777189e151ca8f8c68a7fb4ff419e8b32aa3f1a04ae953fd8e920a7c28185c10bea197c2d5859f0d5a1bfc9fe8121062a0a3c43f8b971c671bfc71953fd8e4614646098c2709e643c490686249c6712a49fe429f8a0617040508e33237a2b04090829f135a0cac2d58ad727820c9c183951ea37b5dfc2e085030dfe17d432f91bd1581499e88a89aca37b0c54147887f151d3fce2d286251c1d38ce5288b3299bb136c1634c858cbe09c49cd92672545294619e973e8ecb0234ad046e9851e0ac22e0c5c11652028452886e901421d942a08ac1151e0484391851901420c7c64284f31fe63d64a9493c0990b317c6428335278202a4a6195291c591ba605087130cf2168cbd486e88bf71c8c28c80a1184e31bc5d18cdd02420c7c9e0832709e654a47ac45c19652028439185030e2619e42e087172cd238cc28c87491582048414785fb16351706b228311014219e4389874905d6140c35686ff0e4659a4bb2930b237a2e8c6138c9519ba084c090828f095213cc38d84c30b825e8c421832b2e2546f62d1833d22ba48343bc85250dee0a6414b967d237a01e4aac813d05955d962d184af0dee0a5cb4b83ed2d6e5dcc599566981421c4c9675645a2b20282719c6852e52168c17584af0dee0a5cb4b801f004a5adc490911d0a8e1dac46f883115d62a3c8d18afc90ff06ec9cd883590fe0ac22fdc4f31c025e8a281c503106a17ec0508e332c8a0c9c8f38be6ac8b16ac560812123ce53049e082232a3f54a40e38a37151d479e5b9915b188d38ce2fd8b2d01421504bd08a51864e2b5a526c16b0a7517ee05086ff1c6629445268b9f0632308c09085fb22b6479c2538c9302d60f8c2a085389c6738cca8f8ac11aae2a3aa8fc0a10cea1d7437697a106221bfc1f1853902d62b040908a8f23cf0a3c10981bb05f2547c1584e3395822a3c05085411aaf456c5754cf381520dec335924b10621f8c8fb84032d62178c66cc45d2cd12f6634b97829473071c51bc1bb063e3caa41ac5030b56028451b883519e64d5c6354835abde31bc19a8327106a44e251bc0a10dfe5e442d595ef184e048418a828f1746084c0dd977105620f8c2a092cf0fe61bb48a096d50a7120d62a097711745140ebd397af165a0284193850315ad1cc614291e68dd32dcc0508713259e311c0548be70242168c25786f705320a5c0949697004a02c471d450381420c9c18897b10a821d6459480a10cea1c5c3a387232c8a146428184f31582048414797a31aae04a401480272d2d170605486ff09862124426884b0fc61efc46191132d62063c0d9826f032217041b085e3059e1cc2281c7230a32028433a87170e8e321451c8a3718262e5c090828f042602a4bd68bd9050a1a74b8f833b0d9e5de466c845d0b42140c719950719960d82281c0a9024219c437f85010a065d9441a86e90972100abb2c0a90f7e1f9c0c791132d6206e4aab5645814219d42d18747095e591437b8299052e59dcb4b8377004a05cc88e8aeb151e2cac57e80a90ce2084c1ed96d92ec9)) (q (ReplayFast.packedGroup 6 0x356ebb98b4b1ab66396590854b1659356e56e8b2131ca2c4c49c8935127605c449b816f235a05ac56381210646356c29e852b15e262d405188cf166e211cb5d8b470e22449a6adcac7162604840b78d5ab1cb24dc49d854731c9639e590854f16056396a7991aa9a0b14f423e841c814f3414b3c83110656472446d878526da1d4a051c121316a234c3de818d0146029c0c488cf108e234492587050cda0decc33937f2646131c0f983c3036e12ac2568151220961d61bd9874b1c70dec7b658e1852e1bdabb9c33d2ee5637e08e8790b1bb4dac56357738a8e1de27d2c4cb099e3e92adec04f2b795b8638496e08ef75dcc328877aa3e30a540f091f9276247c4162815982b24eb2c6dc31b04260cb4c6cc6931f514e169c293128abb15743bc58d78d4a116ac6ac3df2e0d634e2a68b049153198c344827111525ac20dec833037963461e383aab19f09bc131518b8e42462ab8cd7190a751dce38e8772b19b594c88a97c8918b09c48ed4805900a0be2201c6e30dae1b7437288c487f7100c31a83fab19716942d1862ab19307e48d0540ba622490c9bf4fa99f52632436d940ab193466436a8fa8b18f48340f158c5a59e0f8c2a0912cb187126c71858c18cc21d3aa58c28f296106f62cf8749042606f2c5fc66f06361d3a322c59f0cd20f6c32258bd8536088c18758bb8e0e0c7c9dd8121119e1fd4159518b8d1a462ac5cc201059562de3868121056162d63369312b167023401658b186760994141813905c20b2abd8c13b0599591e0dd91128c6f18dcbd896470e9d45262cf9148b00f0f7cc0358af8ab21de2c56d5ef169162ae2f388b0b1530f2c1d451518b3e4542bfcc6692ff247da8dec7492379124e29e83e33146108c24992bcafe31c64bf858a7a3ee492c46084fd24521b7c96a54d98e325362c52c6770922628e1f1853d083558fe3298677011e4afcb1f5895b12a47dac50c8cf2621627eaba80aca61b1c6c986589d8bce225ac4dcae1065a2acac4cd7fd273a5f3cba494c8a69713cc9a558978bc662129a5c37b26224c849a55895a4864c42c49c69b08a162461969480b11f08ec06f8234b11b06540c4588bb11615ec07180dd0471622e07380e104715576aae87b4b113199c46d878528ed621e27e80a0a2a319ac8a85799af3247fac42c69729c9620e1cf8450a9131bb4a445881821205cab2fc3e92cbd4fb638b829f27da5312c3fd18d0ee15fe6a5097f8a7b313c49ec5879a77661e4468587d8a76160c29c550f8c86543ac3dc0f3283961e61928cf2b0ef0e94be7933b27a604ec8e5587581523a2a9fcc7710ede18ec9fc514986f619a48a458738c561b42accc4a909e212fa9cbc7470d220f6c448880b11be4e5c179514988be4522437d59910de55fac38c5e5168161be13a846d0d6d61b60548e8cb0d71a143b851378bca22c2465c46528ee232c89b586981f6127ac33d1f724861d3abf9c5e52fe55beeb7d86b2ad7b0a2c1b045cf919e21f446888890e321be437785cf2d7a1cb2c32c69d22d5618e0b5911ab0c31984a3b585f87c614eab67c6ef2d9d5e169d880550c4d235e3498217065a0c7446b9784b0bb011c022900aa6034c04988585b8d32527ac2cc53d2261615e34e82850d99553638c86610bd65372a68c6612de253448c04ccf956609c454c4bd18d0e1a245e84cc99986333c2f38cc8998b55346624cff8bd6179467f58558c2e1b42a87c22b08011816a878604b0a714349c65851853e613e23584a0a66b1c1427e871726694b6e04992dab09b1144c25c3c9075561262ac95f0b08f191ca4b58458ab65622acbc3d52b2d4f3642488310fc6100c1ff83770c864f32c21c54b30831c7c8f4583f8a9260f623286610aea232c8c0583b8e2e1daac1cc5e3273560de0dd82b0a8e30dd41e69470b06b0874b695833873a114ac18c3e32ee550fe3d887d3287d60be04080b8b05b1c3c3ae582b8e6e135c37b5829a1063d2c25e9078b04f3ffc80884bd1e4d45360548671229960960589673044a0c329d1c02127455e4688c832103765e44467534d843e4d32c11d66724864d02c05c677301560868ca81ab0bb55a2633596889fe7168c7f957858e0a5e12b88c3bd2e215aa60c096a8adaf19ecb6b565f890e597aaecc0db2bb102fe06d80be826f019409b47b98ce61ee2be4c71f2f914dfe384937ea0171c7480554038aaa500ab9bc6772e6d47de38491f683630a5c0d8539b8cd64e6aa2cc04928b150de1eb9436b03f459c03f804908a54d1e3809346b03b01d431752698cd64e6c0dd9268b03744cc05c560786f61cc4927845d0bc6581ca5091f6b0332cf48ad8accb02f0c5418c8b6ab02b156429f981523be1944a4f58158c8e527ac09c027044d60462488421083a2e6c1f095ab29c9603e0d585c2b01b0f8c33e854123bd602e24886ceb013519c8a19736b00f11fc228580586262ecabfbc07b2fed600e0548e96b00309bcb5857f1afe24d02b94c6792e515fe61bd97f8afff18242e1478b8f16444a43dc073093921162f3884510f648a2bf8c5e72fe15ff62aa84af2ff70fa489094c90b164cea1c6c38d06e945261ed9148aff3117cb0357f780e6127aa56c6830bd652b2bfac68708ca1acabf9c6830d655fc69809228afdf2d0c2f58b48a95b52b491457ed842e0bca8edc66323b55fae1b58386afd3) (q (ReplayFast.packedGroup 6 0x37546eb8dd3008e1cc4367992106ae36ec6cb81e7280a109c21580cf1a714fae327864906a21b3a91ccb5d187e35bc32b85a322465042156cb5d055a321491c95152a264fac6ed551596ba0ab464286572a26376c891923aa4732d7464292392a27193c32483510d9548e65ae82ad0cae1bcc2d18ddb1ade36d491c9525061a48ecc958c3ea47748ec190831b17d948e61568b5d1ade36d46ed86571a5a08cc5d98b6b224648e29f5cd6f27d630faa3ec5a30b4a0834a3e4dd19a3e37441fb8dd4a8fb0f4431554738cce619a941d5131ac9498610081e29b974a0c6a24c79a44e49825aecc8516ba372c63c5411b25e31ea6e5c6f31a120d3c1624c7996ba31e4642864f0c9250441a586cb324a453c6e58acca8232d749138c8524c31bcc16382c502ae193c2d186490b4a1b3c36583d501f20804a39862a96bb32145ae920729e20ca2903c6f306920b14684c5a50b523422685c28531f53426143828503c5340e19d828506c12d7663c8b5d19f2340cc988b6a9a071bcc6428b5d050a0a1c8dd82c50656195c8918c791a052d7632b912318f2168c1ac832b06762d74681cacd0b46340c63d992b3259340e2d19119064223246d791410376594c6394b5d974a2ecc5b58b5d16f2199c9034c79990a193c2d186490b526464a8a86ca855b1bac2f19223055930d62068386855b178c642864f0c921b2c2d18c351a0229a415685e318f2321261ac2ad0bc632142d2947d1a1630d46848c79aa2e546261ac2ad1a16340c2f38c850de6168c2d285a9050e0a140e291bb28220b1419a834918f20c6c9308c34aa2f33e40ad92270c9e192490983d30d9151f653a85e714fd50465d885e71755343e88c947d16f10ab61568d0b8bc61924642864f0d950ab61678d03190a168c2d2826f1a160d4461a9907055a2e941908dde855b343c2f38adb055a2eaa687cbb118f20ab619082ac999b33342f38cd49a17178cc944d038dd6178c2d18d030b4a342c2f392231a1d33e637985a50b520b1c12a9410990b1bac5a58c850bc6488c67c4c859c1e2b34c938b4b0de66494a8b9911058a0cec6429931a29e372ac97d92b176664b61898dae990b0c442d18ab5167a321454d5911b24e6442c95cd0303762ecac94c6eb2445649e5a582e319f23fcac92c6f3058e504419d9920b24736dc6e4822f1a5d648610091bab23f168c2d2991d80ee01d431458a98b4a169cc544cf98b4a33e42fa85e51a1133e62d185a519f23402c8dc6b11b91096e379825b04ae0b12c8cc5a30b52593a156c28f0e16084c0dd92a30fee0ab2c8bc6550b4619242d383cd08420e2ac8ac73f07ae48d2aa8c10f2aa1644e0758268b223168c2d286eb0c4a080439f990f87ae18a2c86c33b06c1642eabe990987a6128a642c2111909641e16f82e30c92195c327912306a21b2c367990587aa632ac81cc3d0242335261acc3d185e179c61a59018c9a194c36558ff99a633542fa8cc6b1fb17ac5a258fb8d3a4a9ac7ccf671e96091c75558f787a648cc291521787a6485a823d047210e08bc74d58f581422cbac79d01321ca15c487958f1a02643b42b990e4b1df04840dd8f36a07f41fc81f822f1d2563b601581df075158be323962eb1d734bc6b281811b4d3f9601d8039007a3cdc73181811fc928760508a1ca5cb0ef497258e9a8321bdac6ec66d0df617aca6792d0b1af1884311807eb1331bb4053583b893e162cbbb58378726436abb9c47d08a55d9e77b842f21a95d6637d954c9dfb439c86e842b1df953b625794ecae9312bc276571d895e029ab7ec3e931ad4c8e03480650a354c5e7498fd702f63de2888c71922214bee348983aa5c321cc2bb469f8d3e5bd26adc70f25c133c61e483d308a1294e30685d8949f0c8c9b5971d056106de01483a680235dcc56e8011036e2d2c5a4854731ca211619391e0836f06dc5a545f18e3221120dbc4af0a8e06dc2f8911d02de05c45278b4922421504578911d02de24dc0b8893b235a2c4c2578d5b168e626438b8b3f108a5d6459b4a4f949e294c6788cbd235a02845a38d5b8e1e449a2f8c1b7165a153458141b7969252d429f94bb158e2bc458981212ece2a520b6c0a9020b048471d40a78096013c2764011926e24ec6ad84af15ba151c14a80112f525d14b8c4011aee62b745a585471ab64c5c0088b3f0d161c74a5a8af10cda24dc49d8939126a15ac37c8ac716260c8cc5a8121119e234c43e87bd020a2d1cbca9329014e0cac0b585cf031206342f885f301ba4bea082cac7127624dc5898323296a2bc449c89350e222cdc051816b014d004614a94b515e219b449c89350e8a5ff4bd78b030df21a445638b13064662d409088d111a6492c3de9749168e1c4459b859f06f6028c9bf96fd26460414044816d036e12ac00857498cda24dc49d871726520cacb3c816b031a02a454a5317895e2d2c2a3893b126e2cb42a68b03223a05bc0b891ad262e2cfcbe7939d299263a4ba4531792762d2c596854d160644740b8893702de46b4890816b0e8a1d2c38e868b2f521be4c6e8ac7119e23244698323108e1fd487f87bd23920cac98b8b470e222c4c59b8121031215bc2618a950dce60da98bc8d30f7a233c43e8847158e1be42d08b2d127224d42e785e70be217cc2a28b1307e2621c0909795268e131cc4684ab262e1e32c74d3392f51) (ReplayFast.packedGroup 6 0x378c7048d4b0dd61d042f492390b46169c1c584171a4e349468e87290ae614f45974d4b9a9635ee2f48de3030205dc6b099291b15352e2f48de31c0a06040bb8d4b325235ea702ce050bd21bac3a08de31c1240048838d592a2201ec09281771b09441e6f18729165e168c2d3853d0715360e6aa81251b0540060c085e89c0b17a46f18e09247238140c095349bcf379c6f14e058bd2378c70492392a2201ec09281772a8137fe24a991e9bfb08348db4dfb9a3235bc68e4d879b0e05d46ae4df59b0e05e46ec4df3809663426f6c70b10fd36f61df8473243614126d2c047008a36f26cac1e5237636a269ec0e51a7930160508c04986737fcaa98dec9863169492f8c332a1217d46184c35820654aa39dc3f1071517a62f48da71bc648646f18d95186a592c32786550de2168c2c184e109ca11446f78df91c063834214873a986b3504a338c349b3f646c7074c338b4a30cc92f4ced99da2cba6cad92f1bc53626327834f0eed347e0409522996732145204ca58b4616943639234986b1954324842119492e1625484c48bd3378c5c28c350bd23684654c5a30b4e54ea2f4c041016a193c32a85a30b4e1bac68b80311b760354b258da11b3e48e46f395072002367422a8d9b071656ac6ca874108560fc46d281530e5217a261acb851bc6168c2d38c351952592c91c8de71b12347cad58cb31be6377c0bf8d2e9be71baca8383550e7e37aea8c8b471a9b383cc8d8df89a3f378c05a8ca91bce36246a686552472193c22a8deb1be6160c68f4df39bc648e4b258df502f6349c6928df31a5537d66f192392c9635546af8d591be710ac39d4d1f9a3e0d54379935d06a60d2caf54d4d9bce592c37884e50b06486268fcd4d02fa05ec68f4d4d9a2605fc6a64deb9a4605ec6a84de78b4613826c4cde3195248e46c180b51b0210ac6c495108e77132c2b6873a9b13360432a8de32472193c22a964b1b0a1bc403b807b1bce558c2728d8909961cea6f3c56b033932ce32786490d9130d605a8de30c9e19542d280f1186a32cc8bc914308ae156caf3819c99672e146598de30b46169c7048583082e47541c34de5a2662262659cde3186a32cc2d185a71bd6592ca9d8d871bca0fc4c924de59be637946f38df5220e57626f9cdf32ae21e9442095d91bf537d606d93f49bd7168c2d3953b1c0932ce61a8df90b4a109c8bc842b194a105c6f44cab8c9e168c32485a50c4a2d743674ca58b46169c1c54c358b46169c1e68c34970b02d46f1864f0caa16946598dfd170a0234adb845722f232945c2955b0de216946f1864f0caa02d404695b708ae45e42768cab0b4a378c8bc964b039935a67028de909a235b2655c64f0caa02d422b8afa970b378c5c28ca9b22e54425c2c0b51bc6193c32a85a52472115c8bc8b85194b649c6fa842b1bd52e166f1964b0b4a45e437884e5194e073491c873b1bf238342b68e028e77378c91c964b194a4d0439d41cd9952073239dccab0e760c945c24ca99952132c2668d689953379c2688d6a994f055c9d6473b8c9e168c32485a5194e32a465586670e061d3c468924b0b5e178c2f285e70d921cec5a34dfd996602d46f1864f0caa1bc42d28da33262115c6ce9179085a366cb258d9f1bfa1394265859b19494d562d185a7011a105c9aa95a4aab7012c087955ab26348e46d0592f879a5442c96c0f9325705940ce4cb39bc632cc6d35219a3aa5442659d51100ee01ecab18e08995f03c40ce45e98b4616946598caf0bca17a490c59298212544403d8126b24f10b42178de4b24b169c6f185a3071564860728196b22b1bc4c89c04b009e13a29b9c04926e564460f582d8b20f091ca9158fb87a6550a676c5a30b4a33b2c68c10723595516aa280acb1671044b1b58a781e202b4010945ca7d701249f558678b4a169cc68580581d60672bcec505310e1422af5d5eb058957e69ae95eb8c9e195c8dd95eb0676644aaf5c6f3033a055cafc555b8b52169c01c98b2aa5b07f412b91baaa4b052caad5517828a4fc2a8ac08b257d34260f581ce98f3193c3248d0918f264843654c7998f2192492787310402641263cc2850c9e195c37986490dd60b8c398833b058e09a41b0928b01de31e4a96819caa13179c2f28b46a8fb0124026826ca8e71ad48cf98c0a823168c2d286eb322a1cf29f5c03b0b52169c0498109005931ee91d8c7b300a30fa9a0c5a30b4e1bac98e838a9b2336446cd4df79bee0f0c1e08df09bef37dc6ff52398b46169ca844d919b22172c6d24c85990a383a903c6670e0657ac9a04c859b86172c6f74bc59c1e378c2d68db6855b1c24a3942918dd6321415691f524720a4410682e3320a4faa148cc85055a1bac8fa92390c921d743279925240e1b3c5e29905271a4a2ca278acd05224b0c1b04bc5990a0ab437591f524721bcc10082c5159a0a4664282ad0dd647d41a59239324a453c2d485a3038e0a4454d8b3d06760cac64282ad0dd647d491c85e3062216a42d181c70cae53043358dd703764e6c5e28d47110608440c094058fce08ea91cc64f0c921b2ca8992069baf4e6cbce96529bab03cc6e9d5830159372e38498a69b77372c6d8c18102ee350a69cc20d32092d7610598ca855b2d74156820d190a1ab432786570b4619242d282e30c566414a3e8d6f00ee0f2c1eb8db127d6448c91c923b1b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x148cc4390c520853f8e7a8806d00d600ec01c803d00de01c40dd8a37063e396c0c08fe320660064ab19034a18b06ec4d5893f00da00e40388523310e4fb44df82851d2e08bc8414f519ea2400678e89a69f2f00ec01e8f369ea30c9c6b5803b007a3d44c7789d49ea30c4437e866b051e3c744f8812110fe55642f1943313ed3c7633e8541007200fc1f184229ad700ec01e8a2d1402270c0dd81211ad538164a38e05122d3c36a1985e312d64e6c4d54e059c0a01b40388d610a7e148c7868a631386456c4bf4f0d8076621c7be8d61007e04844db837b219938166b08dfb807200fc6fb895930ea26da6fbc03b007e37dc1bd81211ed937de01d803912ea37a605481211c69379e88c874f0636268a6f1c04325cd371e01c803f1d3a43441fb90e894e729cc4bb89bb1b6b06ecc114daba212449497d4da9a3f20a548e993c89b4b153497d4d958a9a1a44a734d8b8b3e48ba6c2c6610ea5360e2bf8774927f457449f48cb8cc2232a534ca352e12358453489cb007600f40dd915b141235ae2a08f32927f261c51a893f13960484036806b007600e400b803d007e01bc03898ef1c7629ac054970d0cf6282253ac37b015239a24f6c0a906f63a3249fd15d146a29fc49f8d6b13da272c147832913960c4437f8d6114d25c244c3866b2ab221fcb7b8a749ad7457449f89ed1ad628d401d97091ec135c67168f1d02ee3c326b6c14f1ea135ae4e58313130d232e2a488ca9a970e4c8c24d3f846625624eec9dd1ac227a2682c7190bd648a24a7c1e725fd24fe8df894e92630dcc39849238b3e224c3ee92a2923b1c2496a4901875213b22f7d43303c21ce416540199a7e01fc2a3833f2b065614ac387471ada1aa41f489170bde04f448e854b0e3e12a44918d05121224fc495837b0032240447d40199256247400c803f0a8e0eac4988451090e24dc3148d6a9203167c6a5943303c2178c8fb88790f2a0a3414782cd0682240249fc91d0d5235844a38d71126250ccafd85e3127e35ee9808e429ae335844a3866d003200f401f85c90d160eac228845d090e24dcc6e9311127e2344388888f298e17122f7c9171a9644740b58d7b128e17bc682890902e619b46b8910e9af744842a08d61121224ac47688e5a2b623ea2f7d1d312624474890817312461d2c345816b122e352c4728039005e00fc11e82eb221e0c442a293912e6e23444698937111e1ef46b3866111f604840c4988d0ae2064c359832f0bde17b48f688129aef621caa64d6d921e245c6b689470a9a248c29f88fb00765d526b6cd4b0a9a248c2a7891d296a24243368d6d23f2443c0b58d7186221d3c46987bd11f604840c680a911d935b62a689230a9e2474480874b296a242401d8039063a23ec09088ed06525d926b5c5e5218a13447cb4d05807200fc6824d69a2b6261a6b3c6610e9935863899728901f203cb294d59a31a4e426a5c70d11f534fe2a3833f1a7e561a6a1c04d00921964328826c9a7f34fc6a18d47923e153c4894d43809e012c2a397489a7f013c024854707d2451269ec36700be20aca1383949a6f16b4ae397109a5b08041e585d70c51349e1e297ea9a4b00c402095269a471ac41e092f09a3762248ff455d867a157268cd85f0a89344601c85a90b4e4dca2e5c6f10b9613a23a0c64f0c92635c36545cb878e546a02bc7413232015c06e874101ae3444a968d1b1a3217a4a9e8ca51a5a16b46928d230b96168c2d28b3480af1d0402b95151a79015e06b80571a8134962208d2680af3494b0f80492ab600e404591ad01fe34dc02b8d6c9a6f1d0404591fc9a4b022c3a08d2523f9349e2d285a72bfd34962228d1d8de61bac3789718995311f49e54ca587aa32923eac3670729016e3ea812e80af04b402b805b0bd2109c22284411ad237a409883670f6620a41ca474181c637220e2c1e503ee07cc0e2473b876e47b22f4cde32c96378c2d185a72b56378c70485a30b4e54ec39d8d1d19521cec2f481f30e8207940fb81c500b20aec69241c58b4616a40e28daa9a4b16942d481e3047a54b46928d471a32359c69b982f2266552a692c5a30b52071268ec1e50b4616a40e28da88bd332a439d81e50e8238242d185a91ac2071402c85e91bc636a46ca8db5047a07bc15d8dc71ae254b4aa58d3f0f6605d43d18d8b305e4d546964ca98e761d046f18e090bd2168c2d3953b02be04946a58d6f03e634640bb8d768e771d046f18e09247237dc2f485a30b4e1cec6f88ca92a76057c69381251b0a52ac8a78d6a99531cec6f18e090b46169c6ac838b082e4004693473b8e76378c2d185a719520e2c6f18e09247217a42b9841703023492654c5e90e7615cc3a08de31c1248e42d185a72a6a54ec0af8d8302ee349239dcde30b46169c39d8de31c1248e42f48d7b1c12378c91c8df70e8234746f38e051b4a17a40a882cf220e32a46fd8d2f00be21040bb8d431aa245b46c04d43a472350c0af81251b19350e2138d551a8611e421586b11a624b7c6a44ca99952378a883ce091bc6168c2d390012a7634ba702cda50bd205441678de32472168c2d39511071601ec20b953d1bf6017c42084731a4a05dc0c08d829bf700d40188dfa9b4b369415d951c9af7034c69e953d0116569268ecd1d1a9735ec6964d1d9bc632a470447419bc638242d185a71a961d04a9d8d2c8e83) (ReplayFast.packedGroup 6 0x3c48b806d00d600e401f806f00e2006419d91ff045650cc90285e30c9a4e04359422b824226ea10dc0150e96245c2a28705127e00bc8c188d1111e1984342800f097200f401f81a31bf61c442e285e30d6611ac09089b2834704844d3402f801e00543a58917097240d40308677005d028e1bd8d6a805f0a1401f84b9249a245c00a8705007204844ac89b7134e0c941bd878730f202a41148e68801f00547cb800f05d623b418d802f045623b2017c0150e9600ec01c832910c638b440f822f03763d0414289be801f245c00a87050e9612e401d8039005e00fc1b488e712b20c8c0078a2312f616ac33380612626192c33b88cf12c2211c1bd8df701461314717854502d605dc253987d1e3d003e1b48f9712ba087c48b80150e0a24fc0358039007e01c435686850cc2068c8c1800f12c223441f1888f0436108c20f853d08ba128c35996d30b5a17a210dc015122e1c141b49183119e211c7cb81a312c2003c01d803f0436178c2d685e51eda2e144bb853d081e25b49ce89711ed211944b3421b8c8e005448b8705127e0da48c188cf108e234444788891f2e068c4b083e3001e198434286ad12ba0cdc10f874b20664684bf2853d081e09bc4b8826527b211940e5896d12ce22942b0933b14e5003e00a8a230cc224fc7cb89170e0a12e4391823d007600e48c188d1119e2324444888f108e38ec87f86850e8e086c35a86b7078207cc070827901561e6c3e5881d104e06fc69b8603001e068426391ff0b7a402a13cc1f3000e020c04281bf2bfa21a43e7421b83de037c13c87ef0fda1f2c3cc81bf000e02aa0d1c93f002a1a1448b87050e8e08f401d8039007e19b48c188d1111e38ec7b88d6307ea0fdc44886b70106068c10d81ef01be1fac13c43699f2e005448b822b06d206ec40f83252772234c3de88630ede06449ef4863807600e4bb2481f8972207c52e89fb0e22431240fc0150e9612e401f924d00c219dc4fa476f802a1d2c19483370ede08ac49b476f89720a149354369802a1d2c48b84b9007600e401f89bf0ede018433b89a706f602a4717422b9f2e24fc00a86850cde245c38284b90e461d1c01d8039005e00fc71d8f711ac608cc117822b1ec263047a588d106a20d54444888f11223d547938fe306d20fd40f8814f01ba16b41de9711103e206c431878d30ba180a00ac0151306271c4728a65122e27a601d803d31dd239600a84b90e2243145028983138e379c48b4015802a245c25c8d610e1e0c9c3af867d11ca26dc8838de713e9239600a84b90e1e0c9c3af867d066e44e48fa891713d20dec472897b0a7e44ca472c917064e12e4387875f0cfa23944f4c03b007a269c8958960802b289c4ee89e909724e344d1895d122e01b4038801522b640b44e796030a35289e48b84b9144e29b44e381211306271c01d8039007a0ca451b8e2d14ca02a438890c51409289e51386ad002b12e43878d61002a01bc038938d0676488c314862728c617ba513c4b90e1e358448b8a2706223c348d689bf14ba4e64147866b244604842f1887ea35b12e403680710d3a0a1433a982d271a40b4a27851aa05b0a1425c806d00d60cec171985320594636386866b2c893c3625c806d00d625ec9c6833b05c61a741428f0d0cea513c816c19d06c1289e25c870f144e47d44bd8917097200f401f870f0ebe47d433e89bf13f60c4c0dd837b2059289e25c8a271ac21c3c8fa8a5ca2672584356806b007e01c44b884a5221311ac8655107930635844ba50c5807a00fc33d85c6a06b04844df5033807200fc4b0897b083a1174bf24fe38d0a1ad2786c4b91306381633a982c9bcf00ec01c816c9ad74464921910a98d319c48f94a6d938e0c4488789e90626260a4d7c9bf308226ba51ec1cb24f9289e01f8a65249a29e2511c4b9007e25d4926897a8edf12e401f89b7249a26fa25cc4b9144e24fc036806b00de01c400c8c6911a2232492590ff23fe3c3451144b9944e23b449f8d6b1c0a01b40358039007e01bc038801918d25e6446888c9249643fc14f92fb0972178ca198a6d14225cdc4fb837b221626ea25cc93f1ad63814037806d00d601c400c871718d2232487f876f0656233c43e88d12496289c37d97990b3e23b43a587472dc61cac25c88af051a59ac5394a27927e01b4035806f00e2006463488c921fe47fc037806d00d601c400c8e05127e35ac63488c921fe4bec14f88cf10fa1bec38b8a271fc6178c3958a3d0ce65c7c5118a112fae621a51ece05127e01bc036806b00e2006463488c921fe0a7c7f185e325f6233c43e8a2114ae283c72191d3147931a66b588ed0cde381437d874f0622443c6f34a2780de01b40358071003224fc70287170e8e0a7c3b5876f25f63f8c5138a6d0c720cac50985e31b52474c4f08a4318d226fa7f1c03d007e50cc5368a570ce6170a7a8c6850cc2539a702c97f00da01ac0378071003235ac3378a2d0e0a24fc3a38039007e0cec702874f11a22324925888f21fe47fc53894330bc6270c9cd8a632e3e2d1c342984123d248143598a470dba083c326865908ba474c449841f142a0f6c5004e058642270a6b5cf511ad6381478e89609ea3260c6b5c9471ac2381401c803f1ad627d433e83e30a82108a6b5cf511fc635ac2a395d3134d35ae6b58f511fc626ac81991a5134d40ce036803d00e2)) (q (ReplayFast.packedGroup 6 0x17d43f684b92e123dba3f6c0190076150cb848f7e8fd701bc038862f06f601b401d803f0a3e1fb42fa90350fd6290a3f6c37b24b91fae2798f6a8f9f00643e5d81514691e2e33a86ce89730064504837b14690a8e34d84870aae52da0d1c31903761e2cb2941058a864a1200cc019097204140d1869305461f2c40f87eb12f625fc32f870f0f9e1fb4193895d065a085c25d889b0eda503c38f871d241222741ec896d12ee488c47198530bc661ac4b897e50a8e153422e933b12cd1fb6387803f0ebe428433e896106f625aa3e7c7ed00321fac4bf81a3020a1f2c40f82a50f9d1fb601d8039007a3cdc73187ed030e40da3f6c4b9034604143e587ed103d1fae0d181050f96207c25c82a303761fac40b481f937e09c44ac47cb820a12e4035800f00de0a2c01c803d103e25648128e73046641bc19387cb2001207e0358105001e01bc1458019007600f440f897f204a3d2c15482e320cd207e0d1810509720a8c035800f00de0a2c01e917e854701ac007806f0516358401d8039007a29744ba89b704e240947a58e7311ca0aa4837906706a606047f54019903e12e400c832700de04140388d610e4618bc38b81a30d26003c035803d0516218c4348975136e0a8c18f901c8547006425c81a30d261c5c037810500e23584391862f064e207c035800f0516218c43489b70e0225d401d803f11ca3d046e282a320d1239601d803904660aac7144869807200f437e865f0bea408ca578e7120da0a9469f4863820a24da40fc105126e068c13888ec803301bc082807109723584391862f0e2e068c00c803b007a218c40f8271220e25744ac86fd0bea0cb425d9401054a0a9c79a48638e2e04140d189e1137e209e18a84ba903f04140d18019001e01ac037828b103e441cc48895c903f01bc082807109723584391862f0346006440f89dd136e0cb4b34481f807a17d4a409023065a06ec4d144b9903e12e4082800f00d600f4037828b20491f3e17187ce903f00640828a79103e068a25cc019020a29e40d184b9103f09c44c146f982f63eea25cc019007600e425c8f4b1ce6260c119906f138e0aa483386f9146512e6082800f00d601bc145424d85560aa473a4105803200ec01c84b9049a207c4e38827045e04145194827903e00644e3803b007a3cdc0908a32903f093425c81a3003200ec01c87eb103e08bc7408e3b064e23ec0dd82a913ba39e419683471d0d207e25c824d0fd6068c01e9037064e205c4d18fe5065a0d2c81d4817807a40dc3f6c327007a00ec79b81a31fca0d2c81d832d024227523f5c039007a4aea126c4b9049a0c7c47d47cf807600f481582ab1ea9093600c824d128d1be601d812106a23d2a25dc28f2819093625c806d007600f401f80711ac209343c391f51bba40dc7b090a10df20a8c0dd89ab06f612f44d390ab234a148a151c747136e298c51082a905461c5c25e84bb27fd09360d18693097208446b08019064e1f3c4db89dd065a594c147880b281a1fa438b871d049a298c51e8a568f9f1d1c0d18693097208441938039007a00fc3358f1d0f9e1f2c0dd89231cc60fd481e47cb8346084434989a30f965ac23e7c1a304221a4c4d389cf25461f2e196876d0fb912e600c84b913062564bd0896b00da01ac01d8f1d0a7e067409097c68f370a3c38b831528191e1e33a876f8e1e1d7a25cc019130619d418881a30d262564193895d065a085c147889b281a202c38b871d0fd225fc93d89768347003c4c9800f1312003c4aa800f0032266c6b089e91329006600788f3034612e400c868511da09c48d085e311f6595c495803d007e205a2e0c317014512e637c87050e06431451041a3803212e43b786ad001e01ac01d806f0f0e258414581a30b811e1e00c84b90ede4c4446887e30f0e25641088271064a5ac23c3c01909721dbc98888d10fc65edc476476f93e226ac4b591192caa5eda2e2c1212d75028e19680a2805f1c7c01745bd864219b42cf81bb0b8a442c88c88d10fc616f444845c590d6233c88c45bd87ea08ea1b4c71f0a96539a115c69714a5028e10b98d880c30c6c7d440198032245a017c54b0ed500663a5803b007a00fc49b802f249a018433b80a313ea0064c7789a6814700bc01f924d00760b8c051895912ea502c1bd8f710552423a051c02f007e49340518de7136d028e98888d110621d2c030865d0e0a502c1bd950f30f100be2de83690e2e1c7c38e89c3148e29c41158a0112fe028c5318673005d08ae2d2800f13321d2c33b802f0e2a5ea411545bd807200fc46d878526221714b9b85bc8b8b269c88c89608b7b23843c488db0f0a1c1401c803f0cee4e44188915f2246196420f845d09224dc4c7a897f09fa5f744b34369807200fc2de85c50d261dac4849737121e15341b445c5801e00e401f8999131e5cdc4c88da506d116f600785bd2eb623ca2ded31111a21f8c007806b007600e400984b911f60324090832311da084405496b1048e384225cc00f11e50da6c5298f48457235c4f2421b865a4e52017c03d007e5ffa00cc67712c100569a191e8801f245c00781210972086c00a89170e0a24fc0179183119243fc356800f00da01ac037807100320cec17191ff135e08ac28696cf0e7d09e617187428437086c00a89170e0a00bc8c183e3119243fc468888f002a00bc330893f0d0a) (q (ReplayFast.packedGroup 6 0x10da539c00f29bd29c600792ae8507003c1414a6d801e4ac2535c00f255529a6007929694cb003c91f4a63801e490252ec00f24552236007888c916b003c45a4a57801e43ea529c00f2425291e00790fc9487003c8e54a3d801e46d251ac00f21f128ce0079166805b003c016407f801e01fa516c00f22ad289e737907d07ee41da511c33502e528861d88d3c943b3a041179036943361fcc604a15a2ba631a509c00f07a6482a097c145025d00fe1df803e8347084c0d145bd8e8a16f2508c7072f21283e3358dec92e302644b848e588c22392504c157033928160ab9562940316a4c7049fb8dfe4dba4fbc6fb29a10abe38682ae93eb152c99b47d587621f524f8c3411b51079e0f395c293d312c4b6849e58aca5bf24f0c68517a1277606a982e93ab158cb8e49cf86760a040eb826293971c24b0349c78e1233ca4e1d61d22dd26fe38c94ac937719dcc0849b78d36582a4d9d14b283522e63a388b8935f1c2c93442af851e0aba4d5c70d278d269e38396828003051c00049a38cc65b9a4cfc00f07ae082c915499b83ea555a268c141020213441ca9532807f15b401f4999863e2fa24cbcc3d32062ec451b8d00932b449cb724993859a0b14089966c931f1c349ed4983801e05c432883e92e49254e007974523f524b64968953131e013c02483e908aa1a6c340962d1306018c00d8927123e23dc49d984311be223c4c9890b015a10824c9c46b0cc61adc13888f0931f448449649838c8e192c22a492d925a28644bdc04913063bea496c97b124e007c0348913125a263c485838708be24644c8c37b2191263e4bd80630036007c03483892bad262637684e8930f19f49f4497b9226249c2a6897b00ca013c00e88ff024e24644c3846512765e8c49991ff11b61e149b5498791fe04847bb4983809e439421590da92ff013c02584af09d125ee985894a92ef05440a7872e92eb11f496b8453280e2e6a4b8c00f044658324b6d25708fe0f7c34d85a70b4a17a4ad4837708aa519cb9b42bf857e1bda4b5c96b310e2cbc2788b2292d72c3458584f91629259e007917b23ad2586308927092bb10ec06780cb0946127404a869d2c212566007959692ab39e474e89478e523a5a1cac7a3105202ec0048394927f00c4070878e926f00c406a8780925701dc03a862c92470b2c9c382c6922f4f9cc35490f8df61c1c8e24909a16e3b9c21590b891f753d49e548f3806600c471248ed801e5d14b6e48e7a8ce5dca472c3db0d0e10c2471c2db2b2604ca43fc247048a415a434ced51d96090c77348638cca084413882348f97331c0dd870b0cd60a3c10983130f964e6c43f881f90f2205e44191410fce0be40bd823a8f971f2c663866b19ae0bac687831304260a3c0dd870b0cd6234446788c90fc61fd48a0823b056205ec17c47cb8bc60c4c109828f198e06ec38582910f9663fc66686750d2e1b2c1378287254607243f087dd0fea4504b4a82b105f205ec73147cb8bc61b6638792228c1f3d840c08e80898f036406f8e1e898300d49e144b9828e04c215bc46b08c2313a12ace892d3e41d2082c4c70db21302066c3410d3a01c610f826480df003c03f921504161cf2035c00f01f6455490a873c807f0534266979d007b215c44c403b858e095416440398c1e1b2200cd69f06bd005e3f188d10ea5004e7508f3904963d0a007c1050972003c40b806b002e00e40098019131d005e01e803f26b2170a009c06b002e01bc00784b9102e48340f1803b002501ae25c8817241a1f2c00b803f00de01c4314862d0eee191cb86403ba182092c83040398972205c90682b7020a00ec00cc817097200643e58038807727dc2f289f48027205c009806b001e00640668eeb002e01bc00784b9102e48340f1801300d6006406688fb007600f47678ec31d52090c15582a91db23b8c1a88edc902f0cf425c403980d600e401f80710ef21ddc3238651084a108c2c084a2820b006408287cb142601ac03883f1093e12e403794bd1422205c40f8a150c5a17ac6e3481f8972005c01f98472e19205e00c810514221f2c509806b00e20fc424f806f0c52283c2f28dc6820b01ac03887cb00320fc424f800f007200f40378105132e1184145903f12a9041608282b78f9624da082c105056e251a124c663048e09248ed979311390ade33188fb0e8a1c1c8c084610cc61a541ed806b00e21f2c00c83f1093e12e4009800f019a23ec00b806f11a2232441b888f0d6e1acc2f182b7086634ec1c797932e6208fc0f18ec8856f1184331803b007a091c12082452f2636fc6f08d531b660adc1548dcc8fdb196420f47eb84e2596a036c7072305006600c918900d91f3e232839321a91f2eaf784b9803201b6036806b00de01c4ac341058972041419e84b90e1e3584037807124aa48343149222820b12e46b08105136e270c4d58f1d134e57bc52887ea820b041403680710a461f2c0828a1d0076245c09084fd1ef91f2e6b08a63145a25fc8ad8f1d140112e600c8a69130d041608284b90cea14fcc1644b980321f2c3e781052c060064007806b00de60544cf8a0914fa261c145827109711f3e6b0892a820b358400c806d00d601bc0388105302a29aa082c019020a605453f44b9807200fc53a41058f9e0064c0a84b9020a272c6b48a08897300646b0803b007e01bc038862f14fa) (ReplayFast.packedGroup 6 0x19d459b8685152219f457682131142227c44e88870fbe1db4195832d1556600433a8b370c9a191c132946503962cd445285eb0bc627224e6c6850d6e5f9413885e3155650cc59a85eb13931b6459c426d8d46087c1a081e123f227c4b42809304d926c603d935093533e741fb8e3c934b38ec1fb8f7893434d0cc21499d8d161a145f0436f86de0e224c5c03101be47b2226c0eb0899215e0a3850910ae12e24c2c54d1b55260e2578561106925de072872f0e5625dc9a24979843e47e41a08d43130525ce2d187110ded02e638b871d168225cc4998335130225e405c4981852a1c3c53694c092f31c744b98a930e2e2d0414a95db0272221449988ed0e2204ac56281ab166a63bc58849738e3e1c7458f40b9910a0a548fc98bd061e078c3268ac5035608040fe9635166a640459f8b431526595c556405b83ee348a003c1e9287e1e8405c8005000e016a4b7c60b0e221cf24b4cbeb16ea4e6c63849658e1e48dc39f899f06b9256e3c3867512b5257e1938bea92b718349398351246d1dce345877292af210c3f9870d02420abca4a84c2925f349cab6972f09c923ae270897491cf1a5c33a865a8c23076430892528d830f5425243eb8d425bd48e383a5273a077c100883514e20fac99d845b07aa03bc04a807f117e5154912867b0d8120d69ce91c70402077c1d286a12dea354c27297cf0276056c5218dcd08b5005e3368325002e444a419c0a910621f8cbef83fa8ff315d4b9686b28dd309c4b4c45b381624e8c0594401806200d401b80331e66389c20b8f2c846f24bc11b85b3080200dc018803500660b8c14a8885066a06ac163914f1e66389c79684170a89100649786e908011f963838a4e8dd316cc18889450dd223aa3f0c66127c2610a374c0370bd200d4374820f0c76084c10889d9131645744f5871d0a3a481c2a689db13a219ecb6946e98cde00c401a86e8880324bc2d98311006200d42008a0312be273433787e0880300c401a80370ff21f9433692070ea6234441887e307f637cc200845d0c8608ec4b989650c2e19cc8e847e5806200d401b803314aa279c4c0914d042619c4423823b0fca1ef4419818f07f615cc0828a308ff31fe4018803514aa279c53b89810426198c4ce91b904751fe60188035006e19b43a988d110621f8c2008643047625bc4ce89788fc3084c374c8e70ea516d638386e88b670c440188035064e26d43fc85b51c0a60b4985865d106a16cc109823b0fc21f94435883312b6255c4f7495b806e26c48858a4a92af267449a45b3939a27644ef85b313b516d6188875b006200d401b8a1b13de25a44d489d3229a19c4109886b0b6a444c50f87e5106626741fd913f144a11744c28a0a8ff300d401b87f9139a26844ad870d11d245323fcc035006e00cc4ab870d051e0ac43fc884b020a13bc9c64957806200d401b8033134a255c4d8914d0426211c88981050fca1ef4419818f0ae60fea4dac70f259d16ce2d994a1133b00c401b8dfa930b185c8e8497d81ea127a48dce3d1d2e133c7484915811a05ca474c035006637da473d655047522de8d3874e8b67197c2d943fd806200dc1ed866308c20ff2458c8b1235e46a211bc92f12fa08dc4a247dd8d160e4c2a788b68b9b03cc1454237927a26d42e689c9046e24a44a6892f0d064a3c2ae95f1121a1c4491685470bc613bc48d8915072612a445b4237925e168411b87dd1252185c49a47ddac8257bc52d42378e8a00c401a803714ce23a453d86170ce627e492789ff130a285c4ce8a070cde08441ed97930fba20b411b8cd907f9173649e89b50b9a24a448689e311cd2726b20892891cf246c48a89c9120e19ec47349ff8e22185cbde930714a6145c6f648e788fa52d4c51914308fa155c29e88e72e4127e630b925a8b9b26d4494892f0d161c7449e871113f20e4c8d488df111227cc2e649f993c6246a4f9c5e32445278e28687112459272638289c9108e62824e4c03700662e124dac92f12fa26d44a249c186560b8c1ad49b5806a00dc90346e9806a00cc18b86e892fb00c401a8037136a26f453089c913fe46944e08311064e25f488589e30cd6220c1099404939326d44de8a61138225f48ad8a2a937b14fc98549b5ac061c3c019853f302a4c2c702982d0ec219741888327106a26d44e689a513e626f44fc4835806a00cc4ab897312b61c2c14788350b6926d601989b51c22272453d8a67137b17941478a0e936b1a2c3a385a1006a384410991130fc21f74435914111260f6c4da85b50b6626f24dac9b5141a0a3cb6a96e88b6700d401b85e50b6538464d089db22b6274a6fdc46b07f516d601a80370e1616d23fbc2b10fee08ea6fbc8470fea5bbc37382b09bcf199c94692431bcd37ce01880372d5d37b617487429bcf00d401b87030b6937868d384008e831504bd0400f801e1d026eec00f1be5373600792169b8f003caa84dc5801e63da6dfc00f31ad36ce00795bc9b53003cc744d69801e59e26b0c00f3161354e00798768da7003c3694d3f801e607a69dc00f26f11dfe007877e9a6f003cbbf4381801e0e02687c00f2831340600796629243003c4904cf3801e535a66bc00f2d1d33360079674989f003c8b14c3d801e48ca5e8c00f24412ec600794be9737003cb074a7f801e477253ec00f29e529e6007915494eb003ca744437801e)))) (q (q (ReplayFast.packedGroup 6 0x17ba36dc037006a00c472e46d984260c4c0dd88d92736205c507448585c6259211bc23711b6201c2429653150d121611b88dd108e121437386db13a64e34277913b1885121624289d316d919ae0c88578890b08dc46e87f5108e237c925870f271a488c4e984ef0bc64e6c624867922b20c4436c8c4285cb0b8c4b74237950e08dc17288a10efa1214a5e8c4c890b1a84242870f051e0c4cb2991410cd652f464e477d85ca08dc3c3828f0ef91e1e450918918991df617282370efa4624650477d85ca08dc0d4877d2312328a3beca8705ca08dc8c487872ca620243fa884706261c3c64e86790efa4e323c3c5e51bad1df62778c830db30484c5b93a702090b9611b8a8703520b9414783132ca6450436c8c930cca1df48e48c908efb1c3c35092f7090a323a335c66b25ed1b66b29914103521c3c36c98432336472436f895718fa260c63f46d9aca620243fa884719020c4c147870f02420abcc5b82cf036606ec64c86790db11dce277810485cb08dc0d482e513a6312cc218c452392260c56d42e58e1e311c19389d0846f2bac5728a87035208dc38782e5319a1534c35877319122cfcbd79223264e178c6eb8c9885cb06a4578965310121fd4423914106260a3c387866525ee0b9464e86791906048415798b7059e06cc36cc73f0b8e13bc1bb810485cb1194343915d05ca2a82242c60b30410b9633296531016223c8c7423795ca08dc4508ace846f06a4be4854d30d627f46258981191106a69c686d9046e178c4ad82e5090a06a43be880f1126084c2778e050f0e0c444168bfb138e24744059768905b0f6c4168c0923ee5284634482d87b619ac10987492db221e441691f7227e5f42407c6d90bc619d411b880f090a167c0d48b5f16c219a45b191f7139621e48de8b528efb1df444d880b12b60b940d48237101e121436c85e31bae2a1c92587490cd247dc5c18b59171e0f6c10b96de91371b642f1823705ca06a46eb8485101e38143c383110cea226c29f89af16aa2d5c5ad89f9aff22d624d7cdd70e6211744fc8a8692c721dc5848b330a922c9a43bcd8f0a9a152c57d44858e1e488c33a848509de08dc0d482e50f0e0c442f1862310ee117424589630cd2280c55e870923ee0dec48e887929461b9c4d74a038bc608dc0d482e50f0e0c446eb89f995161c2e385828f0cd247dc1bd8879294626be8a0864305e5258e40782370b3e06a43a482e512b61c3c449828f1bae1c2c4b18b7f00fe144c5bd8b7d09521c843ca89569127203c55c48778cea1e1c407869b2ef24f9417286cf06aa0d248c9480f8a8238123bec9f90db108ee03e80790a3508deb218237152206a41728e050f0e0c4438792cf047614fc05495ef185e33ac66396530242202c404880d1062211c3de913f0543263c0c68cb12ed6339211dd5ef193908de4ad82e503522a4411b8cc1101e301a11bc1a915220b9470287870622256c387853f046e30a467392cf2ca6048464b880b101220340548831108e1ef489f898f031a32b4bb58cde846f0b940d48a91101e2b0a0d4c6d90c2e1e1c1938ad90f0e0c9c55b86d90bc61e1c19381a9046e4e6c440884b14061c24188938d09de0484b998a0e846f57bc5bc41a98db2185ca4e85e314061e1c193895b15b61c8c11b83110e1e4e344fc84ef035204849678b6d23ee0dec440884b020906a6345871d0e8e1c242f185a10e464e6c33581bb10f22204441887710961f9cc2e88a503960a8437384ab095a26bc5078a0725d2052c10881a905b6224c11d87fd010a1df2150c4ef05c61e54261828d05420b141648dad28e927e6311867513f24e32501c787064e2b4a4fcc33b13f10b963c38327062219d44ad870f06564e34171922305ca590c1eb85e313f2248c025928b1b7e294c1b080f90f16193c8bd8a03027a4a449f7828d15a62adc542918d15b1281e8c68bc094071c3c172895b06560b8c33a938d244627e4491804b07ae4a2c5298dbf06c203e43c5864f13ce178cb2192550f0e0c44501914b25224fbc1468a07065a2aac540918d1539281e5668a9b231a2cf2501c32b2c8649545018c110f962e52501c32b0e1e0b9433a938d244627e44ffc32d154927e61eb82e30e6249b407c8bd102ca0b2c0268dbe886f12bc2aa84370a7527c634d80528bdf0b2c2f782010c5127be7c093e521d927ae19689a693cf066c0cc89e71b7e14542c886d293cf066c0cc8a751b7e125ca7749df8932125c51687430d8e0d8217bc217065a0bda4edc37706f6171c675481f99d6178c4508c6f1746084c14783130cd606ec9cd881f141d27662f2939a939b060c72c496592ca0d6a450c327273e27349ab83270a8227646419159198e22845ca48a9842222a24ecc54126ae2bdc4e6812113b215049ab832713b61bbc3898335304a2e945cb977093b74d5c14893c102e214ac4ca49d98a824d5c57b89cd22b64d5c54d49d3864e1c3c4e8d3a10ebd27369ab8acc93930c9c3b148a1a2b62c623efc67d1d0258dc85243f38cfa2bb4548865d07e62ca423588870fbe27321f9c64b0a7e483c58e871f07e62a4410986850cba22843a38e0722052286548853f15860c4c147864b07e6084c342865d0a8e14dc0b58e072a5d221e18c8a9087e72a4418c867d15da0f6c57f865d152219d459b87df139a11ac1f98b290a7e4b2cab690ce8fbf) (q (ReplayFast.packedGroup 6 0x20ca4b2cd630f2922a65f18c4916da229e09081bb1e6522760548e60910f59cc07e487182ea3e0a407cfd70ae23eba406c80f1f191fe623587f88fbf02a448d476d9e4e3c640bb8e3a8db316eca4e466b851e1b62105c20b0cd6614c586466b8352082c589818f06221db448c866b0fbe02a41f8856b08d622a49c682e3154a1444289828306c24f5c0ce80f91d251f7e1058a8a8edb082c54581a9031e0c9c105866b0eda2b4c1958abd16262c64147915d2cf62a923b6c18f04160c9c5458ad304162af40c78347246e178c195866b041606a4b29880b111e1db4a488b128edb063c335832b051e1c3c1a3873f0a1a082c0d48cbd2cf60cec5e9466b936a082c57345bf81d603b41b042e58d42115215bc04b009a0b2a105c9b505ca2ae417282b7136a082c0c781a90e1e19ac89485bf06f61db4054911d2ce63a323b6c37b0ad6126c884856b09360dec2f4895f17fe02a43a4821308be452474489910d0202c43ad95748cd70adc172856b136a082c0d4870f0b4619e48b984af271a280427796972e1a00941f68377132a02c488e853b0936151c3b68bff08be19aa3b6c46b0cd702a41fd8e451c6220c40ba92e08b7f2b0c172c20b0b7e0adc4da870f02420b94054846b0cd61cfc9f287ca8cd702a4a8387ca8aef0724a4e82e7246d0b96387818f136a04841888577051e082c172877d15d916fe0c78311136a06a42bb828f04161c3c17281210b7e1df464c45bf8352082c172915b166d0b961058577056e26d438785a30cf216fc17284af2dba4e341719223140213bc289861f2d2e5c3400f802506ee2654490854709b604840828843108e450443896530656248c141866b06c115de09082b70aee26d4105818f064e06a4387938d24464f94a4e876d22b602a4638846b0f9738ecb1b8f788edb63bc6244577856e15ac4da818f064e06a438785a30cf245cc25796dd271a280427789052d2e5c3401296b706ee02c4490911d020a151c4b2849b108e3c3c718887102ee15da15bc9b50416063c19381a90e1e1db4c298c4717ce31ac8f380a90242168c33c9173095e2804b4b80252d6e02c488e82b731851db6c298ac1024226d40c7870f0eda192433c875b22e644a4bb18f6c8edb26d4105876d05ca2bac8ad8b288efb27cc507476d8416084c09089b50416355c25789b50416063c193870f15d62ca459585a1271a294450084ef16665a5cb8696b706ee44740828afd1172212212ac04d040201fa11bcf8302ea40520d1ca910e1e44a4543837b0bd2068a105c70f04162a4491185e3046e212492591f704a908de54181210e1e082c548938d09de08dc12ad2cf150d08de1bd810484171c3c9678a87261619e42d18a8303521c3c29f84af271a488c5288a0109de178cb86969706ee00944ca911d024204144248831111e082c54d94911529082e5cf89a3170d063e0d4870f0ec21d7c96391590c9214fc0c78a9113fa082c5b38b6316d20dec235912922e63dc486590a12c6e061c746420b831e2a2c090870f0ec214fc0c789fd22b22a441bd875f0c924b1c89481a3a2e63dc20c7c70f0ec214fc1059159258e063c4e98255046e1db40d189ae8edb06a4105818f13a6095438787610a7e4b1c11b870f0ebe068c054831f22b6203462d425593a61c3c105875f0cba4b1c0d4825517c62fd4109831914162fe4342876d21362274911833b0bc61ba45db42a1a1425cd4852425587ea274c0c7870f0ec214fc3af9159258e06a405482a104aa0c643be425597da2f9c5f2915d08d60dec5da9129231209c424d8254854302a429f865d0f962f9c5f2846b06f60fec3ef82a1105e08b4435937e8f9714fc3e5480d88d61f7a3e5c31901521df63ef846b15810fd60d48ac685431a1423588a707f5063e4e9870f0416456496381a9054230ac638877d1932330c1099653015204844058809101a1f8c3fa87bd2d620abc90f818e85431c3c3b0853f04164564963875f05421a143e5888707ea08da4ccc14f13350fd68ac83f5133228321fac65d22b20c4c109940f214a1f7c1fa97352141221e5f98be9110e28323e5c70f0ec214fc8ac92c70f962fcc2358c1e8f970a8438787610a7e082c8ac92c70ebe08dc23583f318cd0a8638787610a7e082c3af864722b24b1c3e5823714360a842358ceb22ba2f6a3e5d497185d0a8638787610a7e082c3af864922b24b1c0d482371436285c8ae8c730f9633ac1899653015204844058809101a20c442387bd23460a8250dc20b0e1e1d8429f92c7046e1d7c324915904e2286c4cc8c59015204848b996c49437082c38787610a7e4b1c11b828f2cf5285e5e08bd517be0c4c090918922e6126c7ab4a0d81521f7a505c70f308e1d7a503c4a130d5280e450889a835f06bc0e349fd84161c3c963823716bd2746244848300fd272e32586470092013c22d49c7a892439a4e0cbdd08c22f3a4d7d1e718ad1df6548831f1855082e387820b2445121611985ad1521082e4e0870f0ebe191c19591590352082c3be86292dea12123bec9c1065606a43be898180ee01f41454965856e314c63542b7856e311c2328c4092b73eec7eb86b11fc123661178e7a913730445ca87cb18b9224e4508c76905b3bdc4ee8e92902f15c42b790e2901f15c47ce47878c9a191ca3e477da2b206a4387938d05c6488c98189650096) (ReplayFast.packedGroup 6 0x1fe628692628fe7058c07c895880c3084c03047e78cde636a3cbc653293d1df60248dcc872f0d9c40c881d28720e5a360c14502020a9c09141ad835a070233cc103077e30d4c4388568cd707e4019814b286917be0a6815102a63c6a2ddc6550c9e11522bbc4172839131607d86c707aa127a1fac5bb03850fcea3494e08667059428d42db8e8a4d8a146c3ed07de343a128d7cd224a36920d4c0792df1063e0c7833d0351082e0138021044d06a6171818f26061c3c39f915d041606a43bb87790c8e60b42bf914b0a3601e40b296bc83470cf41b0418f831e0c9c188870f07ea19ac146870d0242068c128833305b62de4626866522b602a46398679261614fc63793d908d64f3216dc18f064e0b8c1fa866b051a068c12884a906660b6c1f9882f0e1e14fc3ae8649261645cc26288a9293a488a262c1210a7e4c2caf0838b0e1e1d7432491731eda13148d1837b1bd23144b3996e887e71c3c29f875d0c924c2c8b981210e1a21ac42383f3098a130c6f484ef27ae58dc2ce43f396da20cc62443338346063c1938ae32c060b6e12881a3051a19ac090870d07ea063c19386c115ad09460c783270346082c56a41a38e1e19ac14682db05c6068c128873e83471c3c1fa866b051a068c16d83330aee456c29f875d26160fca2bbc70f041619ac14681a3263a0ccc29f875d261619248b98c870aee229a199c70f03464c74146866b0242082c0c7832706662df4262c70f263a14fcaf0875d26160e2c3248a9122e6638a199c1a3066626f454843338cd60a343868749051e0b6c38f84a90b3e1e54387895685b7068c146866b05221c3c09091730a7e3e020d1c20b03462c9c0d1828d0cd60fd4171818f06221c3c3be82db098a33bc3908332898b25bc40f9236866712a4147874902421c342d085ef0f2a33ac3f988430cf262dc96781b3192a276c26242db8efa19ac0d1828d051e0484386818f06224f64421884d22821fecb2982af316e06e419582e3041606a438787230e7e4c0c8a5851b00f204fc0b282db06c21ff414587db047a0cca3bec66b0952068c146828f0e92048438682e30e1e2e8c27893d910864b3c543877d0e4248dc5d585e312de2474548477d8f2a5b842d08a9112de2eaa360d84326ea4f620d1c1a30cd60a34387938d04a34f9444041a383460b8c4b7828d0416063c1888251163e510c55341a3851a19ac090870f0d824b3c0d146c1851a0a3c3358121031e0c44387877d04162c722f7c59f051e1d2439096a113b10af627898430a96613a146c66b04161c3c9c6922309de178c14685ef184e4c744de82bc8bdf17bc146853f158117be387875d0cfa2ae4387820b0cd64e34985875d0cfa5cbc32592230bc613bc2f78c1516ca24741bd80a9094e3a2cb3985388bdf063c335938d09de1c3c91185e326160c9c1fa875d095224741f98be8851b1c3c91185e305c64c0c9c684ef0cd60fd410581a90ad6452c28d8079145e0944145828d0eba4c2c325864d0cfa15dca2a80b3057a17bc8428b5f04e22eda146c18f0eb64e341719303041615ac28d816500f206a48a5825105160d840ad870f244628bc03285e309de19ac1fa832706224b3c05986c1051a15dc15e8ab90bdf198c2358797207e2d9215ecc2f183a2fe4254891c851b0cac15e82c9051a0a5cb4b80252d6e24842a38a9d0bde2dac5f6967b17f117be503986b08d6236c5f18b5f100e523a15ec1ab057a4cca128d38d05c64c0c105851b02b605943879223035228bc032833b0bde0d841658679035609440ed82590b8e259c1b6865a8cd72af4545818f0ff216ac50183f505c6082c19383110e1e06ec33589d718aa20cc43c88830fce43fc3f5938d2446610c5df83d70aee315c19d931d0a2e310c141836127ae163444e4833a736178c91b466b8ff20fd4171865f0e1e48dc2f1866a8ff30fd4105818f064e0c4438787f918aa2dc462e8c59261619e43428665259e14fc6218c57015211acc2188df1062223c41986432e091fe61fa820b0e1e4e3491184ef0bc61fe45488b8b172a4c2c967853f16f62e3433187968ff31c3c911938d051e0fd4105818f064e0c443fc889b261619e410983d727ca4b3c29f8c83136632fc8a5851b0152264423580b302ca202c7188e5502ea0be23fcc70f24464e3410587f9196e4c2c967853f18fa26cc65a914b015211ac0598e928ff31c3c9678ae70cca1c3c91185e3271a13bc3cb8b0d137a2c3a3cbc6850a961fe21fac1a916260fd4424874905c6082c0d4870f051e1c343cb8893175e2e64548871f095225bc4ab96a5174d224e424870f03521e5c090820b271a4f9444988811695224e670930b259e14fc644914b015202cc71d488182421c34147874909521c7c4b289568f2f212414787490416063c18881a90e1e048491185e3141e2ebc090859f0e1a283c5cc84a90e3e1e5c3e4924b109647dc4c78b812c062e7a424c2e30416063c19381a90e1e224c62d895f18c62dd491185e3109225bc638896922b62204625884b2c06263c63548498e1e488c9c683d709de06a40c783270416318c38f8c5b0952257c38681210e8e2dd456d85a1115a0a344248c71138a456c28d931d1895212638792230bc64e3427782e30b46130c4248889114a072c1649475058922b6386921c90a30e4c45688512309264644d8cbf08d6))) (q (ReplayFast.packedGroup 6 0x3c4a5e0cce503062f02672cf5b1fea05d47e44ce18cc25d4a66fd33d061d336648a8b8e998f58a45c7429d865262f414e498d80662632661d19d0d6d33065668a8315962adc3f38a9c997f0c7418c8a9886174cf41854cb781de4c1264fd0131d3205dc7ee4c9b993e326a65ac3d72a021892658cb7121c932b64408c9699472fcc7f5488191025d9c77e4ca18dde0b2264ec0db01ce3b6a5dfcbbf2be1285e50b8a90992f2c1c58297591601325606f80e120fd183e3078ff6990f321c5f74c499152312478c4c91950e0c645674a0d9c7a060478346b9941a1ae2647c185030638ea61ac14902863c1a1dbc3bd076e431a5fdc149029e3d525d7cbaf02ee05d47154bd59fba3e040bd8e98971b2e347878bd51f552e365c68bd502ee38c25c6cb8d1e412efe61a94ff17f52e1e5df8b86990706b432d4c3597f6320c61a88b52579321e6158181183d320e641857f0b0e5cf2641c519186b156461a4c7f81ae03747104c7da41a62e46144c77830239ca638cfeb1d823e340038fe698df58a41b04c35847652f45fd9573186931ae046830102e5319e8068c639d2606047bc4bfba7ca2fea613c6b121952fee5fd857f184d316620e867d261610841f0838898af1ac477f4bfb8a320b8c5fd4c5582ea060c7e64c4b95962a0c18d8ab697f708ec8ae914b0d5a0a2c67e81a2896b44c420e9721096a0f3c9a74bcb97de256c5e5817517f52efe5df8f3f054a3ca2535c6eb0de61bc45354a0d81c628323b6c76d189649da629c17b02fa3a02628d20d1851313678b81871c99312e3b68175189306047274c478286053c7c84a259f4e3e3c3588f9c9437289450d4c43a0fe41748488f9d17d23bda620c2a912bd2fa606c8be8986b0b8c19e8c28975322d40594ba797522e9c7fa4c2f81e601ba615ce731d3a1ac47494c29a2ba248a290c06900ca148260fcc1f1e95309e2c38c14983f3e143588f78983b439484286b121e93056baf901298130f4c2524bff831e15125fdcf4b0d623e125fcd5311aa92fd68068f7902ea3f5a456c8ad20252f2e4ad8bef02ea3de243fc61500fd21a643f8869179641c25f9cf4b02ea3eea5f7d1651fd52fb637a82c897d3051400347ed8c9a1fb220ad64b08292f96b258bce97c7107401283e52bd92f861f2809c97532ea473e81771f912ea60bc8ba897bf4aa429d4bddad0e0ca25edcfcb1ebe05ec73f4bd582ea06047224bcf8c92195420d4bcb8496412a5e3c1ab264a0b125e0c17d1f592efe5c382ab054e406a5b8ca5b16e2118457e4a0f8086283a45ac07700e6147a231c46308de2bf2456d2931e2605dc71a48a3914622b445a8e3f1e112ebe72081811e1515f65c086bb0cc215f43a94bab9b76345c6d88d1302ea34525d4c1851c912e9e72b817f1f5921fe43f8868974b091c77a45bbaa1a16ea5d1c9c705952e66aeb80ae972b3d5c0ba8fc4971f2e545c78f24972b5ab40c281831c692e3eb548e5694db17d42f58c96945728ac5364b8d82f639525c5c0fd2b052e1e80e906305523d0214ec29d00592e16542831715312df65c28b7d1eae0aa48174b8596fa0a9c1528f2e97071984a678b7e970333fc6838cf696ff1c1cc604b7da04e3d3c155908a96f7011c02280411d8d2d660198037006238ba527ca4f16b1283e0238a0e94db29b478081451e352dc652d8aea96d31ab45f8846517dd2d965218450949f038c5274b59949e039c06f8e5496af00cc01a80311c4d241e4838b390bd62cd22f6c5f70bfe17b467a4b5395522b045988a7bacae2a3a483c5f530e10ff648383fd121928960718a249437286c5124a2b829228aa50dc0e7143506be0d781c70b521bda05ec9370f3a02f24e3c04d03fa01fa40bc817138d29de0a5814d212929d607080d51ded29c62f78d6c8d771aec5974a6d829605240a08f8894cf372437b41a183423422530ca6121d20edc86a4a6187820ecc86f4a559db655c483d4a4f949e03740728e6a949f39440708fe88d731ae475e80d51ca1292e5258a55149d296e235846515c9295607080db1c25293e72a80d51d7d292e06e80e501ae386a417c84d105d28c67c38f9d1d6255c47cc4a2b829e050c78140e9809203a403f4a25a7ee4fcc76946bb8bd65e1a35cc0dd01ae385a318c6bb0c621ae250fc6610df651ca50ed28d0e064fea505c1491415099e11092b504cd27063568bc713822f2a50dc0d91d7d103620681fa878b013c1e2807e942f17d42f28ba8941f01047574a0d81b2037c7094a0b829a05047c54a0782860544782473b808e1cea501c243048e3a7a4fec711226927ce927828506e5277e1e484dd02b614824edc037261d275e2678a4093a71eb4aa549b58c92195420f49b3820e51724cdc99b20ca07bc814499b83e207d48104991a0a607a4833496983f25c2a4b2c1f12b690e6e267942f289a0e6a4afc1412aba552a4acc29514d9255ec7a8cbc923b02a454b48a3915a061445148b582fa05fc71248ad9ca635c2003c245000d0afe26b82be915305dc0ba8e3a89a310bc268480f901e3f7a449d0e51d320fdc86748839db610ac83d48819dfa10b42148ef290f338842158e90909b3aac2158f74909307c40fa902490674aec50e482f9eaa3aac78c95171e0d207e37c8e728d1b1a34a494819879a12923fec5eb29b11fee4ef8497093222d4516828706c1) (q (ReplayFast.packedGroup 6 0x56fc3b685292e910306002861f096a4474399851307ae14a469f942b00c603f40618173060223b204ac4d7057e355450080c1012a1aac4b3427789b60afc3bc4005896a09dc35683d3000a55f4252852302b601e4c8595b32a86507c15a800b8816103c1ef939d0a52002c2e19749087e320a15ac6ad04ee001488e990a8017241c005901684ef001415a8277085e55f40594277aafa09dca0e80af095e024429d42b5856a453c60f84e11aae2fbc0a48033000a056cba589df09b60fc42648523075e37245f78c9b0ae2519c83f90e92196435450d81f706fd138615a8005229e55f4c958c86856b0ad46ab80052afa13845f792bd19dd19ae0bd895a856b0ad4217c4b518560014abe992b0a52375a15aca25056a12d420b83f1000a13246ab8dc919362fbc0a180430ae2519c83f90e92196286c0fb83bd006e0dfc8f690d50f660f2444c9543183d0ad60028277985655f4c958dd729fe321a0f7d7ef169907462778c9709de55f46e492a9019e032c2328575044221cc32d888f0cba19ec48397f4800b144c00292c3096a2ffc0028d5703de137426d800501562204530845307e24f9460f8c2b03a2422476d84dd20f6325426d88812b221e8433582b520cd074664a805103a200ccac887a10f3e1e64ba6827731be2be20f7c00503de355c61543b791320e543d941ef800a07bc1db84b527ca307c0bd852912b50ede27686ed072f0d4c39e41ef944a12d400280ab27ca307c28985110992013c26c8c9b0282010c01981ef20fe422476d842d193a0f0444c87b30f4647b4ac881e5107630aa0f7c14100860fc401981d101b2341c44c8c2b0f6637b40f790e883a3315c77b40ab8a266012002c5130a2212d4264800509ae136c26e80ab072e4f943568bef283e0fc420581d10d723fec4798f27202e3fac80a90091ffe3b040fb842f06fe047441241d197de1df40f286ad1a26109c4798e591e4e3fac8048fff104a037c08e81d0872f15143879425246d0dfe023878d00be206c415873683a3011c51040ab896a00140e886ad0a2212d4055941f27ca001400693e50016038c20593e516b20fc426e84c9076e07dc1bf8397008e1e043c6882310361cdc3c7ce8d03023dc239bc36728720e621cbcf7503023a421bfc4d717f61cdca1240ab800a136c26e84b527ca144c28884c9015607462a282b5246d02ae5308c1f029200cc64d83f1190e105c61380ab20fe33ac844907b01ca15c41cb96cc81570fc464d80e3015643a486f8571085221ba055ca6103ee1ac486a80471a7a519c4404005896a4f9428886ad099231240028bef1f1a507c6fd840b11e6010c72c8f27202e3fac7ff8141113207dc06f92e4800b37dc25a86ad189237ec288941f27ca2834002800d98ee3d2a002c40f081627f428893e509921ab4a0f800500173a740c08f84800b038c0a180430d5a507c2058b5907e207dc7088e3b1ee20ef43c7878d0f021f5c3cc881b0f5a04c4002800b001a02acab3837f04e23cdc2f281c303a23cf2708c143008622640c087b32b8a3a326fdc49b0a8a1584257870f0eb613b4a15937b087e5e92506d3e5141937de9f28c1f006628940a18043099222643d987ad1bee41fc84480e507821e0426081ed204a06ac8274df7944a132425a93e5183e22643d98033028631240718c87144a010c6f690e92ce607be20b841913fa4344ae081f503de4264a7590489bdb07dc358873b23da43541de8c27082e5672624c4b527ca144462486ad17de507c93c4c49896a4f9435685111796507c6244dd797de05dc4ad4bb995462acc5dc983d155112d670484b499ff13646f744b5896a33fc6eb83d72b61375e6eb84b51bda37ceabe92bc9bdb33fc25a963d02c230526ebc4b519fe58f40b0973c9aaf03c4c954d23888a344a67fcc1d096a1ab4890990a98d712bc89844b5896a135c6eb8733031e449c19444b598d6375c39c83610e66348c28985110992067407880eb27ca2f5425784b51aae224c6f68e99210a33fc77d4ded9f0222647d14dd79a463072635c34b1a4612bc9f28c1d0e663054635973c9b9b343c1634dc9965e371e0508b0c9b771bec8d04a198d0a28624c9c6f5132529c60a48a70943b199c50e496582962592374c6650dd123a638688e89b63055cc024dad8cc25fd249bc041126d36ae1a091f09b1f0504a3045bb8b763422503c15d195d239e0a48a0687c3169447343dd87c20f726bbc69b300d35b628696da93d301246e343e787ce27a24b3c2b712cd01ae1e9806a98bf4c74c1d47098e1261e2435c86b18bd33361a08ccc99e71bfc6bb405b81ce016a5f1c17119e512d625a8be31ad9348e8908d229ae30bf41b04d23a7ca1ab4691851128825cf25a9cb5316510ad615a982a98d71bdca158c6a9adb50ac9bd81729aaf3ff4b5c937b2bc1355602584d71b51209680488251ffd354e02380411de113860b0954485271d4c3828292896330dc27084b109d9349e998959d09d9348e1e98d1581f2128a689c0ef3211342632a864f08ad341e44c8cff8f5e1ecc3cc87a32e9a09c44ee4cf79fd63b0406c8c70984f4344613907899eb09147324cef92b605d460f4ceba0fe10a483d4c9ba1ce43dc8434c59a6160f3c62c972e8c070f043014a6d94da326a673c5a70b4a1954327984c99cb191c3268264978333945e08f2502f2) (ReplayFast.packedGroup 6 0x1514060d3e52e79001e0028007001603041a883490b7e0f7c2b0911d2c4e024c14086a904a6114433d8db3056a144c38a40c1800e002c1ef80c1000a1ab42578561223a014c2299629084a13742588329060225cc0d0c9810352148a003c007001615146584007800a001c0d083d70a220afc2a3918704ba095cbe181d0857f001496f948483430014003804925be461c12e82570506144ca42854709b217840e8406f8ae23e0c0c08e9a800f00141a4973f0016001c28883cf07ae0f24002835506a209bc356831109de01bcb14841d0a522604bd68cac80df521426d8dc927ca2fd4515847106e9001e00283492e7e001c002835500de58a429494ff2e7901be002800709b60d541a484d906a2002c137831109924f945158bf508c601bc07992bf00360afc57e847106ea144c61781a106510afe98c846508ce0afcbcb406f9456283c525806f24f22c1c584890d15f22ebc15f87050d0a63243c043678a525cf2037d31918c621340c08878800f00141a4835506a2002c137831109921de4037948529fe58a45158a4b06ce08f400383750a265c74141437588c601446e48465160e2c244868b050cc21a146dd95bb0c0220342b88781288a3b021b3c00506921de4356831106ce2c1c5848aa30cc2028c56881a92bd2148a1b3c0050016521425786ad035258a4a7f83550a460ca49bd871116a61194633406f800a0d241a8800b09ae056c26e914f0a4601bc03a8bc706520a544b9888115fe2a2457c98ef157501ae289806a82331984b028d8480170d9c00281192c520f4c1aa837500f20584289973d2c521ab4a2389b9130618b40054375800a0f4c1b3834906a203ec5d14367800a056c1e980fb0a4601be0ad89c700960d241a8806f053b1bbc16241a18dde337a08cc6ad000a0f4c88e89b8800b00140d086ad023235341e984b5283e168c2d285a9031e071c7079923142d068625a8005023235341e993e50d5a507c6cf85a30b4a1bac18884ef1c1e34bc0d0857d072e369a0d0c1811ac9046635680052c961bac32485a5196a5414379818f023223b419441198d5a12d4002964b0dd619242d28cb5031e151435680052c960f5c517991f2a0a01fc08c9545136a4474a1d4119896a0014b2586ad2a0a1bac32485a5196a063ca1b991f07ae28bc03f992b053a521437886f302320d9c4da8d110b7606821b3c3d72a0a507c6918a6a853b1ab425a80052c961bac32485a50d7232d204aceed0486091c76840079ef220b46f28f9c800b001c00281652c7a0254399818f095e4dec1944095896a001400381652c7a1ccc39c86ad012a64ac9ae8d5700c603acc8e818f06961514a4284af07c65b7426d84d907ba0a7404e822112450256002800702ca58f40c7809485ff3d9c743817b1fa102ae40f8f4a812b12d4003800502ca58f439993e50a8a02aca4284db2586355c1a584ef223a151c98b84af07c65ebc26c992b012a0ddc069873912de178c188832905fe10543518bb9105e207c6678271143a2a4204ac0630fda0dd45f0829c800f001c04a8df306cd0e660ec82ca86cf12d40038095000a0f5c356963d2d8e01e40ad83990a8a14a469383668733001c00280952c7a059c1b082fd0d5a0f5c03c862d02b65b1c25a867b0a5212bc1f1898309da642c2e9841f0b6e5d0a0d0c051143628ac26481e5040e08042008c4319ee118c3c08bf3057e555c26c81a0800f0e6404a957d01661ab400284b507320254b63957d082e10640038759015a008cb3b4007812a0e6425a957d0d5a00141eb963d00f218b420c941f2a86056ca338a1b02ce04fca4284d9313e2fd42ea80068733001404a83d72a861db21b3c7590eb61e3215fcc350f3a1eb451881311132040c78c41a18ae221c440740e986ce0ec41cc40c3830239e204dc53b07de248204ac09517fe12d204ac0050e661ce41eb84b50d5a025404d840f034218a40618529056a58742ea85d3057e03a20d0c4b5000a1ccc04d840f0d5a1ce4a1d80c30a520ad4b0e843f03420afe15f836083430804074cbed09d9030e25a809b0d5a00149f283d7283e1db204dc0050e66144c1eb809b085e12d435c818f013600141eb8513018603a450d84b50e664f9439c8a2b012a1ab431494852f5e13645fa81a1000f31c40038bf28343175419482ff28bd001e003882e81874f943b6409b800a1ccc04d84d701864dec96783288187026c26d84d7018612d204dc0050e66026c0d0808d0569068625a809b083200149f287391456081c20082010c2a079403a94671436310c39b84d9034220ba003c1751f0e3ae40038fb68343310c0288a1b18e21ab488e9831313e118c35581750f0208f47e18fb71f661f440d0409b896a001439993e50c2a02541eb861f0eda14a415a84b1004a026c212845709c1187e002873327ca1db404982b4885f0ad4046842e812b001439980950c3e19ec25a84170f1b171c99296dc8e6f063ca4240c1ac5a1364c6a40958cf60014305861f0e661ce428983d7096a1ab4060804b09ae137413b807f07ba02543be84810d720ad415f961d2846098c35546b989b6135c061c18f1a310256289804b00fe03f46aa80c3012903060028733096a0f5c30580c127ca1db429482b5004a13861d49748885f0ad40498b8a856b50ac0b983012db90306002861f0a2612d406084811466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1364426816f28ce443c19a962706b24be45c744d98462260426c8159066a0d7226cc2310ad2109c26c8b31064a2a3a4c0c9810ad2109c4ae84d89303043cac48cd889b3429c7fa81511fea3e4c77080d709b2065a4b3c7430e7e1c44a4d495d92ce2574190923c92cf30945f3831b16cd25765d0831318d92016383828f1009236607a895d2c6d08b6116903111b241aa4aed33d2861254e8768fa3099e436a245c4cf076d08c6c788231091623b429c85370dda2f04ac0807b00e626c42518443174e24deafa80ac846308c4c78968d22da2e3a437c70510dd248680981831f01235633e972090e35f645ba831f17d508c6c78823106b254a466342318462122c19d83630ec621c2118c23131e12136a33809331022e3a118c35d091623b419a833b04620d8c43887bf0cf62354426423186760cd424587bf06c6151c46a8569130206a421e823091db0f8c1f4849a909b270cb0e884c91ab110c2b4477181ea5072318c077303917763828c10846707841654085896a2d2a041c08501062242118c35d065603ec137845d14f2271c14187430bba42bc118823318f5108e33e838908451366a2287c0846726743b888df111e18c435b8661170108c626c8b3e845b08b47368233203d08b6118822d1cbd21ee416836290f31c143818707180d1dc64ce877090e32604a23448bb1e221c4245480f94fe448a245c48b101e291a245d8f1091621c63df847f0ad1122e3df856909160fa429c84b702522f02245c7bf091615a2437c71709fa5f8a245c48b283a1a6c5c7916d02120d8c36297a4909b604c32d483baa522e3a417c6c706c520b617082df00fd209618b831b1505208e37d93768e5b1c5ca3f872c903f2ef45e1480faa5259cc5c7480d89fa261224acad315b20dec567448f892a123c03f47d780f621ea3dfd01321da15bc87947bb83ee47b23cfc1092f491e663ce89368f1b4fc477c47378c96194436746b999da3fca355d467016258dc04884568c3f3e0c74d81812029185634d878a8bb7176c2f6c5ed0486091c70a45ed99ea38622edc5bf02f6176c12182471d65176e75a82451f6916fe5018f3b048a3a8a2bec57d1e2a05dc71b457d830205d472545798d2e15e2154c2a9045e2d7a2bcc1af30e5135e327864919561b22258c0ef12b90f76337821310090dd634d845a835f0f5c1e986d080d71c0437f8c0e801f063c0d7851100d6544432a86f30dd6144c1ee873d0c46003ca7183750ac212c44a98063125a374caaa44b1a7ca193c32b86f30c921514294830f06920d2c367841117550dd6b8e88ed2909003e0d7806b0dd60f7439e8c790c9e195437986490a2614441ba82910af21b3c91382c9001e136c6ff84b087bb1ce4a8941af800a01ac9f286f10b461bac0d783dc86eb158c8f2406b8a22144c1ba84d700d6001459644e18092013c22942f383be00b2035c5110a260dd4179806b14a6012caf444d9a1b651e482f42f3831e0dd403580050a2614449f284e1000a12bc179911d060225cc92383dd96262a5456398ef166d0bce00282eb00220c448c384ef16922c4c5638b0307ba04847c184d9109909debf682f304262a02035c27700d515e65298285120a252c47887e711ed01ae03583750a26144426bc35106920adc529406b831e0dd42898511000a138426b8311000a01ac2a38b4916964e4446490ff22822b7425a93f880d70c44002837506aa0d24b8e8b4916964e4446490ff00d612d656e832d155d01ae28884b5239201ac4dc9339167d138649d828289af334c6688c5b14520a0c5eb87e7172112d685f8ff90ae242ea258c4af2f65118e33b975c885f04847b8437586ea09de13b82e3067a488c3bc86ef19b909de399873904ee0cf463e4401848e347a1eed2b927210dfe9dd928d15210dd61ba83970a260f741cb873306fd0f7636892c307b90e5e0c7832886ff57a426b912686eb063c00284ef06fe15141cb837527ca10046408b9101520f7420ad3d71d3110069b6818f0a8a0c44382874f119e211c2008c23173e324c090915b1bd2130c67480b1094e25cc0488bdc88030bac18883dd032210021bfc005062213bc1ba82eb072e0f740c88401184632f45cf87072232048446788470fea041426183770dce0dfcc5b4401882a302c5c88401223110569c8840191a61e24008857886ff06cc1bf93b687bb0b8ca784375800a0c44277839706ea2c4c0c78191158e2cb49c888d30f121ef42bc8547024206240b5948486eb00145898005158e49ac2778311000a0dd41cb8add06561c14147938311b64e4446788c9108e4504a5886df22750e5e002818f16910dfe33d938e86eb00145a541f3851e06243dd87bf228223549c241d195e2117c58141a1836658d2005c6910ce2084cb29939724121b749604007990a2962002c005000e64642d185a50d5a0d441aa94111fe617b400585e9006e168c2d286ad099236dc6e78da71fe637e40f9814f00ae1aec235857106fe33fc706400b8d5a50441e9852302b633e2003c1d1000e002c00286ad031e0684890875b0ac21aa41f4825300a5030e0618f54856b30dcb4e41d1800a0d549f282b503a10afe9548252856b4f94002835500160ad4b4f8b7118cd0ad60038759259d07460e8973c85031a1408c425d8bb62402037c06f18c50746b148c14800f00141aa80072d3e) (ReplayFast.packedGroup 6 0x2dbe4cd896b16dd35266a48d9302ea35e2088c13d004e0444a5c4cfbaafa64aa535ccfb14d5236622188d89be72d2c5578ac7104e2b726e6c0211b991ac685286b120dd17b612382430bd935de6bb90e2876f400c7938ec11f1a4c641db90089bdb280c5d746b18d6242ca3c7c78f1ffd1dbeb4692ed2ce51c3e387876f001e1cfa0c2c1852f7e3eba0c2c179030a393a6f4cfef1f8605dc73c4de38da21b3c1e586970751030e6f1962901853796b268c428187030c7f74de3a53a3fba6ebd61f1b4536eeb008a330e85315662a817d1f5d368e3078c8f991e39640c38f269b3f06047be4d8782f23c626bbc6b121e1357e7c08fdd02fa42ba6aac1451bc515ce2b997ab1fb5352e37686f122e534fe36886cb0d361272200d0851df63a6420090bc9a7b55f430d4d2b8a1a4a6a693c17725e5348e5018c829a3f0254055422fa07241c41178e849a2719349324d118d3658bc3674d0d8e6e4bbcbe24d0782ee3a525f4cfa320be425c8428be91df533fe1da83bb218d33de0798cf699f733ec0bf81871e1533ee715817d1c813136626817d02fe38e267bca5b2d4533be095812900e656b22f6c5ed1d75238e39488e299d31ca4aca4a0b99d233ba0f4c1e903ea4142473c8e71415337612392f0997b19545234b95883a5a74a338d0c96fb10b49fa40a1814232f25b7cf7b212641046208f9e94530efc1d990d6943b03bc67d4a0b941628a40a38f00925728742eb892a94e333745ca45ef94e217bc67b4035806600d47954997932e621c44d4b6d96fa0c7c18a846b16d92da65b78b6899f7110466c4cf79fda052c0a78f2299eb0ed41dd90c299df0eec84e43eb8b4a0faa43fc04300823ab2309c61310fd33ae7e38e7b02f63d62674c3bf0772427a5cacb951fe12dce6be8d9696df0c5418f8b7310e211945b7424d849a08bc7d846798ae619e266eccdd02f2060c7874cdd9f5605f47904c05980a2cba5f8c3bf0f2504de095812927ca04da284c3bf0a112da65b48bf099b30f1c2514b698ad62da49be4a5b81e6296a669cf551f8605ec73c4c8399a63f32103d49d040e19ec6414cd398a63d8265cd01119963342644c7211a95305e60b8c8927c632e23a4c2130e925b62668d0ed21de3df474b8529196b05ec7ed4cb1a1a6133c7cd4cadaa5204a425b9130994317ac8c1919f1b59005e0dd8016993713e4c1f4c9784e2046200ac7170df60052606cfdb2f5640425fbc18321512ed65a38c0d057a2fda40fc81f06460c745da4c93a7ae16cc60a4bb397662dae192832316d5321e6658bd49903294c1ad4c7dad3e1db263cc0b1016658dcb4f9779004a008c03b80750da21a5cb4b862a98ef5a5c3184c7182521db21b8d31f08360f941b88077015931b6a0e8771116a166a634c69b28ce49bc3554c638a3e166a5b2c9d116c90bceb8b957707420bca61fc6870bd65bea3e4c6fb230518ce4698707262618cc3e44c01892219dc2104bb3987e0c7c5d94b8998020c7c5c449cdaa5250744e64c5b8fc65ed211cc66504e2084411c4c57aa5259ccb9e4c4b9fee3a040bb8fcc939b5f1c4e6860e9893453c3b64c439d3242bc0c38f8097032e0467d4c358df61caa0dec1bd18d119161bd8645109627ea613c3932619309660892fa98471c5cbad496180fe294c4b04403863a100a60cc4a70a75304646d8785277d303e99096ba98170ca41ae4bd3965e02845e94a1f864a09c450f4b75865a2dd2603c1ab208d300e06d962527e92ffe0ff82cc8beb17d49cd4bfb87de0fb46a1802c97df42ac7ca84cd21612fb633b926f301235da5f5c5eb143d132e33086fb0d0a6304a7388d1119e222443e84ca85ef0cb493382f6899717ac44b84cb0e550b6e38382da97cf1c44a4c4be18d0a2e0a5eec0910835100e201875497af1beca6d93be8af315e436748a9915249fa5e1c2bb04c527360c389cc977b361c6d04bb9aa7e365a5d7cf611fee05d47e64ba3a53e3faa3abc31d0cc21d5a5d0c2e3056d2e7e6d18d5f030234aa5c8d0051ee606047474237846e3f7a5c5c5412cc92e160908c1e96eb5d6c88a82f696cf00347f54921924242ba5afc3e328412d4e4ad8bef02ee30aa2f6c5bf030217b253fc24704964132325c64b0ca21b22146c53b051a5c62535ce751e9a05ec7de46bb965e1aeca904a618166296e20c989e8cd7307c3358c2a94b30c3c1944a478c9619441f196a294630adc6e64a2f81aa4fc2515d011109b21347ed4a2991ce282c7914a2583d607d48274a219b0a4e445894a1d8796559412a49b58bd20ddc4da498194e614e2102c20503810936716824d1cb5205e40b84fd09e2306240bcc0309f230320e8ca5b03a1186e30d88171301186e40b90108c33186c30c807e86db0f341b64a1788761b1435f9608941f3ebc2b78fde941b021cc834a0386b2312a4fec60d24c1277e14b82c69387328439f49b987a209524cec2852c4d261632686530d99260680a856d201921360bb8e96901f1a6c1428289260a014a1accb8506260c8457042319c1208c426c8359109a4ef40b7880e909b0d64118898513025234426498584620d644c0884d07d214cc25b952919b12606118835912ba42b2426c87716650d66118835909b3063c6e4435984620d649de84d928ce2e9a26cc95d1fea429c0a88fc91dc2035c0cb87c10f3a4fd4213856886b3)) (q (ReplayFast.packedGroup 6 0x30ec38b8df317ea5b4c0e84525982a15043ad8759016202cc012802318ed11ee07a9637088611ec6e9447f83d20a94166847e89372acc5408ab50a6a2ac223fc35f065219d46fb8569095e110c39b89570a71110ec59956b2bed0e1e4b5901085cb0aec2eb82e4854b068c17082df059a07a41a3833d06760ae45e085270a4a62cc1528ded225e45641c380b2854b2f04c598d130da20a9403b847f1bd90a960598dd3146645840d782a4870f18c45e58e20859b07a448a810f022a515c0d18387067a0b321c3c5291242068c0f4852f122a00740878387088614a429896b71099110e07a91690ee220b41e9847b05490e1e0f48915003a14bc29485312d6e068c04682df05c20e1c36892bd2ce601dc33b841b09ae50546d44387891e1dc20f4c1a3070e126c221935d23aa5aac1a980f92a0e348c8ac81e88ae731ec60b881e89d3541c3b6449b870e068c22191d52d560d4c07c87371a261b4423f95071a4511fe8ac83e12af1110e0d195070eda0e1e0d1916d0a520e1c1a98c42870f068c8b6836685ff150489692ce83d318bc70841a383d2068c2b1935d067a48343bb86a718520b060ab8110849b3f64683900e8463104488042278da2514436741a3834607a61188547044e07a412682c1070e0bfa21cd19525c60704015838488472d1c4388ceb0e522f6a1c3d1d5225e585c67d935d0322456431793d714d610e465c42ff858209340f4823123aa4d740c882270a8e0d6c6af832b0a4e149417f8d2301e22824c959467070e32ac31682e50ba64cf4a2f93d6870f0e1c60f895b02fa1ac217fcd5f08ba507c6418c7b12ba245c61c42c1849a07a411882270696108c19482c1318a4f5a160ccfb23aa4d742a384430a4e14942a0875b0eb24c5c66982ff19a210e4655862d08fe1bdc1f98a090582158407582631a3e2704042447f88fe03ac16582330baa22fa23fc2e512560b2a172c4e905ca15a2221cf53261618bc87684398cd62d1c3948e9d1fc205ec7c24423a3aa585cc628328849b08c4aee824c870f2d1c61c977c8553110c68a424d8a52089c621823126ba515c113824d038214a4b5b91d506524c2c46a8387212e224c74c8f81210a0aa4822424d8a5214c4b5b81e904624754113961718860ca4985842283d308c424d81e901e22824c95824d04fe14949eb959f004a19dc8b08de3054b13a42b4427fa3f6291cafb853901664cf4b09425f8d2e248a126c0f123aa10e4c5995f708fe02ca0f4c49b046247549ae822718f219d40f497a1225e47d41ad91590a4e56cc375824d0ae61e2a126d35d039229ac35691d5258603e4b0a813f0fae34fc2b0869b087a515431585e104be09fc4cb824d165e30145e989af0e4e209a126cb93102e0c7c1268b8684ff33ac6ff822d1a9607d406c827f0fde1ffc8b882a7054a3cc20f4cc790cea126c356823123aa4d74113834b130e18543c5873709ae1cc42b486972bee4f5425787592b6638740ab8a0909c6508cae880d316f64c945ab81e919a602ac51293171a3e054c1df92f083d32dec6ff8d4b1bce176c0f48a0d04fa3c447e98e471faa3efc3f8814b076624fa70ec7311245261e63c849b0462089c2a392c302ca261c2a087d70ac225ac6684de79f9e3a0c0bd8f629a973adc70e817b1d49261eaf0977726161bb44c3853907d21f5a63cc3290936089c6914c17865a626c1918ab696bf1f5c961449b89365774118449b893614a41138c42893714a411891d526ba0d2c194930b0cea5ddc377849b126f1b3c2b9c6d10d2e18aa24dd1d526ba2f441634231846215cc29482272e7908c62b985292d6e126c2b08915003a4af4b46967300ee09ac11883290cfa47bca8883890e2650aa2b9c2270eda126c2b9844311db03d449b96368ae723b41138363065215cc60a48ed893623b423f963691db126c34d878b1c3d126e113849b0a5223b4b9e4987ae762d7a476c49b2d1a126c29485312d6e0d8c426d2bd065259cc03b930b130d126e113876d182e15a4257884d11da126c2088538909b305c1b18569095e089c70f884d0ae71d6c2a08759016202cc012802300ee01d4abe96970c5e2f2c5a380a117ea15cc9794c17844e1db42b48c1701ea02ccc598c6a982f0d8c2b484af0e6e14e4194867512af15043ac8c788d831ea4360484d98d65dea113d5291996352c67783631bce04a409593e50052009c010810d00f601e41c281c1044e26c44ab856107d214e43ac875b2d2e5b245a98b47182e028497993b31099255e6a58de70256453c67793e50252009c010802900f60e1403c81c1044e26c4039810b021a0d841b1833b0ad23bbcbd782c90eb23894c788956844f01cc03c807b06c219d469f97410c561a5c36787d7044e386a6f3cd4b19de151464f49299252379c4a24e258ad2128c27485d716a538865a38b4b0e2e37ca6a5d5291a9644c466585411c3f0ca41b142278676089a70dc5a507d24f3a5b8cb711659386626485688d77348c8ac8c83262e21c46268a6d08d61aea70bc005177d385607b81a49c273a7480b81771fc128561a783491145246e48e891b16450b3616f8a150599312e0c28c4a9c2319ac4388c82923b24745794dff9e8a3ee40bd8e6c96ef0c7c18a8b769bf703c4b554cc18652280c6af8ddf250e1064aba86a9198137de30a91612c6d35e60d691970391) (q (ReplayFast.packedGroup 6 0x7460e886a5a7ca171a0e8c1d109b70aa411dc529175507462e3950d0a5e1bc411d84db001e4a2429c81d10a522f920e8c5c707ae14bc32786490dd654e49e58c2f0b761b3cc8f941d03a22fe211dc5c70a5e17a41bb864f0b4619242d2823b321e1b3c3528bcf2ce62ef2352c64f2d3e25b42b485290eee0d2429c46519bea36822ebcd331a6a05d4698452f8de21bcc375852f0bae176c2eb86eb2a0e1cfa2ebce09031e14bc2eb85c70b1a2e7c3278d83052214342c58ce717560c046a3862d865218ae32a85a90b4e05c45cd45dba9fe5c62172c2e51779175e29786f1256e59cc2978d1c8b8f1bac91645b7868e0c3a2b3c64f0c921b3cc8f80ac8a732ee4a9f8d7502fa3512297c6eb1c1215fc91645259afa2dcc68b817f1ae913a637594ff22da1cfa252c06900c6129224dc10f1229123e18c832515c111fe5e29923152111363278649089a1b2a23dc06900ce632a227cda71aca05d40c08d8d2c5234ba1dbc529076d113669c86ce88333a5c65a8f7c88230f8c68641d183a22dc2204cfe71e7a06047334371a7a2363a1b3c6fb19410cc6143848e83530efc67a408f8ca619343cf403588161512000c001011e1bcc32b803503520c34b46864f0c9258a42d285a3257a01d403b862b0d9a609437592c70b4616946ef8ff318620c8c5c042e58bd20ddcb39968d179d06a604780010cae1bcc01a81a9066a0c3a0d4d4670c9e1bcc2d285a92ab60bf4b1491910599023e01a808f277a06a41938034835306a4198426b944a2642132c31f159506a60478035275200d4000808f035203c413241a9811e00d400081a901e6099699e91aa83530004677826506ce09ac1888001006a519c0478ca3035210445fa98bd06c2081420c8409082e151c8fc91ab05c24cf403b844d17961abc97e965d0936171c04a85230dda0b921b3c1a9000209ac04780352c7e46aa198c08f277a00d2135c0350002023c13541a9806a06a404793a884d702c411291aa835300d4000808f192606a446c892d07be0cd44c0425f99de30520d4cc6b0ad1023e00095dd000200d40478327066a58a41af408f86ce0004a33825f000200d419c8c6f22da48343b382eb2756457416f96732c524af4b4686470ca21a9445e8a1b0a52578c85e8371035209ac19888e731e2023c200c7db2f2d097e1b38001006a151c19a9629257a5a341af831104be14a4200425f84be2cba200d57d31e10d9e00080352ce658a495e968d0cee01dc03a80630e6e1b3c36886970c5614a45f185b7083500061b386f3000200d432b830d061e0d2c1dbcd2f1b4e05dc6c64367800200d49de83b7006a09941a98367076e00041aa8401006a0c9c055835306224d748ea82650a8e47e48d593a9278a19343298bd12e4e4c5c22686af093609c4c7c8a8302422a2a226cb4716922d2c54a978f155d110e07b828a880300d400084012779108e8e685688803000401a8265076e47549ae835506a646ac9e28bd11a250ede00084e9006a0994000876d06cf453c9e243019b82345c6cb81871a890b365ff82c6800300042948e08855334a46d040018a52000213fcb8906460c945b04265866a00d2118c0f922d102f61918325150500060008de510760006294823106aa00d417e80bd2bca113ca7d830304ca06ac21380eb325636c4226963106a6425c87688491d323e8c87290db01c2000205ec27f04620d4c1aa935d23aa00d417e80bd241a18b416682a9183a2d1c84b90ed0e5243d2154c35506a60b349ae91d52c9a585c1548bd11a2a0f7c6bc856716dd0b3601a82fd06020b3205ec27f04620d4c1aa935d23aa593401a82fd060242f484b82cd21da0d9c0a980511f023a648428efb21ca00cc53a81f5048e0efc8f680bd19ba217421384651c325e721b3d61705522f4468a83df1af221247d18f8118824112166d573058d09fe29495ef04620d549ae91d504fe58c422694fb2bca113c313822684ff00d468586ad04620d4c1aa82fd064e0c442a382cd0d0209fc0d5886909350b3629886ad26ba00d417e97390ce6072413fc99b0801097e5968b3119c22cca0d4c159027a0d848ae81a8846354a41b341a3878e08c209fc0252d65023e30e83b6806b00d409f81a319de023c70a8c4a8347023c01a834906a2453c09497130052373209fd529006b023c0d1935d06ae0d5407b8a093256067409f82cd0846097cb4f80ad0516008c0e0915d28ce1d8c501887f006a3304857844321563b9481b9287211a429420b8a0b01b607c4aaf425f8346023c07b8a09059a108c1ab834f26ba4754142969f267a097c34c8d8922d5097eb4f867704fe62cc26b825f19ed108e16681a3011e03dcc958a0906aa0d5c1a7935d0a8e11ec6288a6b26ba47546919159225e18bc0e496170846320c6268cd1262e1aec6e48729132e2da4235898316da2ed4645447b811e068c1ab835501ee28241a7847b2bbe47d223dc08f03460d5469182cd811e58a4294808f03460d5462141a383460b3417fcbaf18aa361c79342cd83460a96294892083d3228c2948b8e8347023c19481a32c524afcb4f809105fd068e1b3876c811f068c0f48dfb2a0e023c2b182cd0a3225ac60640a1a25a1d72047c1e9059a068c16f82e108f611fc152835f065214945e58b47014230542a0875b0eb202c405980250046023cabe96972a16) (ReplayFast.packedGroup 6 0x11ec2bf806909ae01046a6804f009a64640034041b22a074423d804f0096168c2d28a4514be29bca848c32806f011401b80411c2a049403c808500ae01040e88155316607fc04e41558c9e19243648178824b01141aa804506a201e404280570082074404ed51904b62cba03cc085008a015c02081d10c9e19546528b5d0796114437884e50c9e1dd43578290808b192437580450ebe01e404e80850b4616a418698b302bd021601b80570082074437885192a860f248a784ec808b00dc020809d02ba4b0c0428044813b01e401b80570082074432786490d9605e46d398fb1c1a383c701856f19d901e60e8864f0b4a168c31286490d9e641403c8057024a00da042c041006e1bc402b8ec51a3100de042809d038e00dcc8c8355090902760e380370b4616a4b2798b306aa021432786490d920552042c1c7006e01040e891d516b900de01b809d010a193c32486cb02a901164da823a806f071c02b804104ba02740e885e9006e193c37886f30c921bac3ba86cb09b60a447068a671aca383c6978dcf077a071467680df02f6052c2a6854b1b1a57e46e180450f2247b43d087b32b2222646a089e91ae502760e3804103a202749ae990484bb01041a980f1316664ac2b3425b9c1a369c2b78e02838f113c0e3423b808215120e3c04100ae071cc5998ea838f193c32486cf02f3074435c8e0d1bf215c46d341559c1e07442f483770b4616945e282ab185902162d185a9038d015e02081d100010106020808501f6015c0bc8497200e294c0aa8cf883ff35bc24241798082015c2c0858b0a7a05e202bc0850082329402b864f29ca163cb4f98ea810b0744020808503fe192432786cb092e632c03c8581024b195437881250a7507fec5981d10b4a168c31285a902bd05e632786550de2453c2e5853b30ce4fac092845b2fed0216020858f03a2015c22683630082160429f86550de20ca4315853a80af162c02b40418082021437986eb0de215fc2ed4085810a01042c698ea82bf071c23f408580821634042815f29fe05e20afc041010a057c2c696290a71057e04280410c9e1924a2781d10b4a168c3128d4d0dd61d7c32b8ddf224630e2042c0410afe074437885a50b4e02140b0914f28ce55146848077120222d2042c6570de60214b4f96290692150c52c4085808215fc2c6808506c2057c3b782fd0651057e020857f1a390216020809d1a9a193c324944f1b0615fc2c681d10de2195c2d285a90b4e0d1ca338d0904d207fc042955b257a01dc12e88b4810b195c379830f010a36646a781751afd015e0e885e906ee4a0c02b8ff2813b074432785a30c921694367862480af07442d185a5198a0aa2020c09d00821924375830d0ebd010602095070b6d010604e859b0476150c2d996732d3e0744059807500ee632c02b82e528ce0c042b585e9006e16942d385671a9a2fe46a485d70082057c15d8db9248a3b7c21383a91b3635440ba8d8082bf1924375875f016202ccb4f864f0de616942d4834726360b3204ec4e90a4a096c04e85830c9e195437886490b4a16a42d3987d0c5627a46538d0929960ea4c54807d0d920704501815e8a4b096c04e86f30a4a0d3c1ab82c68a4b193c0e885a30c92169436785670c4a136a12dc09d04b614f43b2425b84b60272274c09d061b0d4c1aa856684b71bc432a987c813b166c294809c82bf26d40e885e906ee168c2d28dd109d2376c5368c98813b057c04e852482bf096c8a7825b1d8a0274186815f19f105e66d38ddf02f236320afc09d04b63b1418680f302be5512186c6570de60c340e8864f0b4619242d286cf0ace18946b78d4d03a216942d18625152a2cdc24784e884b7096c294859a855307442d185a51991096e29c809d8b3614a429785bb05520d442cd8cf90caa195c6ee809d01da096cc2280ce8553195c379856722da0aa22ddc23b0b3516de8a78cf90acf074432785a30c92169436786251bd514be29e859b0a8e074432785a30c921694b4f86cf0ab218941488d4d0b46169459f8b492f322cda274c5e91b5e16b46ed40078bd20ddc2d185a5178a001a242c5e90b46377c7078d2f090a36da155cddf1aca0aac6db44db9ade11fa007c50d001d11fe2f483770b4611fa02bc0571b3a039c6c943018bd20ee41dd8df085cb5524aa742a98b6e0ca20e8c52f0b8e07440b292c30b8e07440b2852f2712193c32486cf03a2171c29785a30b4a1bac9ae990f244507462e382a905ca136c17282a903a2171cc5994ff0ca10b962e382a902c207441e9852f001e146a154c1d105520c0429c961f1bb236840c18d5c855313a417282a889d3063c2748567173e2eac3278775052216942d385c70a5e003cc25865510ee116c024862c8acf08ec274d8b303a1136ea7f852483a31a942e3852f0de216942d381d109b6003c28883010a72556c27683a928ce16ea26dc1d10b8e14bc32787750d620a420e8c5c70a5e074400782a50a71074626d86eb03a21cf42e3852f0bd20ddc274808d0a52452c5cc44e98a72519c2dd864f0ad20d1c3bb41d18b8e14bc39c83d703a2159c0b0851b0b8e14bc37886490e1e003c2748d190ca1159e2e3864f03a21dd4148852f0ace0c045cf800f19ce21da2b3c5c70c9e07443ba829107ae14bc37886eb0d62003c05385130a7230bc04685668d63339c357c8771c19)))) (q (q (ReplayFast.packedGroup 6 0x1af619a86bd06b91c266b88362875707fc94c89730e860eac4e2848f04aa270a35ec335060619fc1b08e1b2469001e00386bc8847001c211408f800e023a103c007040d1bde00397388de7001c52d46f1800e2982375c007142d1b6e00398348d9b001cc3246cb800e5e9235dc00726f51ae6003958e84cf001c13343f3800e0fca358c007269912c600384b08d5f001ca1246a5800e2652336c0072c11196e0038da88caf001cb6e4655800e34ea328c00722e5193e00391d88c93001cba3462d800e5b4a315c00722d51876003962284c3001c1304611800e26da2fdc0072ae9094e00382528bd3001ca1545dd800e53e22edc00728d5175e003946e8b97001c45f45c7800e45ea2ddc0070cb516de00386f68b67184461e45a98932125c2d3c295066a20b41b082c5058e04e44e345a58e3230fa2d1c6fb076d159e3a88d8526c9002e29e800a8a5f074c12744d7968e4bec58143b7af3627da132c6fb0e0a3352085d18300da1772065c6d52305002e1db800a8163460c9688af0807702f41328a988017002c2cd401985562d2a005c529007602c400c80cb09ae155c005401982160064058410b8a5e02c629485470076032cace85550aae02c48a785b3123628ac2b381850e2e541c08587291bd1159e57b8a9b0fbe2c9a2a1c02500560fb451a40b18eda02c405980252ee9135e14287310da219cca4d448f821e532c09e42e587d25b2a065c2e312cd00ee01d95ef01950ab634585e729b10a465a68b151ab2136a01dc03b0196166c00cc557003107a62d18b4e837b07a45a740198a52151c26b800b050a1cc4368865d0ce6178c0de85430032123c18e8a8480330064add8c250c762be45448ae50e122bfa00ccaf3162a0ab459c400b8a8e159c172800b062206142d9801880170a442d28ae1160e2a6457a989b00162b2a2d2cc2515f22a8c46b8ad085cb2c645848b5115ee2b8c55a87050eaa48ec17285a129522d122b3c32b052214e450185670b4a52a40de45a58ace2b845838a9915ea2d0c10986710b424e5a2b3cc2510462a243388ae48a732c645848b5115ee2b8c55a870508050a461488b4e89af14a42b3833509ae16941a885388b4b31f41b045a396322c9c5a88af7159a048460791c28acf541c8a78335278907a658c84f3164d006600c81e88a73344c8d541bd962e2d445838af516762a6457083db0d2206f201dc0cb0a720ca42cd85290ace1834171939303fe0d8cb4f8a15229e04a4013803a8acf1d0c36895072d3e228a2a1cb6b039914e62cd852f8a52149644282e3066a47e43a198bd13f9135e5cb94c311450dfe57c8aff1512456c55d42e58cda2c6454d8b3d16120dfc054837b07b6378215fc7190a41071e556832d15b503b68c3800701da0afa065c1c705ca032c26b859b0ab22d2a26bc59b023615542ab8b4716922c4c5788b2109d24c42065c2e5038e032c26b859a8a431a0c2fd44e9919243fc46788472d7646a457c44db964646a458244d78a5215642aa855709b62bdc5a78b271612135c58c44db8d0a04ac094950700e600840578b53145606146f48e1304de1ca45a684050231135e279846121c5071e17281c7076e2d1c2cd85470aae2d2c5a48ac716060c8c6124485b1fa2d3a23fcac9162a24749d2430d91ba236c423878508f60c320e3c0cb038d11ee487918286db1f8c444836d2f720d1e5628a9315de5edc55641d1919e211c468883105fa07445828abb15f2171457d430187d25c1a0e3c59b0a52071a172c0cb04f1071e63e8bca83532c4c5789895166d032e0e380cb035107462a791a315d106a62cd85550ab214a42a385e30351042e17286850ed6236c0e8810b0f0a4efc57941a9825604a40398021015e0c040c282e5059a0d1c8f4410b83a22bd2065c1c70ad6453ca01859b0a52155c8a7812b0252541c03d8073005200841d380cb015e001c625810b0e460b1ca148349149e28ac6f4815300a21b6c6f48a2b174621240d495cd13321872227d19f2d8511363e38196880b2bcc2308b04876f15642cd42a9866a0aa21cdc54f160d0db65798ac915625edc54b434791ba236c423878514420c365658b25169a171458b4301969e2bdc5a88b271af62c6217eca8d0a9e2a22172cb4716422d245898d7b15e10b3638b871f16450aae57b846116110aa6195833b05522b345a88ab5134e2b8a154c29100d61c5c6f9919b11b61e148c18ae11566209c565429195be2d3458a88d71561071e2cd852905fe0ca429491ab0c9a194c0e3876c84bb001cbd4425b800e449a11dc0070a564dea0ffc6ef0e7d073657b81cd1631074646f88db10621e149d78b49160e468c54c41cd967a0ab45a841c7800e5c6a0e2c143032d05e623e8b9482bf0c5c40241558a964b12092c4fd30a1029e4f387fa813b0514c8840858a822352035c6fb00d501e6202836c80c30f4c62f4057896e3332022ccc7178101061da839a806f19bc03040079c1200dc032800700c601142c6819c800f00dc003804100c6006c05683b6808b00dcc8a81d108f6013c026804b0b4a380c6b98c8513ae37ba020c1d108f6013c026804b0de2168c2d280a70a4207345248a3b147e29042f38e0b1b21001e0e8803708f6013c026804b0de2169400380a70082162c0e68cb2808300dc00386f1014e019403481d118c5001e2c081d1006e) (ReplayFast.packedGroup 6 0x1d2c113853d0e6e12bc29d92f505221cdc257853b2ce60ca407e887a8523221c2d342278b161cdc285857f31264cec11388aa83a3340c14282df05c230f439881d10da2514c05342278d36260cb2f822700ea4c12141c6fb29b9014e02995f103d315fc05341d1850a1cc419d81e119c902f634d845680a7092405384ef0afe162c45a82830a7a0a440d880b327ca05ac296852b06e61d2c487936d2302234c3de88cf108e23443f181e9017a187c39e847f03a25d6402983010d420d1a148c249014e0a0c29e874b0b1615fc277810b075605aca7f8c6d06da319c30f8c8f0592563400c82911102639cbac8ad105ee2c043138aa28593014c22986a130950a0e05382490b1615fc29e93e5061a0b240d88283116a02cc19a8da306a24f12164d3e5116a042c1d5816b18da0b244f882f52b1a22045848ad115460b346478b7487574f945d4876c87374af466f437383620cd445a930506da4a54416968104ae1c221b6c8b501264c1496e8d0f06765e14c2582e4861b056c9d6813d0a3e009c01083d70c9628d217ac285067624c2164d305133a340cad186d085071b44ad1870884930924053857f2be2145428b850d05ea0b245a5853d16320b8c14195f115c61d5c18e88d10fc62ad457b97b515350b261648685014e145428b82e305061434277874b0a7a0c34195836d06e6232487f91990e3e2c2a1b9c6610ea601b41928b6286db1a143829183119e232442390ff1ace466436f871f097e0db446b8aa686db311456d837b12de3182186c2e318150bd619a95e9275a35a2164c24916260924053850d09de14f45908af109520acc563428385066432159c705184262d2154c70526850a0625487dc84cb04845614249814e162c28a851714a61b4c39c836106c60cd43a58328839b290cc41802c838317ac1db86f529b106a68e98aee830b1a2464b4135a68e233a08dc18f152d03d6c0c8a9a814f14fc05340b19bae0bfa053c00b014e1604af840a78a7a046c05381850162002c2c0813503522c1c58b8af5095e1d1cbfb8b492996139c0958acb05520f1c07a81211ece61a43878d631d5609241b08bc3156506a624c8497038104d6005811b0352447208dc53d014e02c40058af5162e2c945a684f33166600c54c40a78162002c22e80a70a7a12bc6b6940302360b8c09c81ff0e8629e44b985e31a5a0d8c1b0888506220cac0e640a7830a02c4053800b05c61d0c1ea85e30e7e1c4429e858108ba04d4bfb84c512fa04ac1b0832b066a09941cd861e826b002c171874307aa1cfc388929903fe14f42c0848922361af4a94810b05920eac9d681350d4219fc3654265991a32ec6328c1b19c60c5438541cd95c22bd458b8acb0e162cea0e0c1810b4e042a0c2c0b116a1042eb5b85428163002c058810b0b0206142a18180830b002c058810b0b0216a4b5b8181895e121c24b94cb09ce0ea409c85b28237121c24b8499145a57cc21b8d6d0e860ea436387092d6d042e0c0800b0162124424384970932160441681e91a06042c0d881c12c6e1bec3b6818502361d4446484e921fe2a9c56a832d184507065798b05162a2b7c5588705065a100a085c00b092e126441684912c3e042ca9483291b4506c653e91aa82171c2435f86c50215060605380b0821714b437b89cc814f002c24b8499145a1d0c0538281105d02c629e80b10016160422e810b095e06040e6813701ea587c296870f2996139c1e3849f30d201d409b8da30c3e06c400882eb065106c609b8b67191e159c468888f1b4612bc33097e50bc607041d194330652043c19a81710e120c0c5cd8bb1059e06c404a81b3153a2a94c5d8a80838356741c783a9004a00acb5b86a5066a1c540e0836d06e6170a0c0c0b1095e042c264800b0ad635b4a0183c7229e099424f897d30d2034c077959d16b21c8c17181ff0e8617bc4b98d2d00a21e3c135970303010996a01800b1ada0f1c1c784af0b021224a64911b088210fc087816b13c628b443c81ff0e8648046dd85e304aa48d44e782c50e120d8c19586cb062219743a788d1119222248a0889715b64b2417a828f1775042e5a580b1001616042b5810b039a09948c188cf10fa1fd44688831095e132409b94cb09ce0f1c24f897d30d203bc30f8c8f16ce0c348c9836115ee2d3c58c8acd1612154c16782bb2346048443382b3081217b44a7430d9b460a0619a832881eb1db429d80f52ad1073605884af0016160488d81a98912120c2d383291399042e33080b1001611746b683c70216234444781a930d20b8c3a183610bc60cec4f086b28353002c0589403229e12bc2c0911b2c3e323ca6489e3168a2cf42f281cc816314f429c800b0b0202c40d482cd05021a14186847b03a21daa140cb21168e639c9668b128353002cbfb82e302561cfc3a187110bc606a4330845d0bc60f54bf2897d113e323c39340b18a72002c22e848309121ca4416890f055202c41ae8361119e0c44137884705021cf65898b21168e17145634181a02206047be4729801612242418581145a07fc3a19299223627344b986bd06511c9e3c28a2085930b240b482548a7314e40f4470f81de4b7229cc00b0e1e0b8c3a184c506c20cac19a833b0a711c3e00585810e1e07a20c0c1811d2d07a65d981e88e1f12242418a2d03fe1d0c94c85e3223625cc35e8c7b0399)) (q (ReplayFast.packedGroup 6 0x39ca0a8c14f20de00347f580030156420c0458f8f1bf6419c1538101025e0a443d798870d81053e0068feb06a6022c7c7810120ce04bc3da88032a4a40940068feb00060d4c045834b26ba4c9416340ab801a3fac0458f8f00060594842814f20ce4b0c0ce907f01d603c476d8e7327ca3d2c08080ab025e1ecc3d19591085a14a4843414f800600347f5816523aa0b8c291403f9b661762006c1591f7600fc841814f00064214a7f8f4b001a060c0a8961f28ce41bc843907f1db610b42b88afd1a222cb4002956f1f1e540c3d8954a82b300fc841816b27ca2fca01fc03f032242140ac852917450566842803f000605447dd8bf3229e3e3c00098b320fe19e426484cf20f613bc0ac95070e8505660ac86f100e604aa0acc5d3089650f20a8c529210900fe0c89087007e13242668f8f2b12328c00681590e12126a01fc003210e15bc58d84ef02a23e3c01f83b71b9100fe842819100063d2c651800d2c3e00fc83f4151a10a064400184cb229e3b6c651800d2c3e41fc2b78151077e5e7442d95028117000c0ab808b258641fa0a4c00f0665022e4d98f4b02ae000c6578e730116419c1a9818720dd022e0ab8003195e39cc50480eb1db602048ea808b01c205243d080ba829326cc7a582cf00064d743ff9525204a0524837834b178d05260a58311059e0a9c1ad82c305a9022e76d8427085a220c84395cf09c606da020c3d504a9000e0019084801307e439d400380123e3c2b58003210616342c5914f1fd641fc7a580e50292022c2658edb0082137483d83b3044e4922045c003210616340048f8f229e1324ab78ca280833fac0048f8f02b605d49d68fba800700247c7804b09de029c2c78583000613248a780091f1e329c7dd907f077e421c2b58f4b008239cc07894671db610b4045404180123e3c65386f8800700247c7804b09de029c2c7907f077e160c843856b000603c4a338edb085a01047dd808b98060fc405940418eca52d4653400380123e3c02584ef014e160c2c78e73008241bc04580eb229e0d2c055810f0126329c96e8003262a07340ea83a8811700247c7804b09de029c739858f192a00c42c1908720fe15ac0288edb085a022c0558ca72b223d2c0a69087085a0efc27787a10f4a216c3c888410a121414aec847730520fc430094a707a24222045c00909d101060bf818708e63eea004c08b008200248429713014d022e9f2804180123fac0068f4b00123fac0ba8fbb210a14f4b3940098ad6131483f80091f76040c84285830b1a421c84184cd077e54ac25c87b30f4601047a5982902f639ccad384170116567452a4041a10a16348418583210e13340048fbb020612e43d987a30ad6131483f815d2e26629c7398c95008203ac5be8eda80830efc0a38043099a12e43d6945b03ca1ecc41f885708f20fdc83c83c5236e41ec84484290be6010223cc1e52afe11e483d860114664222241c07d03ca0e9c1b289da88e759347a54009a10a59347a5800920f2131483f856b0b0616348439083099a0efc2398edb193a134444c907b0f66567441f83f12bb111ce843964d1e9641fca3394fb2bca39cc2138c9508e60fc4ace82e488e70efc2668101028250b4239400986ee593400498290b1a4212004d64d1e960504262907f0a2215ac25f800928ce39cc64a90850b061634843848321050026262907f097e14441dc856b1db63274239883d107220743ce837d001202ea25fc4272bca3b6c21684be8a230fc41fb87651ce513a68a78f8e8997453ca33800c85870b0c135414f829e050c0a490671f1e3d2c08392f8898b163c84244bfa10e160c8424483899a36f2106c20d146511ee28c861a884b3a6c72c856f1d2d0ea60cd819900fd082628683a924a21bb4c898743084a120c28683a90e86082492886ed32260ba40538c3d08f5120e28683a90e860d5c28683a90e861b4424b84990b120eac51644258da2125c24c8a2c87531884212860d0a1a35b42aa8483075259844f380a68907500c21284870ff2597c0ab80eb1b7d1096286897e803f007c2128617056f14f44dd401f856e11fc15b801f084a185c61b98a4856f1094b018491056e188c241800b0a1a568c039873301e61ae4af48e1e8017002c2ce4483ac0629a4532800a856f279c15b980b084a185c248801f08fe1634ad5969c88ff0b8c23f42b7884a1884311848314c612fc28695a3069e0ada25fd4a509071094399873513ce11fe025804d1385109624897bd0c961094600848313ce11fa244c0252b3d120e032806700d2375223fd7bd0922192c2128c010b3a145c28a847f00ce375223fd7bd092210942ce85150c96300433b841b01e6299410196350712009495f4425884a124423f4425892219dc36497bd0a2e14543698287003e37542129643071111febde847f2c06002a23fc35725b111ee3a183570b39115e3538776886f029c2cb442b8de65a7a204d28b0d71100e2778c3486e30dc444c43b7aa0e4a6a11ac66f25d6595411a43ab80964a821cac6632d850dce3418bea85e75c5c02782f286db1bec38b9756868f029c2ca430d831e0004af842f7a3fe2cfa17acc3d14a61b3a170c511001e144c64042d78bd62e0a148c1452b920b5a124c7190995089e06d842b072903f602980fd014e0746285850f14a503f6053858b00a6142c2bf81d10492) (q (ReplayFast.packedGroup 6 0x561c045984311ba211c47f898f1231028e04a801f00c6013c0248069302a27942514095814604642ac80a3023215540ac88f705360134024809507bd056614d804d0092098c1378119014615642aa83de8233028c14d801f00c6013c0248069023223dc6a18159228a52d424f41198232252c22e83a287bf0194033806300d2561c48f871f02321a144a586610146117435b8417113e351c3c2847d12164c4448c415980ca019c031806902b2561c48f871f0232252c330829b08ba013c02680491a86098c8a2826f1a8e105a0acc29b0ef1046600f893a8147007c49d801f00c601a42518159068a0a6c22e8065009a0124033894b2b0e24143308685063a028c08c98cf11ed0d16027804913c9056600f845d02b20d1449d894b11ee0e8e11388f082b3018c034801f094611741d18311003e0194031804900ce01a449d894b2b0e23c43428227023223dc137815887470a9cb8980b18162248214dc01d0536006c511429b85360194031819d05360bee027804b0b1216442c784eb05850a6e031801b015a11e2104c04f009632c4870401f85f60a6c104801f074616442c782c287470bec00f804f00920e8c2c383de874711fc14dc2fb003e57bc0328063009e012c033806905361644243858909d6247cac38d4707450a6e14d82fb003e0134024804b08e6160c1a6834f17d111ce17d804f00920f7e940847285870f7c48f429b85360b0a239c88112250bee00f82a780ca018c0ce401f8936007c02780490d360fa422d401f8936013c0259749054e007c17d84731226247c259849b009e08ac49983932e262e42153c2fb1a8e126cb8e401f854e018c65e849b2a720194034853d241e124400f96a6854f126ca9c8913054e53b404593230f7d0a9e24d82a72c3e12fe02780491101126e15380490a52126cb2f8555097e013c1158913123e60dc49944bf8a8e0bec23989130967250c61284a1864a23c224dc2fb08e6013c000822b0a8e24cc38e868b269223c217dd5ef00ca018c03380692b0d0a9e15391ab09360a9c14a82fb2461126e9de82a7854e57bc239806500c6019c034849b0622561c499890505861c7447f8ba10e0e0a3c195863689370194031801d00ce01a40938dd3114511e6b89876c88e711cc4a5832723ea1bbc19a923088e70b0c0c7894a85870b0caf7890511ee23fc4a1806500c6019c034879b2b0d0b0e19d82c2889714fc05044178d0a330a17bc54b30860bda1f5c65f2fe50e8e027804b21de3e9486e42d589421daa030c59700c60fac16a875d139601821a2c34507450b5603280690b0a0b521f5c06300d23814c1696031396127a1efc04f0096254a1e2c55b09c10ede2ab84e08747350c3c3864885ab626428f42c3809a012445942a7809e013434b85e085370a5491842918d0e5fa2111d11d02e205bc1f485610d3619cc2dd86b112e2088c1cf81cd196e0dd2135c4af12e508d66678b4881ff4e748e382010d425bd49e9883501fe12cc2878b64844f0c940c241b78e1a5afa0c1c6990c5505fe1f4965f0d3619b493a415d8b0607a20acc6a9254d05460fa81f90d69053e37b86ca828f19d432a408b89b200dc0458927166219840a38ad7052a053c59983431b92158c2b28a7316362bf44b98ac116524c4c4688889226e2cac6d58a7b1551053e59880370a8e022c0a78b2b02a247fa0a7c08b166200dc2a3814f163661040a8c8db0f0a01b4560414f828e2b5c01b8dab1552022c5988295095e2b04000897314f62ca20a3c08b1662198401b8547124e0c7458687050eae2344464888f21fe051c599868501462864c2091ff15520cac58d80ab1655051e598808b161a1d5c46787f5063a372401b8563177e051c5958ac1051e0abcc5b82cf17ce2ca40dd8a8e828f00dc045856316361d5c4679715051e2b0201bc03715521364598814715ae0c74045866101462ccc19e814715ae1364598831d0116198401b8aa901461de4599403789b22cc40a38ad7011619843a28927151e084c19f8b330d0a00dc1958ac1051e1c1c88c815f11a2233c464816b111e053c59585a10e3a57f445783d91831053e2a181e10156264c88d9658828f051ca668b32828f13645988a8f064a022c6e38b2f028e2aa4560806d029e234462d8aea829f022c1388211064a1c1c0369657046a234459481b3111e1c4433d935b0dd1051e6e38b2f011613645988a8f124e087c19b8ac100da2344464924b21fe053c0a38afd23522c6c1f18d6902e212bc09b8b0d02a21a8c59589d916521c44b6b897305362e6a0a8cac1151e16ecb42867b035663bc5944147843e022c35483df0b7619ec59489d9028d053e04584d916622b0403688d110622a3c57580a923462bf435486ab0a8a3a620a3c26d1655022e6e48b2d0116590c594408b951e022c0c7814711a2233c92588470fea2c340c78b310e062b040dd939b024262ecc5b85e3059e1b9cb808742828f4a3459840ffa3a60faa055d20503c2189c35181dd04420e8c69b8d0f02764ec2045c31f15810036abe800f2295000e0068feb01163e3c0559083028e000c0a78f4b02ba281c0d292c31ce603ac83f8edb077e0544837835320ce59340938fbb005203fc517812f19d2109c44187b3211258cc1358d2482a300347f58003029e3d2c0d28a071ce605fcb158fba829f053c8378151030e) (ReplayFast.packedGroup 6 0x2632170c55b2ff50a6e552826d16210a2e5fe82c484fb063c579425996262b1c59b8121146e2a520f1cf83030e3a6a0aac51902a9070e2c6805280ff05c403f4149851e13cc25485a10e422142088c96b21dd03fe57b8ab915e62b3c3cd8aa081e7014c2ce407d8702340a039c0390d2e0eac03a82f480731a5c24b803880cf344c1e2990080c312bc2aa91750a76162c39b403f874a03fa007c90f31810036af4888505c60cd414a800d001e00fc1b081fd086e1d0c94c961900d21b1c4b981e1138900fe07c8157008209e41e985910291003e006888505c60cd4887835b2c3207f41d0400d85c60cd4039800f033603dc1ad800d05c60cd4039800f01ee22140cd81ab2bd2453c07880eb01a603cc0ab818f0e460a543a1929912e66474696920d0baa019c01f830f00c219642a284550fda15a41bb84c900fa070c028811083872d2459b8ac71ad62a52088c0f116ae03dc0698723022211bc0018cd30832212492c84ff10bd04465ab8cd310925bac20c407d81e24c5a01fd14f16ae11cc4cd8d5321ca28a401f4067891e0822007c0f32bd201cc0ab888505c61c8c14a914f0356003c88691f903ae0d54aee8a09194e01245ab806709924a441d787431b7625cc69689b902ba156c96e899b1aa601f4263803e80fb3d1c832885f210100fe84b8f8114ee2002007c88505c657a4079807302ae0cd414a8bfd06b600fc03e820104f2003c653851b061e163432c84de807f03ccaf4807302ae22141718335052a044418798bd0ca6078c1db803f04f104465048ca700ce4a443a1873f12e634b4a4440f385c60cd4af48073052a03cc65382e12bba2214b2181c305f6055c50491d5051203ac0d389310bc627f40888529091e27c4c76411181d624c439b80d3229e4a44356872329fa259c299856109c604441178259011609f4513845f174909f655c8a8715da229c573425984b22f345e48bb7114e2d5212cc99b144e09f43f787ff04b22d6c4fc8a9084b302a444e8e3512ca39da117c37f15c9044674290b9121208bc7738475216903ce187830906aa344a039d5e9110a0b8c19a835d06c207f4039825904f2003c0798d03051236cc115811081e7096419a82e306ba09e400780732bd2453c442836103fa0a2c03380f3275a1db2145c33505c60d7412c8279001e22141b081fd2bd2452c145956f23f1096603982e3066a0d74af48259001e175c09e425985c60cd41b0888500e60a6caf4835d03fa063c14a929912e634b421189b9051647e412c81db257a11cc20e867f009a1bda239c529091d108e14a82e3253225cc442833506c201cc14d8d2d2bd2453c0c780f30eda002c94c93ad09ca14a4c78808a85370a2414d4073910a0b8c19a836106ba57a40c7807b00e6056c09c928b0e86002c38884732bde149436183030846186c045447383fa0a2c0f08628886f056c15443a184f20b8c1e9806506b9041609081048447189cb3583a102a105e64758178842f085c0af401b8036088a0aec01b02b902ae00d80aa83d3006c0f44417803610da1d4c01b0751051e00d8146868f006c1a340fd803603f2170c01b05c1073600d81cc83a3006c0e8410b8036042a0c0c01b03010bd600d82f48363006c0d840538036014a053c01b014d0a3600d828c8137006c04d43df8036150a198c01b06610f1600d87f2876f006c30943ab803625821d1c01b0c310e0600d882c868b006c4e842fb8036279a161c01b1bf90aa600d8a12854f006c4cf429f8036371214dc01b1b7d08fe00d865a8413006c6b441cf803635820d3c01b0da5056600d877e82a7006c1c041518036343a08cc01b1a0102be00d895880af006c02b40a38036313a04ac01b187901fe00d8b9a80d3006c53c406780362992032c01b14b9018e00d888c80c3006c52b404f8036294a026c01b1479012e00d8a34805b006c0164049803601fa00fc6fb0cc24604467887d11a2223c44485a10d0617ac4fb97590e3246ccb76801d02a21acc0a983d92c7222443e8823f034e073a00ec6830bd61484a6a86b280370124027801d0036114c489801b003a12fa00dc04b00ca018c026819d003a006c00f892d0a521504b8980af0ed9007e026808b0d3e24cc1a2801f1225012e026808b009e01244a580610d3e24cc00f89e51225007e025891f003e24ec00e804f0f9d0186025804d0116247c00f893b00ca018c03380692b0e12843f0404d803a01342bf8061076e244a030c01d12f50136026852900960b0a026c06500c6019c034804d0ab2561a026c04d122600741db404d8096247c00f893b0a8e013c026806112860a7c46f88dd111221f4bea89331232390c2f185de80c3012c48f801f1276151c48c80612c06252c154984080c35c4c025891f003e24ec00e8063003602bc48584610412160c5c6404b80c2244c025801d009e01242aa888080c3012c00e83c48097022c00f893b2e260a9c00e89d512fe5c7449680050ac214a4489846514e1007600f804b003a018c03484a30ac2025400f804b094a00741d5893b000a574a025c01d012a0bec02580610b160eaa025c01d012a007c031804f009601a42c2855b13124c7424f401d8232025414d801d0036028c9018172814704640518095003e018c03496e9093e0f8c33e844a8233028c29f80948147007c0318069123e24ec03280670146))))) (q (q (q (ReplayFast.packedGroup 6 0x5d3c25e90af081611bc150408780f63b9403190ab00b63e540718f61084e021c05f848b2145039601993b501af1c8c00040bf884e01ec77280632156016c7ca80e31ec2040421e8bef097242bc3d987a32b2262cc740408780ca018c85584f700b901ee032856b00c642ac03d90b10ada429404383af076a0a94258408780c642ac032807b216215b485280ef0ade3fdc02d8bef1f2a038c7b08101028200cc0218087084e110485180d70faa428404e80be81af018c02d807b17de42ac7ca80e31ec2040441587b70971021e0718f612bca504c043409d879a027203dd0af0a523f34a33807b1d0102760f283f502c6012203dc0e302f63d82032c0e300b601940318bef00f6022c0ae8d5f2bba310a03dc0e3124207a4045406580c642ac02d8f9501c63d84080805d2a56035c04e805d00f620f403190ab00b63e540718f6102025d3c8578857310e029c0ae858f2162429407280651dc9039603190ab01c63d8402d8f9509a25764b0d90a280cb516403240d780ba018c855805b1f2a038c7b08101028200cc02180bf8f021eb425c409d80ba016c7ca80e31ec20404019908d1aaa018c855805b1f2a038c7b0814107ea5d3c01e850480bb018c855805b1f2a038c7b08101028201741df83bb078610dc85290a1216602c41e2908d02621ed43d788030f5202749438d8f0a020b6204ec1fb081a102c621407b80b63e5407194091ec1019685981f706ae41ba031c07b00ba018c0328ff701ae15ac02d8f9501c63d840a080b10c1e248417f90a502ba42c40cb87c10f8a1e7441f853d279661ec7728003085a02fc139847680f7018c0328ff701ae15ac02d8f9501c63d840a08033008602c4852807b0f221f0c0e2407b87660ee485190a106d60194071860f2af62482032c47900c7053402d8f9501c63d84031807700f60f3c1e483d7214642bcaa590b32142429402d8f9501c63d840a080330f6620a4ac590b100ca1cec00481f7211a41bc1ab852905fd019607295631fed018e0a690a500b63e540718f61020205040ba81650666148c264872302621ed43d9880300c64234032809d20aa108c00181f505b9018e02d8f9501c63d840a080330086018c39c80032166039c1e087ba80cb016c7ca80e31ec205040198043211a4a1c032800301ce07d48f695c10782428436c90b282eb05d47e68ff701c6183c49085292162113c04541759fee038c0ba8f60829b038cc9680b0820f163c96140e3999600de071824b006d038e9f28c4b215e62cc85780a7255a022a01bcff7216200dc2b793e5215500de9f28417006d016e02d810681af039406b90a480b7038c02d956f08e504fe06e84551d01038e02d8ff7040a42c40718571214a453c05840e3811605347b0820500b6038c2cd84dd027e368ca33845308e90536071820500b64f942cd40e380b6081420b858b215d035e06e80d701c63a046548ee4820f016c0838205082d04fe8a7805b016204fc083805b040a42c4852859b08521374851413f820e109c02d82052162105cb45813f00524294ac68429214504fe8a7805b0161041e8a7805b1fee0814858808b0ae202c485240e381c6037406b906f1d023b949e59537080e104c129405b9366067c85282052162041c855856d006e067c8528205216204fc772842d020e164c0cd805a827f3d84a3382bb010f314c7e6405b820e42ac7b0814d0066067c85283bf040a42c42b680870992055c0288ee501b60dd4740813f00b60d5c215908d0c8e0ae4ba78bf11b7a07e40f583f12166415430e95a0857315dc1fa93611f99016e84d90ab1ec2053401983bf0ada000c1ad8247017e016c3d090b310b60b0cba78504827f041c8558f61029a00cc0cf90a5077e0814858856d010e132415c834f211a000c0fa87932b9a5a4cba7977d07e204fcad34375833e429477280db00a2041c8558f61077e0814858856d010e055c0a68033099256443d0885b0f2214140f28121009260cc55d42bba9f6443c96d42a58882428a0cfc20306e9021e23f820308fe15ac08390ab2b123d840a6803329c2044c0108ca71f9a081485890a5077e125c0288ee5010e036c21680bb18061e841f887912b420a9474082b90d5e0aec84d819f20a9125eac48f61194e3f34a338c5288ff041c855820521620dd4852856d006d0dd60ab92c280f35d3c03c83cd0816206424e959d06e9041e08384798b1a42ba083d14f1ec2041c26e8157040a282496180eb08a6220423acabb02422be2083d4e1194e3f340838f611aae314a152d08d03d607c482a81ab206d0816102824b8a5242ba102c2a5229e3d847e68d5f18a603c4502419f849627743d087d303ce40dca7582050b72067c85981ed28d90fd684681f107ea40da152d14f054a0bfa239d14f05fd11be8ac854488bf040c02180e52b5d115606b94671dc9113e2b890af2c3e42921fad08d03d607e482a83f5216510de1da83bb21460dac85042038b1e42ba032c20300c9108e0fe806484af095cb1343d3a29e4f9427343ab853216da065c8d111be032c8f443a182ba57c21bfc663089e4c42184c4af14010bee25788348447088411142f58b1e029a08fc11f09fe130a158d3e51996002a09ed4332ce208cc8e996c92d9e171c09e41bb8cbe1d3c46787f511a21f8c925828f0376084c6da8a110bea623c15885f70bf2) (ReplayFast.packedGroup 6 0x42c3b6852b0a5a026402a861a81331afc10285dc80ab02fc142867528ae5a5c14480cf050e08fc2e380990bba051c1f0822f12460154440410d806e010c08696291b45043601b804311461d04b4f4109825204ac086911b0fad00de01b8285008602fc0cf93e5014e022c30d961919de04242a08156806f010c05f819f0076042401b8131069208220abc043017e067c2128a2b1896247450783511a4d042602194ff014e022c8b68043017e067ca7f861b0d8a1afc084815706ba081e296814e82af010c05f819f0c361b1435f8157060a1b2a102c20b0d95067e0ae800082af186c3df852d0bb90246c728b4a810b05346658ae72eaa0244665814d010a055c2c8819f040a107455c4205a7ae567c33e8bdc833f4c2c62c8489186d055e0ab85932ec24c2cc0697348123055c0c78ac919f6621c8764085831e00040ae8589029a0244aee8085157102460c7800102ba332c5ea93d72b3e19f4048844a80ef4c74376819f0cfa4c2c89884932bc2069403b8388840715ac27e8cfb21dd07ee053859c83e7029c212808a83d7014c2cc41e98df6237446d887d0f0a31d44bb41c5870228c20d7c45d08620e3caea40b384e609d48f64061878e1884368400b850a02fc144800b03a22a645598b4d164a084434a80612c5202ccc2c853d314a5a6c1b74061856e2cec58b8af52e5e19141bd80a91a41002e021800b30b62c5c5a8867302fe2c1ca548b430b421cc455984ef00c202fc0e88a99164a08442a78c8910aa214c44488b911ba462c57a97c90396628c19583cf2d010186339817f160e52a45a184ef0da2178c030850f05022c92030d8550da206bc339817f0e62068c1d1851f00c252d497a8886834706640cd804307461b4203bc67d00ee12340568025034617ea0d2d6b707c65ad20d1d30b056a05ea0cfc67d23d5055e0a68ae7195a055cb9e814d15ce19f43ae86ed22625a340a68ae70cfa1d743769131011a055c6ad980d000215540bd88b50159055e0a68ae71ab6603433e875d0dda44c40ab95dd010905ee2ce8dc900021efa0a6c3f1013e06440a6809f032205ecb9e417db1e21674045417b813e06440bad529193d0536b39825e81ef59cc05994bb1169027e07b9013029a027c64341578b1200020a6d01301ee02a4b268a8b2eaa2a0a07bc3f1082a404a03ac07700ea03e407b893682870b8c0c7833b0652039a0a0ccff219a0ec486c413f801a063c098c3290101033e067869b0b95048e82c9073048a3ba208fc70d023d01fe37e9110809b013403f409b8dea026a080c58b05e9039e1ad804306b903963a2863281c70c540f940bf817e0d2400680d5831e020205fc2e3013b010c03cc35d001a0e5a032c6770835010e07b8065034a64ac9ae91d501aa0d540218357069e577c9e2922d01c6456496391f5013a02fcb4f887100f208cc4aa8187120e3e12071c35701aa0d3c1aa93c51406010a070cacd01b72adc1968a9c81ab055c0329388817f0d548ac818f2c7502c656f818f15c101a615380690b2502761aa91f5088501ee2b980b080cb019404e807a81633f440be8f66813b01941aa969f234a0202032c06506ae0d3c14a828b06aa448c326834f052a06641ab828700e65e34162407b80f60d5401e853f1405021e8f0808080f701ec1aa97a10103280c01e407b80ca0d541ab834f00f602043b086ef051502061a7835500ca14fc03dc1990256612402185731d0e061c7b3406580ca14fc0cc835500ca04ac8d293d7188501e65bb8ac880cb0d54032910f140501961aa803c80c71c5c1968c112eb501760a1845e80b70584b28405987ae095201ec03d008604fc7fb4043807a010c77280d51d02036c85298b3215d010ea33803d1d02037c83780e1214a018c85580e300b63e547b0804317de080c1ab908d00b205048ea86eb096210ec1a78a1d2c2e111ca6984eb0cda238c5938b210cfa257c5f08b24808711142c491d5096100f6032806300ba4ab4021908d0ad60d5c00190ab007a13c403d8ee500b63e540718f61020237ec1a68e8121360204123981b0971010e0718063007a5d3c03290ab09e2017485283bf00b63e547b0810100660b3c1fa8d54807b018c855806500ba42941df805b1f2a038c7b081010282010c01e84f900f2048c04e908d010e263204ec06500c60174956856b01c63d8485590a50ada42c48578dfb18a614a47e6408781c60b3c0f592870356415203cc05b1f2a038c7b089d30f4d00f602d8f9501c63d840a08063215601942b5805d214a0efc2b690b100021c8c01e850680bb01ec77280650ad6018c855805b1f2a038c7b081010282021c04e90a3016242c45f7856f09723fdc85787b30f6e03e403c81a310c20dc4740805d0a0e349416896ab211902c607180b100ca15ac04380bf013a428c1e380632156016c7ca80e31ec204040a0804301f208c424e83f101ca132427b931f074e0eb422490a106ca1a5c24189db06fa012441081630f56423409181f9250e081c85940e580ca15ac04e90a3046203e405f80632156016c7ca80e31ec20504021805d01ca5aac84681f503f241bc36390b2813b021c03d8ee500ca15ac03190ab00b63e540718f610282010c1da84cf09a242c405f80e501ce03e404e90a116be0fc422c881b10b20004391850681cf038c05840bf88ba018c85580e31ec2)) (q (ReplayFast.packedGroup 6 0x2bc45638b3722b62a5202ac099310e063c33a800b007a015406190cd06f6125418a8ab8815b063c00095d280fb001c34286ad0132621c26c818f000202b4264854b00fa14645fb947a815b0264003988709b2063c1288001015a02f406486652ba62a1a064c0991a0a230444482bf071e26fc22e80070ece063cae980ff05ca2b9205ec18f0002001c3b395d301fe2b940d48ae8815b026400384d9024a0af42a391590cc611ac38b9887182620344df8b1d15fe0bec59a407d8e2e152cb5d8843109643fc42788c30ed60bdc8a392290d024cb203bc0050a31009e19a80e6800f001c03b853f0299001e26c807707e2063c2b580bd001600040a680073166185401393d70c35009eabe8519283a12bc03e400780ee02f40a680c90eb2063c2b58001001619d405688a1004e0d2c067807707e2228408591d5070a4d7433a969708725caca2b81ab035a001c39b853b095e264a003c0f9000e0fa497740278ad6000408583f1019e5a5c013945718e1033e07a889a819302f400586750ad602b44508099031e4564061803d01924d7416f83628193072444d9817310e08b45bc40c3a6be15e467d829f02ce0d8a05ec0bd015a2a6a05ec0bd00ee02640a680ad1142030c3ac8b1908d602a41f88acd024219443e540c3a2b200f418c8c7325a6317205ecb4b015b01dc05e814c80ef02b403b40bd87420c32058c315007901de57b88a100ed02b6c0a830c81470a3c2fa821306265e7a04fc54b1645026604c89c900ef063c33e980d259e15043768713226200040d295dd00ed026608d818f15920c7c04c874b01620c9c01e4099823609f4338818f0152053404c8b1515920a3c18c821305d6048438687f7036614fc8ca972b00020f440858384813309f40c78ac9162a456c59c409785c6039a020c26313e60104498408f97f614ea03ec4110a75015609f8001301a372400595ef00fa19d459e8ad9161e2bb459c8ac32fb6099438b882715fe2aac34d83e90c2a0cec02a86db0c5a2a4422e804b011e02a43e5407d8cea0644af7813f00163724000980d167a2b645878aed16722b0c4068717104e2bfc555861520325f2c1ea807c811b010c0014087863e4e92040c43b01de193c067407b94fe3b341218ed68047058c0114067a96a155c0334075919e2374997406787d214f433d94f5256e522c4ba847d0842598404681170706176c0a995cb043a551a032c843108e43fc467932e809b03640fa804c80ab0884133826104d1013e14b8924809b091c959404585fa2e72011c0552bba04fc01180552c9a0d4c02240238046010c033834d06a60b8c88b813106a6456433a91e100ea5aaa011c2e300aa59341a98023008b00040ae8c428047008c1a980870046066c027804500aa59341a9834d00ca448cb10803d04fe310c08388808047013c02a964d06a60d3402196ab23aa4b0c01183072246196401e8081175a456489c95d30a560e34026402380460252027c04f01f20154b268353008601ec04b80d5004700f40118a02812f01ec1a9809590e200f203dc07b00aa59341a9809505d600f400881e2812b0d4c02780f900aa593402182e3007a020601d8023a2b218c4011407b809e066c1718000809f0b7c02a8043009228cc1e3964d06a6013c0118bad22b2072412c404580aa0d4ca7d80eb2bca067488780450a564b2c098405580aa03c41a9834d0616020402a8dfb06a601548d293d680cb2114ab1913880ab0d4c01e8353277a0b8c021805514064564bd0867523ea041c03a86ed0e6e61f40ce4055aa0e0d4c9de82df032201549618107014601ea02ac2df06a64ef45019159039221c41718055008606443358631041a06748d2806500f7027c64840658b06114c001883311022a2202ac353277a0b8c16f834d008603ac0ce804f00aa280c8ac91a502560194bc0822128ca01ec04a869d0f1501ee021819110e218943358c4d020e027c536406594060d1430a8871027a18943354055869a03ac0ce8055009e0d4c9de804301924f540108097024e0194be98a0280cb0b7c1a293bd05c601ec8ac88710cd6083431286a10aae114202ad15d0abe4f52027c35300790116af28093223e045c0b94037968e2e1456440239856061c60f400b80aa4f94011800b00865cf2011c2892d3e02b41f2800b2c5214dc144969f015a0f9433b80370692002c14380550042008c0128351050a02fc00085852ac2106c61b94a92cfd00de02a800b050e010c0228161009e0aa41e783d70c9600dc032969e806f0154021800b006e011202ac00b050e02fc02180550002167436284912c6e1afc04a809900860114456835102d2043c298814e8133010c05f80550002002c2ce84912c6e05d202ac00b017e010c2cb87bf1b9100dea7f8ba680170a14094852d021a00dc0218da300161b1435f86f70131002e1428043017e067c8f28055025214b4b13800b011600dc0868da30c3e0d248c980bd06a2030c028880f1496186c633806f09de23cc72c8ec11e4e10b4ac8814b160a2c2454487a10ed219bc4b48282817b589c5a8989b0a9a0c0c58385dd0179002e02180a701fa0404b2f800b160d04a6086803700861db2086c055008602fc0cf98b32c525a7c29e948508f6022a02ac0550a825a7a02ac5410a7e022c0868759064e0d441a48675006e010c05f819f050a) (q (ReplayFast.packedGroup 6 0x1060358afb0aaa002c57c81292bde2c2409f84af010a2aec08080fd064600f4024819903360d2c058804080d704a4af78b0915f201ac57284912f82002c024406b827e2c1457c81292622233c423805f88ea5aea026c12926e22a22024caa311ae2b4419a829508ea05d406098f8801f1a1403587170a1a143c28584ef09925d5c330800f0656036c46888cf106220dc447887d0e561cbc2f185ff0c0217ac16782d3038e0084bfe81870092034ca5a83fd038a0cb448191b1159e017c1ed846107f223148ed882b009a03a421941c587fa23d45518aa100be1e041ed89a308c220ac3ce83ff01d2277421941ad808605f20d4caa704da2c7a0d3c343315d069636b9366803b1c6400e419fb092022a0cec889111e5bc48d981cb04de01c20c7d43330722b220c1c037168d05661718279245a07fc163829d04020b02057c225015e056407b40c183064bd4187403f884e232487f88d1111e222492584c90d0a19848f4919b0a8e0bec56d85e52906225c45296670d6a1f5412187d903cd00a62a68c248033143c286850b09de048c58c8b4f005200fca5a855515ee2b3409b82b30646048436f8bd71ef2178c0d38018807f44842868b4f0ab600fc5a2812309de1634bac80fd169500a62c5858529da45d42c88771018100860148021027628c20c3c39903b2518c2ef4183843e4cfa0bdcae715f2476c5894007800e4a92098c007026100ee003803a82eb001c1584173800e08d20b4c007197d00d6003803482cf001c4944163800e280a035c00700d505860038cce82af001c0f74153800e0d620a6c007315905260039484828f001c4a4413d800e2512095c007164904a60038b06824f001c5a64125800e2c5a091c00716a1046e0038ae0822f001c5a14115800e2d22087c007065104360038aca8213001c2a24107800e2bd207fc007153103e60038b3a81ef001c38a40f5800e31ea078c1f70c0903be0758661290e233c42380ef001a2a9c5528a9d0b8a2ac2077c0070fea211c3a38a9f103e2a9c5528a9d0e3e12a409082af051e0a4c2e28d8b059e5c542778ab115562f9c55640eb800e2aca06cc797030503560038b490e8a2c4c56e928f0aba52f4af88b0316422cfc2a38149158d0216003920f2cc2033c03497c50e2a060424c850f0745001e0428006817f15bc6cf40ad82b61ae2030c0e7017e0b9c174822b0c1a0d7c3688061015902863a390ff26a61e5204cc70129664e6a034c5990b261cdc325816500d10216050853f010a14fc0a68099031e2b9c62b94bb15d213cc06a88ad27ca093206ac0f72c6e05ea050c9c90a7e19f41f180a1296a356c4de81a52d1a4af4aee88b503f5033ea5d8555017a195a065c5e30bd650cc56240c980ae25e429940378192000401b95f101922cbc04c8b4d169e032c44786850cc20354558833b152e0c943f0851d16461c7406740d5952e2d3c0648099165e2d34192822704e21f8401e845d00062c8c00280430c3500de01b95f1169d00de0648b2f013e634c4c18b41095e03243568099169a198456481370e0e0c8c036874d007a23441958005111213941c7839d2016225c0e585e302624474890823b053a2c542a283510702120401b40cf81562d02064cac9013204c45a69849169e01b446490ff0192155c2aa84da81932d3403688d30f7a233c4238323019252d409b8af3162a04847c081011ef2101488e816b031206340c883f70ee6029a064c06d11a61ef4c248b4f06461c1c330868516460b349948b15065612a40908209052605ac27781890322105a062c3e70059030e2ab833b2242447498a81012d6e0c0496d8093018a071205ec6f5052e045408c40b181d657945ef40ad81f20122051c0d904f502561478701115d01f68ae8a9e80ef1a24c37405580f6048a003c007064e0cd402a802301cd015600393c1064e063c00095d3066a59cc5cb8da2800f01f402a818f0002042c00386ad01321364c0680770f7e186c3ac875b136262cc711812b0eda07cc3c788a928ae5a5c24a8095157a2a2c0518b0e812b621c6cf982680fb01540c780010216001c356809909b2010c9ae91d5000660349eb961700ee0e1466580850eb21d6c03e98871aee106431794572ced01f65458ae708d602a47494007815a1364003807d0a9615340c780550002042c04a8b8b0eb21d6c058822f15f60c24b4b40b1800e1d9c03e84d90a9a02b4058800b031e00045c58c69223a185428c896b02121062058c091223a2c0a056c00709b201f42a6805501325adca2b80950eb21d6c2a09697045e02c40568b1281630154295875b0eb21a6c1d58206812b001c26c807d0a9a063c0008767012a19d4c06930b23be0fa4117409581224484581407d812a063c00084d900fa54a4058980d017902c6058980d2ce502c604c818f016101f604a818f0002026426c8b8b00fa02f604c80070e2e2b9c5898abd151602a433a88271d362a94b1b8730812b015426c8007012a15342a58add15a22b5433a869b2242447410387590bd102560c780010132136404a980d2ce654a456980b18406187a04ac18f09b202640008ad300fb621c10190ef27ca08da02ac05515a602c455e405580fa01548fa8094815b1c5c5788ac715ba2cdc54a8dcb0be20a3c18985e3167e5034a198aae80ab02b4389807d031e0004085838b00aa) (ReplayFast.packedGroup 6 0x5382042d34b06f661b45464073963a2a445878e431f8202a44a3406980d216ac07b825d026101a601c807300d22c3a039c03900b64c4446987bd0aaa12bc03480f7019e097414680fd15b205ac1328191063a0622034c5550016021408081a301f900e602d808d00d200e4086812500e603e42578555000a04dc0908f811f060404a548f79085a10a47558f75282602c48bc89a50f1d01ce257855507e216ac1bd80f7125e0a34a94842e80d30fc4b2f817f0546519c33981252b3a03fc4f680f8807304ac02481230e8e00141ed86912352237c03480390ce603fc07c91510b3e03ac51c826d023500e603486970256012409180052352237443e88df106e236c34883db000e1c5c3a3803900e603e42cf86690dfa225410785bb07da0e9c04c86c90d9e178c076872b110213bc29381ac8133012409186910e8e167c8d488db07b619a444a88dd10fa237c41b924b027a051c22e8431086a0e44aea86fd0e2e1ab42f186c70e5a1cac2d8800303ea13ec1148241014501ce02481230d2252a430481ae80d304ac0248123000a46a446e8853000e01ca02dc08d00b6012409181070cee1244a5a98a302fe04ac1bb8005000e46a446e885300d203e4a548073824a309c08b40698092048c8d488df1112492c37e98ab022e1a5ca7285e32dc603fa02dc08d00b601a433b817f09225c8ca098005296a628c98f88810a8e036459381bd163212a4005980b2f7a1a5c2f1868d168901a602d985b15ed016e02d848702fe0a8c32e86770ce62b9c1c7947715da2344467888910fa627457783a515d2390c2f1800b0da1016e37d800500b601cc0348751184a2b9c0ae810111a6153c3de8ae9095e2ae407e800b0242064439b8a4d031101a602d80050132232487f92fb2352151c5749661241e021403481d10301026602d86fb00e64bac5434073864a2a1a02dc0050d221c5c24886772e46504ca5a98a3263e22042a3876b11be222492583770a7a016c04c86910e2e124444085470ed6237443e884700e627ec58f9799163901ce248867700e662140cc85e3080605f204cc6fb16162c3c33398ab0b5e625c588405b800a1a4438b84910cee5c8ca0994b531464c7c44085470ed6236c3c293bf0cee1244c5194b50a7a0c440d180f300b62482046c6ad024e250449e809915e619dc06c8491296a5c8cc51817f169e02345919413263e001426d854f11be237446d888910a61e149468b3929522d0458a88b1231632241c981ed078613d4779860721a90266c2d8b4f024e2a5c56498b500162344464883121fe026439b86d10bc636d459c8673034603f493a920f09b5026622e8487227a0012046c127064a2a5a035cab715b236d4542405f867a0b8c0ac83608093017c447915d01d6012408a808d00920454c24808b23120014232806b067a017c447883722ba03ac34485e302ae5cc4a25838f0a8e10c431a81730521023637480fe80d70cf4c24808b00be223c024811505c648340739189022e385c002922d08ca1c441f580f880bf067c024811500be119404c405f80d6202c046811b00be04ac2a48099a312001202fd15d01d6043418a9789067a017a046c06b0a8e5332035c8730aea04942788a5102550136b7b811680931ab40a640418cc222dc4d140058252012455d8a89064201ac020808b15f2013404c8b0913422becc3088d10fc609740698b0104da2a8c3f5822704e22bfc22e8711007a0004002808d0c35034e0248a8915760a540358041011604a457c804d01322c244d08afb30c2233c43e88d1249634144ec8b0504d62bfa04cc04100920ce4006806580021de2026c13f15f2010404c8b03160a022cc43854701a60194584804d119e211c38b80db2452178c035872f059e012455d8295066a097416280f7035619ccb798104809b01ac02640db80d622ec3c2804c81a7473c0244099960a2c0c024809929c62c2204cc041310e022c0948b0300d624444868717266a21bc03a845d03d221f48ff876b12ee2c0434983f115460a143dc822e80cb2c0c035804101162444486812915f62be42788099161215a443b871f13ea21b403a857510fa0194582851912ee43ac1f8810880cb2bec57c84a90082022c278809916121c7c43b806b025201d442984d3071e0194acc8377249a08ac57f8d1b16010266a71804880d704a43828af880932be4035915d1612012409f8b0480930104045812915a21d14c43871700922c0c04c8b010b421a2cbf88aff0ce6034c2f1985708ba21bc544854710ee19bc1099751095e234455d88912cfa057a069c71702520104c43882517ad0266a19971f15762a242f1809915fd01260209887025219846798049050501ae0948ad1154601ac58487e7151101ae0358af90082022c09495ef1606618446788470e0a2bec23a93d880d704a457c95ef160661844649141067a2b445518abb062e5e2402fc16b0ef501262f194331601010657c805f02520104581866128ee232487f8049026e2aec1918475007a52d457284c911a21f8c2b58f830aa2219c40a810f05d60cd47b38a892f6a0cba02fc12900822c0c3309477119243fc02495f116122bec02f8ad1021604a457d84a90cc21c7c46b8aa32cb22c042d082db1575017e094804116061984a3b88cf108e003402f8b048093010458185470ab21554584984115f5)))) (q (q (ReplayFast.packedGroup 6 0x1360958085027e049c38b940d01d6049443e813f024e02143a386ff0952390c9c5804c80e71ab403b402b8d5a00aa008c073002101a60348010807300e4008405380a6004206dc6ad02f5018603080108103020400840d98346004206bcbed0021006e00d801081ab2f6400840d3a3c60042005c00b0021033ec2b8010819b261400840c79a160042062c6cd002102fe2318010817b1ab40ab40b1819a0042056d25700210296af7801081475c7c008409d8c56004204dc611002102663048010812f1a6c00840938d2e0042048c6730021023e368801080ef0044047807701d6003404894f713062a946798aac8123003437d86850a8e12bca5a948711a2233c418888910fa1ff45508aad05c22a048d18004801b003401b408f80ee03bc0084077956a01960328343004501960d3833900c901d63448a1e802716fc009406f80a6060a02cc66300ed014637e82ac809f1b540dd401180222c4a021c6910a39008603a8745014222bc46481a48023004408a8705004262fc54a402180a22d2c008811511924504021871f0e3a1c5c5908b3f168e0b8c563821b155e0cec313943303c21a8c02780210796335c11081ce8087232487f88cf10a601445a580590022336c557804323fe1dac59f97bb0c4e260c1c791471641010e0288b4b00b200442b581150e0a151c048854d095e0014563911b062e0a3c0b583dd1529004656e8051169624d449c80590022045454a8ac70cde446419088d1119e2324469924b0fc6211c87f878923fe2cfc1368aaf0d260844b87876b31162d1c36f8885023e06ac0218b371ad60de49cd80f125450146563806f164201445a3811506461c143a88079919e211c2e2406f867a5db408a87052ede1dec2b18aaf02d64bd4563806f00220c5cb24978880df2b1c02c856b022a04dc19181211eba3d947538027048e3d22031c53d00ce05e202fc4a90e36171442580e4804b596431381e12cde1a8c012405981160164563811515ba0c7402f8705168e03549c888c921fe233c3fa88471696018c557833b024217141578b21059e12bc2aa810b018604dc010804f005a001426b808f0232024c0808eab085a3de202fc11515ba0c74563828f0242017c59080511696454c0a184b480bf0b8c08a850d0aaa34ac20b82792c0204e40c8819b0796038c1db816b11550166006808b034e2d2c17581150e0a2d1c38b8ac7064604849b488cf11a621f43de9795052a0cd454a866f00b208f4b3591f9167e05ac3a6808703120cbc052840080b30454337832305d62abc008970e80a30cf401140438e22182cb1a96910c8e1762015d10f068244740b7817107d21ac43549121095e016467281db005a07341cf840f28e1009698f802500561bbcb3b864d2d09008e021973f315e008c17180e7004e0d82021c0432e7e115c906805e808762bc013809680672a7c571869300660b8c03c403595c62b3454d870700b500ce5428adf0a6a046a013c00b004d00c646490ff11a2223c7f198430bc650cc5534027804e04fc0c1402781ae57c40058033006256240458043006a258c013911b291a1bb420480ad12d6186c80898b30131009e04580330062562402196292ade009c04c8386806b00cc01895890116010c80a80352c5255bc04c4035ab12010c11b40318692010c0198351059600c47c68fef202a05144b18427006a58a412b8e591d8256443d087b12a9604cc79384cd29fe404201ac09b058d00c6021808b006200d460a804306920d440458031006a0b2c0fe80330eda31f411b85cd28ce62ccc6a8962806b4f943df861b316607cc5158177141d00c61a88c4706920b2caef8043011600ccb14825700a231fc03781ab29fe1efc30d922d084a00d4018811112c615bc84a84271df2410c7d090cd288a07c43c083bd028224ac878406f8086022cb14809900de03ec1a483512bbe0b2c0198c090a320b1c4ef800d24460a6405e9177081e1b2a04cc425017e187a019c349006612bc1a880590a760f7c1f78a3080b300cc25783510692577c35d810e8067009c2578043027604e4019962901160164a7683e301320274ba5935f0552107c33d810f01ee096a04ec3e30086186c2478331081e336421f814e813303ec69e4059806604e409d834900b212bc084853280b3010c1f783ed0a5a00b43df98f303aa0aa2019c4af008614ec1f792bf1891009e1a883490139008e67e8131004e142c1d481e50086066c2c3858d0b2215ac011816509de0cd414a82c5058e016426e90f3000630744f790e5212e436c019814b1199009e013834b03360a541cd80270696008c9f2804305d6066c2c3858d0b2205945ea8ca70596016487986d1183a0042013c023004d023606380c4810b012409140738e46014a034c9790c9d016e18d83dc80a701a401c805b011a01cc002808500e60014034805b0072023498888c911a643fc3de80990146616c593869125f62afc8cc8547065604c4104816b2a52048419181891f02064402940a38e2e616c5934099a622233c37d87450e3613cc254951f01324d1cc2d8acc8133381c0e18e00810b2c2c37d951f30b62c62039c069011a00e437d805b07e2121cb2f817f0aae0a8ca33867303d6567496881911126233c469858d10fa1ef4039808516162a2c05483251d363a3474b818b099a05ac4d4911b0226) (q (ReplayFast.packedGroup 6 0x126001802701164dac46490ff23fe234444787e90fc60c8c38387450092198434287e11ea2005436e804d000a00f402a82270472218c13886e92cae08442388083037206d4301888b0f3a1f4405d852e80ab2a4c4c18a8c809b000c00a80370e0e0c8c7a886e1143219849b588c921fe47fc4698789119e1fd4468888f2f9a36b4232829109de0f0c2f1857b03ee45f40ca81930e22059c0268227151623bc40089aa809b000c19182eb05360cbc47a98b70982204a024c003004e022c9b588c921fe47fc468883100160124002887525f60cac09f800109b62d0454b82950412024c89f80c102de2bcc04e80af03be015455840498092000c013936b119243fc8ff803d0d261dac38b813f0006009c9b588c921fe47fc0008b2305f62d02024c003004e022c9b588c921fe47fc4678847131e00bc349829a807b2ab44c18aa6804f00ec013813f159100a60c28a82804f04c40458003277e233c43e88d1111200a4002872300021bec541866f004e2a743498369157e12bc41a8ac50ffa014401e4027866a000c337808b277e23444448029000a1c8c00086fb11f223f43a2910f0d5209b40138ac500e21a2c00f81cb06d25e2c55f803d80362b0a008c1a915a900260018745168a2c9c0db8b18800f02442e140038262000c042813f024e1c5c00480110ed6151c00380ff021a12bca5a81b12ce60f4c083816d0249000e09880ff027e012404281270e2e0024008876b0a8e001c086808b1b4a001418f803d004e00ac0b080028093001c042813f024e004412e808b1b4a001401cc01b01ed0046086804911ba21f446f924b000e021409f81270e2e1c0407f800b002200e404785550bc64e6c39580f909de03641a3403980220124005808b0072178c047403991ba21f4042813f024e1c5c9148124802304fc093804900220134024813f00b203ac07f800b0072046c19a829511c21e24003800100ba04dc045845d00ee0c3c32988ed0afa15ea03bccb72d1a301c03d405d8116012401c811b11ba21f446f8889000e04fc09380850a9a0014257805c809b00e408d813f024e021419a804911ba21f446f8889000e01340458001095e42fc2a6800500bb260c00d811700a203e2026c0490099016607f8039023609b408b804911be2224925813f024e0214063800b021a02c4b4481cb01f2229404885e30102033a024c03902360a5446e887d11be222409f812700920d0413681172de2072c16282cf2dda1c04086404991be223c0048007027e03ac07f81610cca1ba435b85e3017a4e74002846108ca041ca5a808a8073236c4038077000e04fc0b580490072013609f80528093016409f8127024a1bfc0b588dd0fea237c44788db000e021438b8147027a012431f80890c820bc410982ef04320bb425684ab0bfa1e0c3e6911d021a013400282af316e041c1ca81f9037d01660b588dd0c7a016400383db223a0012024c16b11be223c02e85a1022e01240038085027e049c38b911d021a00141ca85e32866209c075404982d6001c09f8107095e012202ec8df010a1d1c004816b11ba22443318059820e01360038085027e049c38b8747021a02542538049b0b200e600081488013001c04286930d221a2c075800523a6045a003c125010a001c34581170d2603aca1985e3009a05ac8fc811b0c7204ac09f81270e8e038c7194007809a04ac042813f024e1c5c0a3813d00b2001400391a911be23743f48837111e214c43e8039022e049425484d5261a3f0472180d52f06040c1c78391242204bc2f186a30bbe1ecc07581cb0166002405b8467118e093a01cc049010a04ac02c80052352237c444813f024e5f5401c404980b204ac09f8127011601242b4815501090166026812b010a04fc0938717027a0164083812509e601fc045854b005e0b54a3d88dd08d2214c43e91c11f82390c0fc805c80ff04ac09f8127024a13cc213804d02d6155cb7497e102021bb425b805300fe51742c683f308323df48718fa111f60474236878c80ff05acb7481010aae0f7c05393e5059223ec4544059824a016407c812b010a04fc093871700fe23743b5802f0a8e018c045407f827e049c27980850e2e21f4721807f298a178c08b80bf01aa151c04d40598256021409f81270e2e0494033808b0a9600bc46e885310fa451c721838f0bc65c5c05e80ac809b0164026811a80ef0434147831500ed0336147815305f1016607288dd10fa0164073811710a6237c095813f024e03fc07680ef0bc6179c07c80910022022c27c80cd000a322409240cd825604fc093808b09f2021408b868b0e2e025c1f485bb05aa117400580cc81df04fc093887d1c860492076c117111e222409f81272faa02f433280050dd203ac1a086a90339039e095813f024e02142a5808b024a004405e8e4280b3039446e887d108e237c447812b010a04fc0938147027a09b407580e70a8e152c003808b024a00447e08e4300c618042ff810700b21714b5d811d2abd039e19a80e5027e049c09588dd024a21f44298fc109aa0b3c09693c481cb021409f81270e2e013408d80e523fe1dac08b869304da03aa072c085025646a4002813f024e151c2a5808b024a00444d6832b041205c40b7810d0b8a212c4618e430bc60bcc05e404d81c605a402640e3851e0432026c04d101201de17c821301fd) (ReplayFast.packedGroup 6 0x2c2c2d294b51622036c0558aa504e22a2a003c0030f92233c43e88d111121bec0008b0b2ffa07045884001802200345668b1900020034008813f169e621c001870726d60c8c09088cf108e041426183770dbe1b9c5eb87e50bc616b40d9800716790006006801100022d140048983000a000c566808b0cc201b4468888f1b5a0a442f19433156a09c454d4009802200345938acd0116000c54d9119119e211c00b4001800600440068acd0b92002c57180f5051e4da4467800900220034566800b00062b8c1478001223a05ac01a4001895e0014008813f001a2b3400580f500064da44648ae3051e2a6c01a866f0e9205ac1ec80010a75002e008800d001604fc5a7400b8006022c008800d159a2a6c88c88cf108e002c00b8b268017004400680151536000c566911911a2492cb448b3d012201a455a868f0e4600040d881710016233c423833504ba12bc1e9801b0b9e2c6406885e3310e0484082801306ee603a00bc98f163100560018011001a33cc58c40118022005c00a8abe802f029400b833d004600dc04580032b360d9c002401780220cf400a8ac527fa2afa00ac33d2eda001400180a5004600dc37d8c9b0115004600b8015014a004400286870116119419e8023006e000c33080650042009c56d821702d61dec58f88cb1621009e0528011000a022c19e8023006e0d9c001402180ca000c03e8aad062e0b5a00bc33d0046000419f4015867a008c000944a80230cf4011800129a5003601085c9001a000c0138707011600b43a888cf119243fc8a080150126005c09f802f051e27ac13b8ab10e2e004401e854b2f0627fa017ca9f15be1a4c6d2802f000a260c56a40178116009c0068021005a005400b80032866028c01c40178116009c0068021005a005400187070ea223449258017000a1534612813f01462a5c0c78b38802f009c147800301160034010802d002a1c1c3a888c9228243fc468924b07d2005c38f854b005e18dc050863b0656129c066816b0a76043c0308000802f50cc05185e30091005600187070ea223248a088d1111e198434287e1002a2b54546828f13d6594c02d8aa7065605ac01886a3286607840ee920504de178c67282670cb25fd40258547002d005600186610e0e1d444698789119243fc468888f130600142a688752f9a36b42328d95002a13bc2f1857b22fa0644388943306561d9c001803313d62a0447a804f155500b60018323004d0086006816300421c743458003004e1c1c045875111a223243f18889111e43fc8ff91c9005e151c2a6800507d200b402184af223a05ac0268a85153e00fc028864d040900fe46490ff23fe151c467887d11a2223c44487e30e3a1a2c0018647012e1ba401f87fd10c6178c56c81a1006d014654f82110b7601441c785d104864a8c56c80910cf65f9c567405188b632dc228404d80061c1c147940d00b62a02021cad509762a9a016c08b0042000c0138707001a058c3a888c921fe47fc2a6800507d2151c345802f0e3a1684354802d0b7619740218ad5151a0a3c16d805b094e618a021c08b0006009c006802102c61a2c3838751119243fc01791ff0a9a001401683e90a8e2344444871d095e010a016c3e900061c1c3a888c921fe472419591ff0a8e450446888890e3a1a2c107821d0442012c0b580cd15aa00b400187070ea2232487f91ff0a8e0fa410e82210096588425792db09d900b61c7839f0ba2054401681cb2f61010e354804309ca116c276845102b633c43be81d7039d010e354838f073a17440e581ce8043003400180270e0e022c56d828f0042152c2a68b1f000a44740b5805b152500865498003004e1c1c0068adb062e0a3c02d816b009a010c0108005027e129c000911a809b1c5c09f8b40802f000c38381630ea2234492580052866000c2f18049002e0262024d1d3151a4e6c58e40398bc601aa00ac015000500ae1918002802f182c00ac015006d00463b38005282e140a006c003004e022c9b588d30f7a232487f88cf10fa234444787e324960c8c02485470a9615340028011002e00e48e4832b041205ac0068aa7151a00ac43197b504e21ba4b2b81b315d20dcc2f18b1d2dfe027a015ca8d0a8e035c57480a9010e2c2a006c02b00060a542d1800c8073000c045936b11a2492c4478547002e234c3de803d00aa2c7c0d8816b0056089c2b8932b162100ae12e813f0071005e2e48983007a01540d8816f02e20bcc2f186e92736026458e4011811601242a680050a960bac11e80170b92260c0084017811601242a6800507d21ac411e854b0a8e000c013936b11a2492c00b804d0cf600ac0d48a8d13b22c72026c0490a8e042406440178006152c2a68005043e0fa435880170a8e0cdc104816f02d619749b588cf10fa2344444924b0016031c06280d3012201440268aef15da04fcb448af280a32a4c5468a9100ae04fc0288a96809b000c9b588d30f7a234441883230152062c2b883ff07f6190c1bb85bd03b6023458e4017800618ec342868b018a024402a8aef002e2cd2024c003004e022c9b588c921fe234444788370fc60c8c8ff8049047a087c02680c7018a02d402c80050c5a024402e863b04da2a4c59a964715dd01768ff82eb005e1dac00889830171016634892fb027e416c579404d866e087c00187070cc21a147a892050171))) (q (ReplayFast.packedGroup 5 0x1bc3a28009000a002cbfe81bd164e1c6c254802b026a2dfa005c0010aae001c566813f00de000c5a284850e3200ac5bf88d1119e222443e82bf186a0e3c27794cb037900260038b19000204fc037800300122d14242930906fe2c9ca5a8af68013000409f806f000e2c6456680090d0e109c4a68951000619843a2800b095212b42558b27296a2bdc155931106fe0f6c46888cf0bc618042ff88911062223c43e943307fe476cbca8ab501be020c10a91048017000409f806f000e2c645668009084e000c330874505b62b8c01d826d15362dfc55a88cf030a4d1c15594b50379002600080030dbe1c6c59394b515ee0dfc39282b2800f000409f806f0012002c015800316fe234c3de88cf10fa211c46887e30df61c5c7a88547084e00042b5800d0362018c0b580072f2a1714090932b0aa2063406e844c800f000c37d87171ea2151c1b6832b0d0a2a2c57380072f6a092414d400d87d2000c5bf88cf10fa234444788890df61c5c7a8854706da0cac3428661001a2b4c4ff86a9003a2c441119204801b000c5bf88d30f7a233c43e86fb0e2e3d4421380010ad65e54006855110221f04090800f223e5f84080816b2a523de4c90932a801f000c5bf88cf10fa0db419587170dea12bc4c985a30086078458f400d800601e45bf400b80762af40048003027e000403787170df663041b68f5111a2233c3f1887d0016038406580c31c862afa005c0010aae23e447e80030e8a2a0c0318ab92f6a01cc13686a9003e2b12004c003027e1a14000806f0e2e198437d8005001200ecc60836d1ea22344195854f1112223c55f85a5296a2b1455c80ab08c200a454e4009800204fc03780030d0a198400483232b7500260018323000a153c000813f00de000c00486850e2e19843a28b7f06da2344467832b1112223c3fa887d0b4a5e5400582eb0b820a3c2da886b0022003c5bf88d1111e20dc418846123b60f6c33086fb170618042ff800d07fe1e644ee4011963e2c740128042801f000c3308001296a2a840558aee801b19841ed804107fe10cc06f80472b7203a2005c001027e01bc38b800300122dfc467887d2f2a23444448661000a223c2d2883706da0cac2a785470d0a002c56a8adb095e52d40558acf153e003c23091db07b6139412396c08017000c5bf88d111121984002888f0b4a234c3de88cf0fea1fa42a386fb000215ac0d8816b02424cac0c688e901ba065c3e087d10fb60cbc005807504e24f7411382110c02074c216824e80170014000856b008a23bca5a8a87072a5e9c8ed4009800a1a1438b80030cc21bec0008abd00762dfc1b68f5111a20cac2a78889111e) (q (ReplayFast.packedGroup 2 0x1400684c90aaa0064a5a94cb15ee0aac1c7931106fe234446786010bfe20c441b888f10fa0ffc47291db2f2a262c4328552801b001c00486e5159a2c640018001027e01bc02f8b268017001c00485a1168a167c59e86e3159a2c640018001027e019cbfe8af7037a0aca004c007159a2c640018001027e) (ReplayFast.packedGroup 1 0x661240004003800204fc0298007159a2c644a880030cc2000409f806f0ad6002431e86dd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36436 : (runProg 6 (evenMask 217) (s36436,get4 s36436 0) p36436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h90 h91 h96 h106 h109 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36436 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,Z7468,(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),Z4502,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R Z5371 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2684,(R (R Z6685 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z176 1),Z3782,(R Z7678 u46 46),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2060,(R Z5668 u106 106),Z2060,Z2060⟩,⟨Z2806,(R (R Z6847 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4066 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,(R (R Z5007 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2256,Z5861,Z2256,Z2256⟩,⟨(R u57 Z2950 57),Z7038,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4181 u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1744,(R Z5134 u86 86),Z1744,Z1744⟩,⟨Z2482,Z6266,Z2482,Z2482⟩,⟨Z3323,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7508 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z4566 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1974,(R Z5398 u90 90),Z1974,Z1974⟩,⟨Z2709,(R (R Z6730 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u14 Z236 14),Z3828,(R (R Z7747 u64 64) u128 128),(R u14 Z236 14)⟩,⟨Z1291,(R (R Z4925 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2080,Z5701,Z2080,Z2080⟩,⟨(R u117 Z2844 117),Z6889,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4093 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1518,(R (R Z5025 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2293,Z5999,Z2293,Z2293⟩,⟨(R u57 Z3013 57),Z7076,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4257 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5176 u86 86),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6334 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R (R Z7286 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R Z7557 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,Z4604,Z1132,Z1132⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u53 Z2734 53),Z6768,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z310,Z3862,(R (R Z7796 u64 64) u128 128),Z310⟩,⟨(R u91 Z1381 91),(R (R (R Z4945 u15 15) u79 79) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2158 u46 46),(R Z5774 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2897,(R (R Z6945 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4111 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1590 91),(R (R Z5048 u15 15) u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u109 Z2382 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3102 u123 123),Z7108,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4301 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1837 4),Z5229,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z6442,Z2608,Z2608⟩,⟨Z3469,(R Z7349 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3732,(R (R Z7632 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1174,Z4681,Z1174,Z1174⟩,⟨Z2033,Z5553,Z2033,Z2033⟩,⟨(R u53 Z2755 53),(R Z6802 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3885,(R Z7833 u46 46),(R u4 Z347 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4977 u15 15) u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R Z6997 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4142 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5077 u86 86) u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u109 Z2438 109),Z6162,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u91 Z961 91),Z4406,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),Z5303,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u123 123),Z6577,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3530,(R (R Z7397 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R (R Z7473 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z4510,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,(R (R Z5377 u90 90) u106 106),Z1959,Z1959⟩,⟨Z2693,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z192 1),Z3789,(R (R Z7687 u64 64) u128 128),(R u1 Z192 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2065,Z5676,Z2065,Z2065⟩,⟨(R u53 Z2810 53),Z6857,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),(R (R Z5011 u15 15) u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2267,Z5867,Z2267,Z2267⟩,⟨(R u57 Z2954 57),Z7053,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4190 u90 90),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1762 u106 106),(R Z5146 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2489,Z6282,Z2489,Z2489⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7518 u46 46),(R u65 Z32 65)⟩,⟨Z1077,(R Z4576 u106 106),Z1077,Z1077⟩,⟨Z1982,(R Z5403 u90 90),Z1982,Z1982⟩,⟨Z2715,Z6736,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z248 14),Z3832,Z7760,(R u14 Z248 14)⟩,⟨Z1302,(R (R Z4930 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z5720,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),Z6899,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4097 u15 15) u79 79),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5036 u15 15) u79 79),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2325 109),(R Z6014 u46 46),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3072,Z7083,Z3072,Z3072⟩⟩,⟨⟨Z833,(R (R Z4273 u90 90) u106 106),Z833,Z833⟩,⟨Z1814,(R Z5184 u86 86),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6350,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,Z7297,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R (R Z7566 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1143,Z4612,Z1143,Z1143⟩,⟨Z2014,Z5526,Z2014,Z2014⟩,⟨(R u117 Z2738 117),(R Z6775 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3873,(R Z7804 u46 46),(R Z328 u79 79)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z4949 u15 15) u79 79) u90 90),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R Z2906 u128 128),Z6965,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4115 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1634 96),(R (R Z5052 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2406,Z6122,Z2406,Z2406⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7115,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4309 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1853 68),(R Z5248 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R (R Z6490 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3486,(R Z7358 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,Z7644,(R u68 Z163 68)⟩,⟨Z1179,Z4690,Z1179,Z1179⟩,⟨Z2041,Z5567,Z2041,Z2041⟩,⟨(R u53 Z2759 53),Z6821,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3970,(R (R Z7842 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2239 u123 123),Z5839,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2929 57),Z7006,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z595,(R (R Z4149 u86 86) u106 106),Z595,Z595⟩,⟨(R u1 Z1666 1),(R (R Z5084 u86 86) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u79 79),Z6206,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3230,Z7146,Z3230,Z3230⟩⟩,⟨⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5334 u90 90),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2670,(R Z6638 u46 46),Z2670,Z2670⟩,⟨Z3540,Z7428,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R (R Z7482 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z4534,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1965,(R (R Z5381 u90 90) u106 106),Z1965,Z1965⟩,⟨Z2699,Z6713,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z208 65),Z3800,(R (R Z7722 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2070,Z5688,Z2070,Z2070⟩,⟨(R u53 Z2820 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4079 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z7063,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4210,Z758,Z758⟩,⟨Z1770,(R (R Z5153 u86 86) u106 106),Z1770,Z1770⟩,⟨Z2498,Z6298,Z2498,Z2498⟩,⟨Z3353,(R (R Z7247 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,Z7526,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z4581 u106 106),Z1090,Z1090⟩,⟨Z1998,(R Z5408 u90 90),Z1998,Z1998⟩,⟨(R u53 Z2721 53),Z6742,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3839,(R (R Z7767 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1313,(R (R Z4934 u15 15) u79 79),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,(R (R Z6916 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4102 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R Z5040 u15 15) u79 79),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u109 Z2336 109),Z6030,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3076,Z7090,Z3076,Z3076⟩⟩,⟨⟨Z859,(R Z4285 u90 90),Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z5191 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3425,Z7310,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3718,Z7583,(R u4 Z144 4)⟩,⟨Z1156,Z4659,Z1156,Z1156⟩,⟨Z2024,Z5536,Z2024,Z2024⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3877,(R (R Z7817 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1409,(R (R Z4968 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2207,(R Z5784 u106 106),Z2207,Z2207⟩,⟨(R Z2910 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4119 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),(R (R Z5056 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6142,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7123,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z940,Z4377,Z940,Z940⟩,⟨(R u68 Z1860 68),Z5267,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z6538,Z2639,Z2639⟩,⟨Z3498,(R (R Z7369 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3760,(R Z7656 u46 46),(R u68 Z167 68)⟩,⟨Z1186,Z4698,Z1186,Z1186⟩,⟨Z2050,Z5573,Z2050,Z2050⟩,⟨(R u53 Z2763 53),Z6827,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4052 u15 15) u79 79) u86 86),(R (R Z7848 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1464,(R (R Z4998 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,⟨(R u121 Z2942 121),(R Z7018 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4162 u86 86),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1698 65),(R (R Z5105 u86 86) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6226,Z2463,Z2463⟩,⟨(R Z3235 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4474 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5356 u90 90),Z1924,Z1924⟩,⟨Z2674,Z6654,Z2674,Z2674⟩,⟨Z3550,Z7447,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7500 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),Z4552,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1970,(R Z5387 u90 90),Z1970,Z1970⟩,⟨Z2704,Z6722,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),Z3808,(R (R Z7732 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2076,Z5694,Z2076,Z2076⟩,⟨(R u117 Z2834 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R (R (R Z4084 u15 15) u79 79) u106 106),Z436,Z436⟩,⟨(R u14 Z1508 14),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2289 u106 106),Z5974,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3001 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4242,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1789,(R Z5161 u86 86),Z1789,Z1789⟩,⟨(R Z2504 u128 128),Z6314,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3373,(R (R Z7277 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R Z7535 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,Z4595,Z1100,Z1100⟩,⟨Z2005,(R Z5413 u90 90),Z2005,Z2005⟩,⟨(R u53 Z2726 53),Z6746,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3858,(R Z7783 u46 46),(R Z302 u15 15)⟩,⟨(R u91 Z1373 91),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2138,(R Z5757 u106 106),Z2138,Z2138⟩,⟨(R Z2884 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4107 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1583 96),(R (R Z5044 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6062,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3098,Z7095,Z3098,Z3098⟩⟩,⟨⟨Z875,(R Z4291 u90 90),Z875,Z875⟩,⟨(R u4 Z1831 4),(R Z5202 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,Z6402,Z2601,Z2601⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,Z7602,(R u4 Z153 4)⟩,⟨Z1162,Z4676,Z1162,Z1162⟩,⟨Z2028,(R Z5545 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2751 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R (R Z7826 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1418 u27 27),(R (R Z4973 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2220,Z5797,Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6980,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4126 u86 86) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1653 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z2430 109),Z6150,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3203,Z7132,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z952 91),Z4393,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,Z5278,Z1871,Z1871⟩,⟨(R Z2660 u123 123),(R Z6554 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3506,(R Z7388 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R (R Z7666 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),Z4714,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,Z5585,Z2056,Z2056⟩,⟨(R u117 Z2784 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1472,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1472,Z1472⟩,⟨Z2248,Z5856,Z2248,Z2248⟩,⟨Z2946,(R (R Z7030 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z655 14),(R Z4173 u86 86),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1726,(R Z5114 u86 86),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),Z6246,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z7162 u64 64) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z990 4),Z4497,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z5362 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2679,(R (R Z6670 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3569,(R (R Z7460 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,Z7469,(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z4505,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),(R (R Z5373 u90 90) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2690,(R (R Z6686 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z181 1),Z3783,(R (R Z7681 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2061,(R Z5671 u106 106),Z2061,Z2061⟩,⟨(R u53 Z2807 53),Z6851,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4067 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1481,(R (R Z5008 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2258,Z5862,Z2258,Z2258⟩,⟨(R u57 Z2951 57),Z7042,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4182 u86 86),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1750,(R (R Z5138 u86 86) u106 106),Z1750,Z1750⟩,⟨Z2484,Z6270,Z2484,Z2484⟩,⟨Z3325,(R (R Z7171 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7510,(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4570 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R Z5399 u90 90),Z1975,Z1975⟩,⟨Z2710,Z6732,Z2710,Z2710⟩⟩,⟨⟨(R u14 Z237 14),Z3829,(R (R Z7753 u64 64) u128 128),(R u14 Z237 14)⟩,⟨Z1296,(R (R Z4926 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2081,Z5704,Z2081,Z2081⟩,⟨(R u117 Z2845 117),Z6892,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R (R Z4094 u15 15) u79 79),Z464,Z464⟩,⟨(R u14 Z1519 14),(R (R Z5026 u15 15) u79 79),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2294 u106 106),Z6002,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z817 1),(R Z4258 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z5177 u86 86),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6338,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z4606,Z1134,Z1134⟩,⟨Z2011,(R Z5522 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2735 53),Z6769,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z311,Z3863,Z7797,Z311⟩,⟨(R u91 Z1384 91),(R (R (R Z4946 u15 15) u79 79) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2159 u46 46),(R Z5775 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2898,Z6957,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4112 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1592 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2388,Z6106,Z2388,Z2388⟩,⟨(R (R Z3103 u123 123) u128 128),Z7109,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4302 u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),Z5233,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,(R (R Z6446 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3471,(R (R Z7352 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3750,Z7633,(R u68 Z160 68)⟩,⟨Z1176,Z4682,Z1176,Z1176⟩,⟨Z2036,Z5555,Z2036,Z2036⟩,⟨(R u53 Z2756 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R (R Z7836 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z4978 u15 15) u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2233,Z5805,Z2233,Z2233⟩,⟨(R u57 Z2926 57),Z6999,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4144 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5078 u86 86) u90 90) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u109 Z2439 109),(R (R Z6165 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7140,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z966,Z4409,Z966,Z966⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5328 u90 90),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2666,(R (R Z6626 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3531,Z7401,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7474,(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z4513 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,(R (R Z5378 u90 90) u106 106),Z1961,Z1961⟩,⟨Z2694,Z6702,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z202 65),Z3793,Z7691,(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2066,Z5677,Z2066,Z2066⟩,⟨(R u53 Z2817 53),(R Z6859 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2273,Z5868,Z2273,Z2273⟩,⟨(R u57 Z2955 57),Z7057,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4197,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1763 u106 106),(R (R Z5148 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2491,Z6286,Z2491,Z2491⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R (R Z7521 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1082,(R Z4577 u106 106),Z1082,Z1082⟩,⟨Z1984,(R Z5404 u90 90),Z1984,Z1984⟩,⟨Z2716,Z6737,Z2716,Z2716⟩⟩,⟨⟨Z251,Z3833,(R (R Z7762 u64 64) u128 128),Z251⟩,⟨Z1305,(R (R Z4931 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u57 Z2091 57),Z5723,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2857,(R (R Z6900 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4098 u15 15) u79 79),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1553,(R (R Z5037 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),Z7085,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4274 u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5186 u86 86),Z1815,Z1815⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R Z7574 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,Z4649,Z1146,Z1146⟩,⟨Z2020,Z5528,Z2020,Z2020⟩,⟨(R u117 Z2740 117),Z6776,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3874,(R (R Z7807 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z4950 u15 15) u79 79) u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2194,(R Z5780 u106 106),Z2194,Z2194⟩,⟨(R Z2907 u128 128),(R Z6967 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4116 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1635 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2407,Z6126,Z2407,Z2407⟩,⟨Z3158,(R (R Z7117 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z917,(R Z4310 u90 90),Z917,Z917⟩,⟨(R u68 Z1854 68),Z5251,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z6494,Z2623,Z2623⟩,⟨Z3491,Z7360,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3757,Z7647,(R u68 Z164 68)⟩,⟨Z1180,Z4692,Z1180,Z1180⟩,⟨Z2044,Z5568,Z2044,Z2044⟩,⟨(R u53 Z2760 53),Z6823,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4049 u15 15) u79 79) u86 86),(R Z7843 u46 46),(R u68 Z365 68)⟩,⟨Z1447,(R (R Z4995 u15 15) u79 79),Z1447,Z1447⟩,⟨(R Z2240 u123 123),Z5842,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2932 121),Z7007,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R (R Z4150 u86 86) u106 106),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R Z5087 u86 86) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6214,Z2454,Z2454⟩,⟨(R Z3232 u64 64),Z7147,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4417,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R Z5336 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,Z6642,Z2671,Z2671⟩,⟨Z3545,(R (R Z7433 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z4538,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z5383 u90 90),Z1966,Z1966⟩,⟨Z2700,Z6716,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R Z7723 u46 46),(R u65 Z212 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z5689,Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4080 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1505,Z1505⟩,⟨Z2278,Z5958,Z2278,Z2278⟩,⟨(R u121 Z2977 121),(R Z7064 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4214 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1782,(R (R Z5154 u86 86) u106 106),Z1782,Z1782⟩,⟨(R Z2501 u128 128),Z6302,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3355,(R Z7253 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,(R Z7527 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R Z4582 u106 106),Z1093,Z1093⟩,⟨Z2000,(R Z5409 u90 90),Z2000,Z2000⟩,⟨(R u53 Z2722 53),Z6743,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3840,(R (R Z7768 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1314,(R (R Z4935 u15 15) u79 79),Z1314,Z1314⟩,⟨(R u121 Z2125 121),Z5744,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6919,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4104 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5041 u15 15) u79 79),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6038,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3092,(R Z7091 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z864,(R Z4286 u90 90),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z5192 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2583,Z6377,Z2583,Z2583⟩,⟨Z3427,(R (R Z7319 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R (R Z7587 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨Z2025,Z5538,Z2025,Z2025⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3878,(R Z7819 u46 46),Z334⟩,⟨Z1410,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨Z2210,(R Z5785 u106 106),Z2210,Z2210⟩,⟨(R Z2911 u128 128),Z6976,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4120 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),(R (R Z5057 u86 86) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2424 u15 15) u45 45),Z6145,(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7124 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4381 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),(R Z5270 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z6542,Z2645,Z2645⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,Z7657,(R u68 Z168 68)⟩,⟨Z1189,Z4702,Z1189,Z1189⟩,⟨Z2052,Z5576,Z2052,Z2052⟩,⟨(R u117 Z2780 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4054 u15 15) u79 79),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1469,(R (R Z4999 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2245,Z5849,Z2245,Z2245⟩,⟨(R u121 Z2943 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4165 u86 86),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5108 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R (R Z6230 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3237,Z7155,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z986 4),Z4489,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,(R Z5357 u90 90),Z1925,Z1925⟩,⟨Z2675,(R Z6658 u46 46),Z2675,Z2675⟩,⟨Z3563,Z7448,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7501,(R u65 Z24 65)⟩,⟨Z1044,(R Z4561 u106 106),Z1044,Z1044⟩,⟨Z1971,(R Z5388 u90 90),Z1971,Z1971⟩,⟨Z2705,Z6725,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R (R Z7740 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,Z5695,Z2077,Z2077⟩,⟨(R u117 Z2835 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,(R (R Z4085 u15 15) u79 79),Z440,Z440⟩,⟨Z1509,(R (R Z5022 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2290 u106 106),Z5978,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),Z7071,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4246,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1790,(R Z5162 u86 86),Z1790,Z1790⟩,⟨(R Z2505 u128 128),Z6322,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,(R Z7279 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,Z4596,Z1101,Z1101⟩,⟨Z2007,(R Z5414 u90 90),Z2007,Z2007⟩,⟨(R u53 Z2729 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3859,(R (R Z7786 u64 64) u128 128),(R Z303 u15 15)⟩,⟨(R u91 Z1375 91),(R (R (R Z4941 u15 15) u79 79) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2145,(R Z5759 u106 106),Z2145,Z2145⟩,⟨(R Z2885 u64 64),Z6933,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4108 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5045 u15 15) u79 79),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6077,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7098,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z882,(R Z4294 u90 90),Z882,Z882⟩,⟨(R u4 Z1833 4),(R Z5203 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z6410,Z2602,Z2602⟩,⟨Z3451,(R (R Z7342 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R (R Z7604 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1163,Z4677,Z1163,Z1163⟩,⟨Z2029,(R Z5547 u106 106),Z2029,Z2029⟩,⟨(R (R u117 Z2752 117) u125 125),Z6796,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4974 u15 15) u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2222,Z5798,Z2222,Z2222⟩,⟨(R u57 Z2918 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4133 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5066 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2432,(R Z6153 u46 46),Z2432,Z2432⟩,⟨Z3204,(R Z7133 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z954 91),Z4397,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),Z5292,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2661 u123 123),Z6562,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3517,(R (R Z7391 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3776,(R (R Z7672 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1205,Z4717,Z1205,Z1205⟩,⟨Z2057,Z5586,Z2057,Z2057⟩,⟨(R u117 Z2785 117),Z6843,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4058 u15 15) u79 79) u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1475,(R (R Z5003 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2252,Z5858,Z2252,Z2252⟩,⟨(R u57 Z2947 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4174 u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1729,(R (R Z5128 u86 86) u106 106),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),Z6250,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7163 u46 46),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z999 68),Z4498,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1946 u46 46),(R (R Z5363 u90 90) u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2680,(R Z6674 u46 46),Z2680,Z2680⟩,⟨Z3570,Z7461,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7471,(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z4506,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,(R (R Z5375 u90 90) u106 106),Z1951,Z1951⟩,⟨Z2691,(R Z6690 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z182 1),Z3784,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2062,Z5673,Z2062,Z2062⟩,⟨(R u53 Z2808 53),(R Z6852 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4068 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,(R (R Z5009 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2264,Z5864,Z2264,Z2264⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4185 u86 86),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1760 u106 106),(R Z5139 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,Z6274,Z2485,Z2485⟩,⟨Z3331,(R (R Z7172 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7511 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4573 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,(R Z5401 u90 90),Z1976,Z1976⟩,⟨Z2713,Z6733,Z2713,Z2713⟩⟩,⟨⟨(R u14 Z242 14),Z3830,(R (R Z7758 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1299,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨Z2082,Z5718,Z2082,Z2082⟩,⟨(R u117 Z2846 117),Z6896,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4095 u15 15) u79 79),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u14 Z1520 14),(R (R Z5027 u15 15) u79 79),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3060,(R Z7078 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z819 1),(R Z4265 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1808,(R Z5182 u86 86),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R (R Z7291 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4608,Z1135,Z1135⟩,⟨Z2012,Z5523,Z2012,Z2012⟩,⟨(R u53 Z2736 53),Z6773,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3866,Z7801,Z317⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z4947 u15 15) u79 79) u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2161 u46 46),(R Z5776 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2901,(R (R Z6958 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4113 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,(R (R Z5050 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),Z6110,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7113,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4303 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1848 68),Z5234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,Z6453,Z2610,Z2610⟩,⟨Z3472,Z7356,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3754,(R Z7639 u46 46),(R u68 Z161 68)⟩,⟨Z1177,Z4686,Z1177,Z1177⟩,⟨Z2038,Z5557,Z2038,Z2038⟩,⟨(R u53 Z2757 53),Z6809,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3899 u15 15) u79 79),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u91 Z1429 91),(R (R Z4991 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2236 u123 123),Z5806,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2927 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4145 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,(R (R Z5079 u86 86) u90 90),Z1659,Z1659⟩,⟨(R u109 Z2441 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R Z3209 u125 125),Z7142,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z970,Z4410,Z970,Z970⟩,⟨(R u117 Z1907 117),(R (R Z5330 u90 90) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,Z6630,Z2667,Z2667⟩,⟨Z3533,(R (R Z7410 u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R (R Z7478 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z4529,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R (R Z5379 u90 90) u106 106),Z1963,Z1963⟩,⟨Z2697,(R (R Z6706 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z206 65),Z3795,(R (R Z7696 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1235,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1235,Z1235⟩,⟨Z2067,Z5678,Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4077 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u125 125),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨(R u57 Z2956 57),Z7058,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4198,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1764 u106 106),(R (R Z5150 u86 86) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2493,(R (R Z6290 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3351,(R (R Z7201 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7523,(R u65 Z34 65)⟩,⟨Z1087,(R Z4578 u106 106),Z1087,Z1087⟩,⟨Z1986,(R Z5405 u90 90),Z1986,Z1986⟩,⟨Z2717,Z6738,Z2717,Z2717⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3835,(R Z7763 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨Z1310,(R (R Z4932 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u57 Z2093 57),Z5738,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,Z6907,Z2859,Z2859⟩⟩,⟨⟨Z493,(R (R Z4100 u15 15) u79 79),Z493,Z493⟩,⟨Z1568,(R (R Z5038 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u109 Z2330 109),Z6022,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3074 u64 64),Z7087,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4275 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R Z5188 u86 86),Z1816,Z1816⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3422,(R Z7303 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3715,Z7575,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,Z4657,Z1151,Z1151⟩,⟨Z2021,Z5531,Z2021,Z2021⟩,⟨(R u117 Z2741 117),Z6777,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3875,(R (R Z7811 u64 64) u128 128),Z330⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z4951 u15 15) u79 79) u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2196,(R Z5782 u106 106),Z2196,Z2196⟩,⟨Z2908,Z6968,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4117 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1638 96),(R (R Z5054 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2409,Z6130,Z2409,Z2409⟩,⟨(R (R Z3179 u46 46) u64 64),Z7118,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z930,Z4373,Z930,Z930⟩,⟨(R u68 Z1857 68),Z5252,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z6509,Z2634,Z2634⟩,⟨Z3495,(R (R Z7361 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,Z7650,(R u68 Z165 68)⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨Z2046,Z5570,Z2046,Z2046⟩,⟨(R u53 Z2761 53),Z6824,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4050 u15 15) u79 79) u86 86),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1455,(R (R Z4996 u15 15) u79 79),Z1455,Z1455⟩,⟨(R Z2241 u123 123),Z5843,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2933 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4154 u86 86),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u65 Z1692 65),(R Z5103 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z6218 u46 46),Z2459,Z2459⟩,⟨(R Z3233 u64 64),(R Z7148 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4418,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5339 u90 90),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2672,Z6646,Z2672,Z2672⟩,⟨Z3546,Z7439,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R (R Z7487 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z4542,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1967,(R Z5384 u90 90),Z1967,Z1967⟩,⟨Z2701,Z6718,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R (R Z7726 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2072,Z5692,Z2072,Z2072⟩,⟨(R u53 Z2822 53),(R Z6874 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u14 Z1506 14),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2285,Z5966,Z2285,Z2285⟩,⟨(R (R Z2998 u90 90) u106 106),Z7065,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u14 Z773 14),Z4230,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1787,(R (R Z5156 u86 86) u106 106),Z1787,Z1787⟩,⟨Z2502,Z6306,Z2502,Z2502⟩,⟨Z3357,(R (R Z7256 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3679,Z7528,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R Z4586 u106 106),Z1098,Z1098⟩,⟨Z2001,(R Z5411 u90 90),Z2001,Z2001⟩,⟨(R u53 Z2724 53),(R Z6744 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3841,(R Z7772 u46 46),Z281⟩,⟨(R u91 Z1370 91),(R (R Z4936 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5754 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2881 u64 64),Z6923,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4105 u15 15) u79 79),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5042 u15 15) u79 79),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6042,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3093,Z7093,Z3093,Z3093⟩⟩,⟨⟨Z869,(R Z4289 u90 90),Z869,Z869⟩,⟨(R u4 Z1827 4),(R Z5194 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3428,Z7323,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3721,(R (R Z7596 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1160,Z4665,Z1160,Z1160⟩,⟨Z2026,(R Z5542 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2747 117),Z6787,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R (R Z7822 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4970 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2212,(R Z5787 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2914 57),(R Z6978 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4122 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1646 96),(R Z5061 u86 86),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u109 Z2428 109),Z6146,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R Z3183 u46 46),(R (R Z7127 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4382 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1863 68),(R Z5271 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,Z6546,Z2646,Z2646⟩,⟨Z3503,Z7383,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,Z7661,(R u68 Z169 68)⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨Z2053,Z5582,Z2053,Z2053⟩,⟨(R u117 Z2781 117),Z6829,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4055 u15 15) u79 79),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1470,(R (R Z5000 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2246,Z5854,Z2246,Z2246⟩,⟨(R u121 Z2944 121),(R Z7023 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4166 u86 86),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1706,(R Z5111 u86 86),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z6234,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z7157 u64 64) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4490,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z5359 u90 90),Z1931,Z1931⟩,⟨Z2677,Z6662,Z2677,Z2677⟩,⟨Z3566,(R Z7449 u46 46),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7502,(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z4562 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,(R Z5389 u90 90),Z1972,Z1972⟩,⟨Z2706,Z6726,Z2706,Z2706⟩⟩,⟨⟨Z225,Z3826,Z7742,Z225⟩,⟨(R u121 Z1280 121),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5697,Z2078,Z2078⟩,⟨(R u117 Z2836 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4086 u15 15) u79 79),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u14 Z1510 14),(R (R Z5023 u15 15) u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2291 u106 106),Z5986,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3010 57),Z7072,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4249,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1796,(R Z5164 u86 86),Z1796,Z1796⟩,⟨(R Z2506 u128 128),Z6326,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3382,(R (R Z7282 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R (R Z7545 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,Z4598,Z1129,Z1129⟩,⟨Z2008,(R Z5416 u90 90),Z2008,Z2008⟩,⟨(R u53 Z2731 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3860,(R (R (R Z7793 u46 46) u64 64) u128 128),Z304⟩,⟨(R u91 Z1378 91),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2151,(R Z5770 u106 106),Z2151,Z2151⟩,⟨Z2891,Z6934,Z2891,Z2891⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4109 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5046 u15 15) u79 79),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u109 Z2376 109),Z6078,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z885,(R Z4297 u90 90),Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z5206 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2606,Z6422,Z2606,Z2606⟩,⟨Z3456,Z7343,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3729,(R (R Z7622 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1165,Z4678,Z1165,Z1165⟩,⟨Z2030,(R Z5550 u106 106),Z2030,Z2030⟩,⟨Z2753,Z6798,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R (R Z7831 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2224,Z5801,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6990,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4134 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5072 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2433,(R Z6154 u46 46),Z2433,Z2433⟩,⟨(R (R Z3205 u125 125) u128 128),Z7134,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z956,Z4398,Z956,Z956⟩,⟨(R u53 Z1883 53),Z5294,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2662,(R (R Z6565 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3527,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,(R Z7674 u46 46),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),Z4718,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,(R Z5663 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2787 117),(R Z6844 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,(R (R (R Z4059 u15 15) u79 79) u90 90),Z384,Z384⟩,⟨Z1476,(R (R Z5005 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2254,Z5859,Z2254,Z2254⟩,⟨(R u57 Z2948 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4177 u86 86),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1734,(R Z5129 u86 86),Z1734,Z1734⟩,⟨(R (R Z2480 u46 46) u64 64),Z6254,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3317,(R (R Z7166 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1002 68),Z4500,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,(R Z5366 u90 90),Z1947,Z1947⟩,⟨Z2681,Z6678,Z2681,Z2681⟩,⟨Z3581,Z7466,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7472,(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),Z4509,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z5376 u90 90) u106 106),Z1954,Z1954⟩,⟨Z2692,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R (R Z7686 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2064,Z5674,Z2064,Z2064⟩,⟨(R u53 Z2809 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4073 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),(R (R Z5010 u15 15) u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2266,Z5866,Z2266,Z2266⟩,⟨(R u57 Z2953 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4186 u86 86),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1761,(R Z5141 u86 86),Z1761,Z1761⟩,⟨Z2487,(R Z6278 u46 46),Z2487,Z2487⟩,⟨Z3333,(R (R Z7187 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7516,(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4574 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5402 u90 90),Z1977,Z1977⟩,⟨Z2714,Z6734,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z243 14),Z3831,(R Z7759 u46 46),(R u14 Z243 14)⟩,⟨Z1300,(R (R Z4928 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6898,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4096 u15 15) u79 79),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1530 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3062,(R (R Z7081 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u1 Z823 1),(R Z4266 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,(R Z5183 u86 86),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z7292 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R (R Z7565 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z4610,Z1137,Z1137⟩,⟨Z2013,Z5525,Z2013,Z2013⟩,⟨(R u117 Z2737 117),Z6774,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3868,(R (R Z7802 u64 64) u128 128),Z323⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z4948 u15 15) u79 79) u90 90),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2162 u46 46),(R Z5778 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2904,Z6964,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4114 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1633 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4306 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1851 68),Z5247,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,⟨Z3475,Z7357,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3755,(R (R Z7642 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1178,Z4689,Z1178,Z1178⟩,⟨Z2040,Z5566,Z2040,Z2040⟩,⟨(R u53 Z2758 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3903 u86 86),(R (R Z7841 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2238 u123 123),Z5838,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2928 57),(R Z7005 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4146 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R (R Z5081 u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6178,Z2444,Z2444⟩,⟨Z3211,(R (R Z7144 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z973 4),Z4413,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R Z5333 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2668,Z6634,Z2668,Z2668⟩,⟨Z3534,(R (R Z7422 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R Z7479 u46 46),(R u1 Z17 1)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨Z1964,(R (R Z5380 u90 90) u106 106),Z1964,Z1964⟩,⟨Z2698,(R (R Z6710 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R (R Z7711 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,Z5687,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z6866,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4078 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2275,Z5872,Z2275,Z2275⟩,⟨(R u121 Z2973 121),Z7062,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4206,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1765,(R (R Z5152 u86 86) u106 106),Z1765,Z1765⟩,⟨Z2495,Z6294,Z2495,Z2495⟩,⟨Z3352,(R (R Z7237 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z7525,Z35⟩,⟨Z1088,(R Z4579 u106 106),Z1088,Z1088⟩,⟨Z1995,(R Z5407 u90 90),Z1995,Z1995⟩,⟨Z2718,Z6740,Z2718,Z2718⟩⟩,⟨⟨(R Z277 u86 86),Z3837,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1311,(R (R Z4933 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5740,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2869,Z6910,Z2869,Z2869⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4101 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5039 u15 15) u79 79),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u109 Z2334 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3075 u64 64),Z7089,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4278 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5189 u86 86),Z1818,Z1818⟩,⟨Z2581,Z6362,Z2581,Z2581⟩,⟨Z3424,(R (R Z7306 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,Z4658,Z1152,Z1152⟩,⟨Z2023,Z5535,Z2023,Z2023⟩,⟨(R u117 Z2742 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3876,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1394,(R (R Z4967 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2198,(R Z5783 u106 106),Z2198,Z2198⟩,⟨(R Z2909 u128 128),Z6969,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4118 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1640 96),(R (R Z5055 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2418,Z6134,Z2418,Z2418⟩,⟨(R Z3180 u64 64),Z7122,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4374,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1859 68),Z5261,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,(R (R Z6530 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3496,Z7365,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3759,(R (R Z7651 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨Z2047,Z5571,Z2047,Z2047⟩,⟨(R u53 Z2762 53),(R Z6825 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4051 u15 15) u79 79) u86 86),(R (R Z7847 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1461,(R (R Z4997 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨(R u121 Z2934 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4161 u86 86),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1694 65),(R Z5104 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6222,Z2461,Z2461⟩,⟨(R Z3234 u64 64),Z7150,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4473 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5352 u90 90),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2673,(R (R Z6650 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3547,(R (R Z7443 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7488 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4549,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,(R Z5386 u90 90),Z1968,Z1968⟩,⟨Z2703,Z6719,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2073,Z5693,Z2073,Z2073⟩,⟨(R u117 Z2833 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1507,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1507,Z1507⟩,⟨Z2287,Z5970,Z2287,Z2287⟩,⟨(R u57 Z3000 57),Z7066,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4238,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,(R Z5158 u86 86),Z1788,Z1788⟩,⟨(R Z2503 u128 128),Z6310,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3359,Z7270,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,Z4593,Z1099,Z1099⟩,⟨Z2004,(R Z5412 u90 90),Z2004,Z2004⟩,⟨(R u53 Z2725 53),Z6745,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3854,(R Z7778 u46 46),Z291⟩,⟨(R u91 Z1372 91),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5755 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2883 u64 64),Z6927,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,(R (R Z4106 u15 15) u79 79),Z523,Z523⟩,⟨(R u96 Z1581 96),(R (R Z5043 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6046,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3094,(R (R Z7094 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z873,(R Z4290 u90 90),Z873,Z873⟩,⟨(R u4 Z1828 4),(R Z5196 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2600,(R (R Z6398 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3430,(R (R Z7331 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z7601 u46 46),(R u4 Z152 4)⟩,⟨Z1161,Z4674,Z1161,Z1161⟩,⟨Z2027,(R Z5544 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2748 117),(R Z6789 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R Z7823 u46 46),(R u4 Z339 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z4972 u15 15) u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2219,(R Z5788 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2916 57),Z6979,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4125 u86 86) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),(R Z5062 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u109 Z2429 109),Z6149,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7131,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4384 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),(R Z5273 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z6550,Z2649,Z2649⟩,⟨Z3505,(R (R Z7387 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R Z7663 u46 46),(R u68 Z170 68)⟩,⟨Z1195,Z4713,Z1195,Z1195⟩,⟨Z2055,Z5583,Z2055,Z2055⟩,⟨(R u117 Z2782 117),(R Z6835 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4056 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1471,(R (R Z5001 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z7026 u64 64) u128 128),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4170 u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1712,(R Z5112 u86 86),Z1712,Z1712⟩,⟨(R Z2476 u46 46),Z6238,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7159 u46 46),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z989 4),Z4494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R Z5360 u90 90),Z1937,Z1937⟩,⟨Z2678,Z6666,Z2678,Z2678⟩,⟨Z3568,(R (R Z7452 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7507,(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z4565 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R Z5397 u90 90),Z1973,Z1973⟩,⟨Z2707,(R Z6727 u46 46),Z2707,Z2707⟩⟩,⟨⟨Z228,Z3827,Z7743,Z228⟩,⟨Z1290,(R (R Z4923 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2079,Z5699,Z2079,Z2079⟩,⟨(R u117 Z2843 117),Z6888,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z456,(R (R Z4088 u15 15) u79 79),Z456,Z456⟩,⟨(R u14 Z1517 14),(R (R Z5024 u15 15) u79 79),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2292 u106 106),Z5990,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3011 57),Z7074,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z811,Z4250,Z811,Z811⟩,⟨Z1802,(R Z5174 u86 86),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7283 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1130,Z4600,Z1130,Z1130⟩,⟨Z2009,(R Z5417 u90 90),Z2009,Z2009⟩,⟨(R u53 Z2732 53),Z6764,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3861,(R (R Z7795 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u91 Z1379 91),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2157 u46 46),(R Z5773 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2895,Z6940,Z2895,Z2895⟩⟩,⟨⟨Z546,(R (R Z4110 u15 15) u79 79),Z546,Z546⟩,⟨(R u96 Z1588 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2377 109),Z6094,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3101 u123 123) u128 128),Z7107,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z887,(R Z4298 u90 90),Z887,Z887⟩,⟨(R u4 Z1836 4),(R Z5225 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z6425,Z2607,Z2607⟩,⟨Z3458,Z7348,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3730,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1166,Z4680,Z1166,Z1166⟩,⟨Z2032,Z5552,Z2032,Z2032⟩,⟨(R u53 Z2754 53),Z6801,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R (R Z7832 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4976 u15 15) u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2228,Z5802,Z2228,Z2228⟩,⟨(R u57 Z2921 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4141 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5076 u86 86) u90 90),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2435,Z6158,Z2435,Z2435⟩,⟨(R (R Z3206 u125 125) u128 128),Z7135,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4405,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),Z5302,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2663 u123 123),(R (R Z6566 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3528,(R (R Z7396 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3780,(R (R Z7677 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),Z4726,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,(R Z5667 u106 106),Z2059,Z2059⟩,⟨(R Z2805 u86 86),Z6846,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z387,(R (R (R Z4060 u15 15) u79 79) u90 90),Z387,Z387⟩,⟨Z1478,(R (R Z5006 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2255,Z5860,Z2255,Z2255⟩,⟨(R u57 Z2949 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4178 u86 86),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1735,(R Z5133 u86 86),Z1735,Z1735⟩,⟨Z2481,Z6258,Z2481,Z2481⟩,⟨Z3321,(R Z7168 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z1004 68),Z4501,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R Z5369 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2683,Z6682,Z2683,Z2683⟩,⟨Z3583,(R (R Z7467 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36436 ok36436)
