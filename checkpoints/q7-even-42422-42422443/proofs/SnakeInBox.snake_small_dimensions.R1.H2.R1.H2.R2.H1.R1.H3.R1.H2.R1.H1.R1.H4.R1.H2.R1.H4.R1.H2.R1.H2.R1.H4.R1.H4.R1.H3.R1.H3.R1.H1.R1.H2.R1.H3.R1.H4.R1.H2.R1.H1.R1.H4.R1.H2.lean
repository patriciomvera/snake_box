import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 7674692299359418548256) (lf 90117)) (node (lf 56628540153895) (lf 125351036895260) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386436) (lf 8486529206778466173004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 6125039685380314759180) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 102258473926661) (lf 7674692308155511570480) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 95665028251694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586579) (lf 1022405085738827788) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 693632412101591054) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 119855693643830) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8486421107193269551156) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 1022435873004388378) (lf 14564384921) (lf 14564384921)) (node (lf 2089213) (lf 6789194534027151147028) (lf 2089213) (lf 2089213))) (node (node (lf 981886983751221386) (lf 119854284357639) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103366442483872) (lf 1144037459110920246) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 120958896332860) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 8191291199919214952470) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138823) (lf 3391851) (lf 6789194542823244169252) (lf 1138823)) (node (lf 335911) (lf 1008918473160097820) (lf 335911) (lf 335911)) (node (lf 130306960629901) (lf 1008923971792142422) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 8191093036038052151308) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 126450682527751) (lf 990895284463042616) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 8043744282121173909550) (lf 11879702673) (lf 11879702673)) (node (lf 16443449541) (lf 1022405085873045518) (lf 16443449541) (lf 16443449541)) (node (lf 1040503) (lf 7674638246268285353998) (lf 1040503) (lf 1040503))) (node (node (lf 10182836929063844724740) (lf 918836587491065914) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716906541208) (lf 8486511179185817124916) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 1022435873407041568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 8191201126827155750932) (lf 3260681) (lf 3260681))) (node (node (lf 10805797015) (lf 1144037459715145824) (lf 10805797015) (lf 10805797015)) (node (lf 15369576645) (lf 9298077849736501100602) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 8191102050933888303130) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3375481) (lf 990906278237306916) (lf 1220741)) (node (lf 483371) (lf 119854284357660) (lf 483371) (lf 483371)) (node (lf 14966939791) (lf 9371954915616207143002) (lf 14966939791) (lf 14966939791)) (node (lf 17114718439) (lf 990893082486964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215997189164187654) (lf 963865986695086126) (lf 990906279847919676) (lf 1215997189164187654)) (node (lf 1482805) (lf 9371954891426951331886) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1022418280415428628) (lf 52232775720983) (lf 52232775720983)) (node (lf 729145) (lf 5903633724897170210836) (lf 729145) (lf 729145))) (node (node (lf 2214797335) (lf 1144016568994218042) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 981886979388424246) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 1022420480646676518) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 7674566193072293806102) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 139646903238768) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 8486511182484352008250) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 7969633027961332547596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 999883785980330010) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3408255) (lf 8191201136722760400934) (lf 598033)) (node (lf 4093943821) (lf 139646433361948) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192721) (lf 1135030259722092640) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 990906276626694156) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 981883683739484212) (lf 999920078051590232) (lf 3288604689)) (node (lf 103915996995733) (lf 98963563135028) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 1022431474689376278) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549853) (lf 6125039689778361270292) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 1008923970718318646) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 120958091026480) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 7674674279463350894614) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 98959670804508) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8412679180088710447180) (lf 1663051) (lf 1663051)) (node (lf 13282160192310947151912) (lf 6493929530858903093260) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3342673) (lf 7969741125347505913888) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3440993) (lf 936836688792502304) (lf 155655)) (node (lf 88859811120682653817520134) (lf 139646432886812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531337228) (lf 9298194953222417596492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958091) (lf 720652910354235404) (lf 1958091) (lf 1958091))) (node (node (lf 1138699) (lf 112155286536199) (lf 936845484885524528) (lf 1138699)) (node (lf 792729753094504590) (lf 7896044228741662457902) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728659) (lf 1022418279878557708) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 6789122473134578204686) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 123154362794038) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8043744285419708792884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 1022407286104293408) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 7674638249566820237332) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1026943867054456837) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144039658134208566) (lf 13624713411) (lf 13624713411)) (node (lf 15101305049) (lf 124807723647038) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8191147092427720228900) (lf 1335435)) (node (lf 3825606697) (lf 1135019264605519900) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1026938370301657174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 6789194529629104635916) (lf 893005) (lf 893005))) (node (node (lf 42333143965709) (lf 138546786828293) (lf 999900278654746680) (lf 42333143965709)) (node (lf 3959857203) (lf 963865985285799982) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 1022424877082640398) (lf 14832672917) (lf 14832672917)) (node (lf 8523800679) (lf 7969822180245194080270) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 981886982408585274) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 8486529193584326639668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977997) (lf 1022408385884373028) (lf 123709890977997) (lf 123709890977997)) (node (lf 3244301) (lf 999880487445446676) (lf 3244301) (lf 3244301))) (node (node (lf 14966595735) (lf 125353251962980) (lf 14966595735) (lf 14966595735)) (node (lf 12027664485213765386246) (lf 8412679170193105797178) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 1022439175700070488) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 990888685379911706) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122887) (lf 3473785) (lf 792724798043455526) (lf 122887)) (node (lf 3959775267) (lf 1035951066443415580) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159878) (lf 1035947768579670106) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 990895281510252556) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 1026916381478387758) (lf 999920076172542012) (lf 11745222795)) (node (lf 33538661834773) (lf 1035923579323858990) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 1022425976996937748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707))) (node (node (lf 3825410069) (lf 1008918475777507404) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 102262098051126) (lf 8389107771) (lf 8389107771)) (node (lf 123710025195735) (lf 1022431475763118118) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 8191093041535610290198) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164750401552) (lf 810743593928343580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 8486529196882861523002) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 990910675612794906) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 999890383050096678) (lf 79791760605869320014184452)) (node (lf 11068532859376584917004) (lf 7896017207143898185774) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 12396716473473078755344) (lf 9371981942711529554020) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 111830139851395718072385586) (lf 6051198666989325418510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 1035926879268028468) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 7896044232040197341236) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1130525562327777302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980353213) (lf 720657308400746516) (lf 16980353213) (lf 16980353213))) (node (node (lf 50029725442067) (lf 117656804786262) (lf 50029725442067) (lf 50029725442067)) (node (lf 1432213954964701238) (lf 1135024762163740726) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 2089183) (lf 1022420481854636088) (lf 2089183) (lf 2089183)) (node (lf 3326241) (lf 7674692293861860409366) (lf 3326241) (lf 3326241))) (node (node (lf 3557072931) (lf 981883680853491740) (lf 3557072931) (lf 3557072931)) (node (lf 1679563) (lf 9371909871923351961676) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 7969669056758351577100) (lf 892971) (lf 892971)) (node (lf 3178841) (lf 792721499508572192) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7969876233336327274528) (lf 548875)) (node (lf 8486285992611741450374) (lf 1008908577555300380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 9372081008709192351820) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 990879888347234316) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 119855827861532) (lf 8191237171017337569328) (lf 9597722763)) (node (lf 1071953480082833550) (lf 8486340039101441851438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569923) (lf 124803965501452) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 990879888481452046) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 126450682740743) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 9298122882434240004148) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844702937114) (lf 1022418281220735008) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293443) (lf 828743699457835028) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 1035951066443415559) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953832472922519257092) (lf 138546787516470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101272273) (lf 1022431477776384068) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 7674566195271317061658) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3482023) (lf 7674674287159932289060) (lf 1597603)) (node (lf 11879653543) (lf 1026938369496236060) (lf 11879653543) (lf 11879653543)) (node (lf 14027415695) (lf 9371981935014948159574) (lf 14027415695) (lf 14027415695)) (node (lf 138554371768524) (lf 7969786150348663422988) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 79174300680324) (lf 139646432673797) (lf 990910677626060856) (lf 79174300680324)) (node (lf 3959840803) (lf 8412697177994545545262) (lf 3959840803) (lf 3959840803)) (node (lf 990910679371776148) (lf 124809334865934) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798647) (lf 8191201123528620867598) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 1035930177802911802) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399648923) (lf 1035926877858742324) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 124805576114212) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 990910675210141716) (lf 3244303) (lf 3244303))) (node (node (lf 14966546575) (lf 126451354222597) (lf 14966546575) (lf 14966546575)) (node (lf 14430052551) (lf 9371909862027747311674) (lf 14430052551) (lf 14430052551)) (node (lf 130307497435301) (lf 5903597691702104670220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 846761396502233114) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1171591) (lf 3391869) (lf 828753595062485030) (lf 1171591)) (node (lf 11745452171) (lf 1035953265466703900) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065127054) (lf 1144034160576168026) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7583965233) (lf 120955674804236) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 120960775290942) (lf 1187857)) (node (lf 33538661720085) (lf 1144009971320356910) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 1022439171136667668) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 6493947549655459119124) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 112157702848517) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810909) (lf 981896874993221686) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 828759095103651888) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164750401552) (lf 963865983540641820) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 663625) (lf 1035930176393625658) (lf 663625) (lf 663625)) (node (lf 925799) (lf 6789068428839538032652) (lf 925799) (lf 925799)) (node (lf 3440973) (lf 6936714450018637217824) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646727) (lf 95666437472284) (lf 6936804530807277813808) (lf 1646727)) (node (lf 1433647) (lf 810743597954924590) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1135033558256975974) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 7969660050658608447502) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 98965107114036) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 8486340042399976734772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1022413882771505178) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 8191075026037589147668) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707979) (lf 1008926172358901850) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548473) (lf 1035947767908483126) (lf 1548473) (lf 1548473)) (node (lf 53332689952801) (lf 1022435875017654328) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 972859988790198294) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436579) (lf 98963563118620) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 981896876469731404) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 6125012663782550487052) (lf 909355) (lf 909355)) (node (lf 3342681) (lf 990888685782564896) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 990906277968871456) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1135009369000722460) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 9298140915524447191126) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 7231862344203410636812) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 123154362794012) (lf 999920075367235632) (lf 10403045515)) (node (lf 3288719377) (lf 7896125293534955274286) (lf 3288719377) (lf 3288719377)) (node (lf 14832787653) (lf 1022435872064864268) (lf 14832787653) (lf 14832787653)) (node (lf 2007269) (lf 7969741115451901263886) (lf 2007269) (lf 2007269))) (node (node (lf 29139004465171) (lf 9060614198) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639449) (lf 8486484157588052852788) (lf 3825639449) (lf 3825639449)) (node (lf 122610379350171) (lf 1022424878290599968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 846758097967349780) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 123154362925152) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125907840311491) (lf 8043699252721969889338) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 8191093043734633545754) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3473779) (lf 7969840206738331500580) (lf 172037)) (node (lf 12416589993) (lf 1144031961552699420) (lf 12416589993) (lf 12416589993)) (node (lf 16040845521) (lf 8412724223781565628506) (lf 16040845521) (lf 16040845521)) (node (lf 7584210991) (lf 828739301411323916) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 837765192095219717) (lf 972880879511126076) (lf 1171471)) (node (lf 12148170899) (lf 9371927869829187059758) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854576788) (lf 1022405086275698708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577781975) (lf 7969885230639977381902) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 102262098051079) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 1144013269855240244) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1826911) (lf 124809335046180) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6125039690877872898070) (lf 3178773) (lf 3178773))) (node (node (lf 122056529363094) (lf 1144040757645852677) (lf 122056529363094) (lf 122056529363094)) (node (lf 127008023044291) (lf 981886980865081402) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 6789041407241773760524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 8191201130125690634266) (lf 3195205) (lf 3195205)))) (node (node (node (lf 139271) (lf 3506557) (lf 846767993571999782) (lf 139271)) (node (lf 2885984269) (lf 126451354222620) (lf 2885984269) (lf 2885984269)) (node (lf 62127843418185) (lf 9371972933313251541088) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 7674737324360576057356) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 990910678565584966) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 963869282075590708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1022413882503069718) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 7674539170375017906196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 981902375437156438) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 112157702848566) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 1022424879364341808) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 6936768487716607623190) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 1035923578652311580) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1144016568390123578) (lf 14564270279) (lf 14564270279)) (node (lf 827465) (lf 7674512144379207122956) (lf 827465) (lf 827465)) (node (lf 3178833) (lf 990882088712699936) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 98965106622492) (lf 8191183127821809025072) (lf 1646725)) (node (lf 34637770711055) (lf 981880382318624814) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1022395190134030348) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8191029986742780477454) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 1144013270459334708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772796951) (lf 7896125296833490157620) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288969) (lf 124804905025562) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 990882087907393556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698111123) (lf 1035947769988956250) (lf 14698111123) (lf 14698111123)) (node (lf 12416589985) (lf 1026943867054456886) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457250336) (lf 1022425979681292348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391789) (lf 990900779739562006) (lf 3391789) (lf 3391789))) (node (node (lf 8412526037914533249156) (lf 112155286749212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 8486511192379956658252) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 693631312589963276) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 7969822190140798730272) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7969840204539308245024) (lf 155653)) (node (lf 56628540203047) (lf 126450682740764) (lf 56628540203047) (lf 56628540203047)) (node (lf 12248998395249496195084) (lf 1026932872743518284) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 102263641554972) (lf 7969840213335401267248) (lf 1646745)) (node (lf 97318524477583) (lf 1135002771930923054) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022407284762116108) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 990876589946519566) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 123151745204229) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 918833287546896436) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272217) (lf 124809334964250) (lf 15101272217) (lf 15101272217)) (node (lf 2089185) (lf 6936768486617095995412) (lf 2089185) (lf 2089185))) (node (node (lf 18143888236565) (lf 119855828041818) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 124809335242812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457327) (lf 990910675344359446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204359) (lf 3457387) (lf 6936768495413189017636) (lf 1204359)) (node (lf 3288670245) (lf 1026932871938015260) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 9298167937122211463254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893029) (lf 747674508118507532) (lf 893029) (lf 893029))) (node (node (lf 1155085) (lf 126452897726492) (lf 8191201146618365050936) (lf 1155085)) (node (lf 97318457376912) (lf 8265105211006091182126) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564237461) (lf 1022407284896333838) (lf 14564237461) (lf 14564237461)) (node (lf 974951) (lf 990888684574605326) (lf 974951) (lf 974951))) (node (node (lf 10182836931263069331460) (lf 918836587625283642) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 1008905280094470196) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 124809335013408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 936830091722735636) (lf 3293449) (lf 3293449))) (node (node (lf 10805797007) (lf 1035953265466703877) (lf 10805797007) (lf 10805797007)) (node (lf 15369609413) (lf 9371864826031473524794) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 124809335406672) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 6936768489915630878746) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3408249) (lf 990910676283883556) (lf 1351813)) (node (lf 3154468899) (lf 1135026961187029020) (lf 3154468899) (lf 3154468899)) (node (lf 14966907023) (lf 8486529214475047567450) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 846753699920838668) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387275) (lf 963865983540641799) (lf 8191291220809935880252) (lf 96216999387275)) (node (lf 33538930286643) (lf 8486529190285791756334) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 846758100450377748) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 6789077440436839301140) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410071) (lf 963882479369502796) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504349) (lf 1008908577555300406) (lf 33539064504349) (lf 33539064504349)) (node (lf 1576312652513886294) (lf 137999849865254) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326229) (lf 7969714098252183502870) (lf 3326229) (lf 3326229))) (node (node (lf 53328528777241) (lf 139646433361927) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 1008908578629353530) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846534) (lf 990869992742436876) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211591) (lf 990899680496353306) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335897) (lf 3441023) (lf 936839987327385638) (lf 335897)) (node (lf 7315169293) (lf 1144052852273938460) (lf 7315169293) (lf 7315169293)) (node (lf 12396716473473078755400) (lf 1144037459111051360) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 811091) (lf 990910674673270796) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1008905281503756340) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 1135006070465806388) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1022435872735952918) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549821) (lf 6493974571253223391252) (lf 16980549821) (lf 16980549821))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 1026938369496236086) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 124809335144496) (lf 17114587351) (lf 17114587351)) (node (lf 3211553) (lf 7969822184643240591382) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 837768490630152220) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 8486466156383682871372) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 6936651388628737638412) (lf 909421) (lf 909421)) (node (lf 3408215) (lf 990883188224344096) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 972865486348337184) (lf 548871)) (node (lf 96218610196643) (lf 918836583665713180) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082885) (lf 9371981929517390020684) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 7305631306099873546252) (lf 1958059) (lf 1958059))) (node (node (lf 1006739467) (lf 112159246352412) (lf 120958090723376) (lf 1006739467)) (node (lf 1071953480082866342) (lf 8043618181331607306286) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698602707) (lf 846753702403866636) (lf 14698602707) (lf 14698602707)) (node (lf 958517) (lf 7305631307199385174030) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 125353251864630) (lf 10403111059) (lf 10403111059)) (node (lf 93696104703966975552176150) (lf 8265105214304626065460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 50033349713947) (lf 1022408385615937568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 990888684977258516) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 1026943869269082208) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 126451354222646) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 15235514430) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 6789122479731647971354) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3375473) (lf 6936804524210208047140) (lf 1597579)) (node (lf 401449) (lf 1144026463994478620) (lf 401449) (lf 401449)) (node (lf 8707854107422429315212) (lf 9371972927815693402198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 6936768482219049484300) (lf 16980484325) (lf 16980484325))) (node (node (lf 5167521805) (lf 138547391594524) (lf 7674728341350577111096) (lf 5167521805)) (node (lf 3557187603) (lf 9298122879135705120814) (lf 3557187603) (lf 3557187603)) (node (lf 16443482261) (lf 1022425976594284558) (lf 16443482261) (lf 16443482261)) (node (lf 8523800663) (lf 846754799432466446) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1008908580172857402) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1026919678603984948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 1022413883442593828) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 14966595727) (lf 1135032459349426276) (lf 14966595727) (lf 14966595727)) (node (lf 12027736542807803314182) (lf 8486466146488078221370) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 122060555444318) (lf 7315693637) (lf 7315693637)) (node (lf 3162431) (lf 828746997992718362) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 3187075) (lf 990888686185218086) (lf 188423)) (node (lf 3959775243) (lf 123152819290140) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 9298194960918998990938) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 8191201122429109239820) (lf 1958063) (lf 1958063))) (node (node (lf 1171595) (lf 1035923578652311557) (lf 972885277557686334) (lf 1171595)) (node (lf 33538930286629) (lf 9298194936729743179822) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022431474555158548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 990874391325884436) (lf 1007675) (lf 1007675))) (node (node (lf 5972893717) (lf 1026932871938015237) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 1135009369000722486) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321435) (lf 1022435873809694758) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 6789149499130388987926) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455658008) (lf 95661135872028) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5973286981) (lf 1026922977138868282) (lf 5973286981) (lf 5973286981)) (node (lf 7584145509) (lf 6051198665889813790732) (lf 7584145509) (lf 7584145509)) (node (lf 3342663) (lf 999920073890840602) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 119855693643783) (lf 990910676418101286) (lf 1187975)) (node (lf 11068532865974057385996) (lf 8043591159733843034158) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12396716473473078722576) (lf 1135032458745348196) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 6124985643284297842702) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 98963563118597) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 8043618184630142189620) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 1022405086678351898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104127525053) (lf 7674566191972782178324) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 50029725442059) (lf 1135024762902249558) (lf 50029725442059) (lf 50029725442059)) (node (lf 1432213954964668462) (lf 1144031961552699446) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1843297) (lf 1022424879901212728) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 990895282181341206) (lf 3195173) (lf 3195173))) (node (node (lf 6778429477) (lf 1008905279020367900) (lf 6778429477) (lf 6778429477)) (node (lf 13758980291) (lf 8265123241897275113548) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 990874390789013516) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 7231916398394055458848) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 7674737335355692335136) (lf 286739)) (node (lf 1035920284480454790) (lf 1026922976333217820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 8412697199984778100822) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 8191075021639542636556) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 123151744991237) (lf 7674737344151785357360) (lf 10403029131)) (node (lf 1071952929991475342) (lf 837765195719196718) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 6936714440123032567822) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 7516635141) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 9371909858729212428340) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 1022420480244023328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3416479) (lf 7674674278363839266836) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477261) (lf 1035951068658057312) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 139646433361974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709622460577) (lf 1022435875822960708) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 7969714100451206758426) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 990893084097576996) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1035945568885194780) (lf 12416524455) (lf 12416524455)) (node (lf 14966988999) (lf 1135024762163953750) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 990888684440387596) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 139646432673799) (lf 999920075904106552) (lf 918813498284261508)) (node (lf 3959840787) (lf 8486484154289517969454) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269854691476) (lf 1022399588717477908) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 120955809021966) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 1035930177937129530) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916399583387) (lf 9298194940028278063156) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1022424878559035428) (lf 16980386013) (lf 16980386013)) (node (lf 3260687) (lf 999920073488187412) (lf 3260687) (lf 3260687))) (node (node (lf 14966513807) (lf 126452763590758) (lf 14966513807) (lf 14966513807)) (node (lf 127008023060679) (lf 8265123232001670463546) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260036) (lf 6051171644292049518604) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 7674692296060883664922) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7674674288259443916838) (lf 1237127)) (node (lf 12550758563) (lf 125351842578460) (lf 12550758563) (lf 12550758563)) (node (lf 1071978770662473870) (lf 9372081016405773746266) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510795824) (lf 999876089398935564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 1135002772669693998) (lf 999917870841004094) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 9372080992216517935150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 1022401787874983958) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 6789095454835348815892) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 112159112429644) (lf 10268893333) (lf 10268893333)) (node (lf 8389107741) (lf 1008918473160097846) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 1022418282294476848) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 7969741119849947774998) (lf 3195163) (lf 3195163))) (node (node (lf 1319065) (lf 981880382318559260) (lf 1319065) (lf 1319065)) (node (lf 729161) (lf 9298194943326812946490) (lf 729161) (lf 729161)) (node (lf 843849) (lf 6936642381429482881036) (lf 843849) (lf 843849)) (node (lf 3457357) (lf 738678303980027936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 95666571690012) (lf 828759092620623920) (lf 1187973)) (node (lf 34637904994343) (lf 9297969756748374245422) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206729) (lf 1144040757645934694) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 990873291411587086) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1135006071070359604) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 837768494254080052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1022418280818081818) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529118) (lf 6493992585651732906004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10404224881745549475850) (lf 1026940570734198874) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685025441) (lf 119854284357686) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 124809335210040) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 120956345892886) (lf 3227943) (lf 3227943))) (node (node (lf 125906229469349) (lf 1135006070465789980) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794251) (lf 9298140910026889052236) (lf 1794251) (lf 1794251)) (node (lf 811083) (lf 6493947545257412608012) (lf 811083) (lf 811083)) (node (lf 3359067) (lf 6936804522011184791584) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 990910676015448096) (lf 1138821)) (node (lf 2751782949) (lf 1144016568389681180) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 9371927891819419615318) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 7674584201973245181964) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 125351036682247) (lf 846777889176649784) (lf 13624270987)) (node (lf 7583703087) (lf 8043699246124900122670) (lf 7583703087) (lf 7583703087)) (node (lf 14832787605) (lf 124809334849548) (lf 14832787605) (lf 14832787605)) (node (lf 16443547829) (lf 990883187016384526) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 138547391594550) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 981883682330198068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 1022425977802244128) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 7674692292762348781588) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 1135030259721961477) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369543875) (lf 8265060181606887161914) (lf 15369543875) (lf 15369543875)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3227961) (lf 6494001596149522546714) (lf 3227961) (lf 3227961)))) (node (node (node (lf 303109) (lf 3506547) (lf 990895283120865316) (lf 303109)) (node (lf 828759099802173604) (lf 1008926169741606940) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966988943) (lf 8486511200076538052698) (lf 14966988943) (lf 14966988943)) (node (lf 8523735143) (lf 7231952416195958210572) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215980696489771014) (lf 837765192095219719) (lf 120958896029756) (lf 1215980696489771014)) (node (lf 12550824099) (lf 8486511175887282241582) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 139654554501334) (lf 990900779202691086) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963853893275631750) (lf 102263641997370) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 9372080995515052818484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1022439172210409508) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))) (node (node (lf 122056529363086) (lf 138546787516421) (lf 122056529363086) (lf 122056529363086)) (node (lf 15503909063) (lf 9298140900131284402234) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 6936615359831718608908) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 936833390257618970) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598023) (lf 3539325) (lf 7674692302657953431590) (lf 598023)) (node (lf 4094042149) (lf 1135033558256893980) (lf 4094042149) (lf 4094042149)) (node (lf 62128917192781) (lf 1035951067114553440) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 7969885229540465754124) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 999920076843630662) (lf 2214731789)) (node (lf 101716973740197) (lf 981883680853508148) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022418280549646358) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 7969687075554907602964) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780629) (lf 1008923973201428566) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 1135019264605519926) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1022425978875985968) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 7231916392896497319958) (lf 3473693) (lf 3473693))) (node (node (lf 11208532131) (lf 95665028186140) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 9372080998813587701818) (lf 14027399365) (lf 14027399365)) (node (lf 827433) (lf 7969660049559096819724) (lf 827433) (lf 827433)) (node (lf 3211601) (lf 6494001599448057430048) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253521) (lf 3624108037) (lf 846773491130138672) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 1008901980485500974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 6125012664882062114830) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 8043699249423435006004) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1022424877887946778) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783983) (lf 747678906165018644) (lf 17114783983) (lf 17114783983))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 1515697) (lf 1035951066443415606) (lf 1515697) (lf 1515697)) (node (lf 1585320401054597152) (lf 936852083230507068) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440941) (lf 8191246163922941165590) (lf 3440941) (lf 3440941))) (node (node (lf 1026919682161262724) (lf 117653515976732) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1008918474234003532) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 7674539165976971395084) (lf 1958125) (lf 1958125)) (node (lf 3490139) (lf 990893083829141536) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 990895282852429856) (lf 548869)) (node (lf 88858040197222780681601030) (lf 7516635164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 9371972922318135263308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 6789122472035066576908) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 112155286536197) (lf 990895283926171696) (lf 1646761)) (node (lf 96218744414351) (lf 1144009971319881774) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794259) (lf 1022408384273760268) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 6125039686479826386958) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 123154228576310) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9298077846437966217268) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 138003474497562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072801) (lf 792714902438805524) (lf 2072801) (lf 2072801))) (node (node (lf 18143888236557) (lf 1135026961925505114) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 125351842578486) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 138003474776124) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522863) (lf 999920073622405142) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597575) (lf 3506539) (lf 7969786163542802956324) (lf 1597575)) (node (lf 3825541157) (lf 1035940071326973980) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 7674593209172499939340) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946263563) (lf 7516422151) (lf 936849882932035640) (lf 1946263563)) (node (lf 1466419) (lf 8412679163596036030510) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1022413881966198798) (lf 16443449493) (lf 16443449493)) (node (lf 974935) (lf 8191147080333092323342) (lf 974935) (lf 974935))) (node (node (lf 12147925139) (lf 963872583764852794) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399003) (lf 9298167918430513791028) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 138003474546720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 972858889278570516) (lf 3326217) (lf 3326217))) (node (node (lf 14966595739) (lf 1035953267547095140) (lf 14966595739) (lf 14966595739)) (node (lf 8412634141899923931268) (lf 8043744288718243676218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022439175163199568) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 792718200973688858) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3424633) (lf 6789194543922755797030) (lf 1613957)) (node (lf 3959808043) (lf 1144034160575987740) (lf 3959808043) (lf 3959808043)) (node (lf 16040648847) (lf 1026940569324912730) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 981880382318559237) (lf 990910677894496316) (lf 11745239183)) (node (lf 31339638579237) (lf 1026916380069101614) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 1022420479438716948) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 6936651393026784149524) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 963882479503720524) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1026922976333217846) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576329145255452762) (lf 1022424878693253158) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3162391) (lf 990879889018322966) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777233) (lf 139647037456496) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286983) (lf 9298167921729048674362) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365720846502) (lf 5534689831825006821388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 990900780007997466) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3473791) (lf 972868784883220518) (lf 598041)) (node (lf 11068316686594471133196) (lf 810743594062610478) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12396644407632368042000) (lf 9372081019704308629600) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 999920072951316492) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 1144013269854765108) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 124809334931478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980484317) (lf 6789122476433113088020) (lf 16980484317) (lf 16980484317))) (node (node (lf 14564139161) (lf 117656670568534) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 1035945568885194806) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827031) (lf 1022439173015715888) (lf 1827031) (lf 1827031)) (node (lf 3244321) (lf 990893083158052886) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 918833285130780700) (lf 12013887651) (lf 12013887651)) (node (lf 6107521091) (lf 963882477960216652) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 675616914080448524) (lf 893027) (lf 893027)) (node (lf 3424599) (lf 6789194540624220913696) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 120957016981536) (lf 155659)) (node (lf 127005338427555) (lf 963872580610506780) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 1135019264605814860) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 7674566187574735667212) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 117656804573212) (lf 999895880608235568) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 8264979110216524578862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022420478901846028) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7674566188674247294990) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 126450682740741) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8486466143189543338036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002698) (lf 1022413883174158368) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 8191147083631627206676) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 1035951066443415557) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 1135033558256894006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 122052435230782) (lf 15101305041) (lf 15101305041)) (node (lf 3309873) (lf 6936696432321592819738) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3408241) (lf 828752495550857252) (lf 1335443)) (node (lf 466985) (lf 981902372551442460) (lf 466985) (lf 466985)) (node (lf 8707854109071898083468) (lf 1035945569556414550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 792710504392294412) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167620109) (lf 138546786828295) (lf 7969876246530466807864) (lf 5167620109)) (node (lf 3959873587) (lf 9371909855430677545006) (lf 3959873587) (lf 3959873587)) (node (lf 16443285653) (lf 1022431474152505358) (lf 16443285653) (lf 16443285653)) (node (lf 8523800631) (lf 7674692289463813898254) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 1026922978548154426) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 9298185932829023305780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 1022418281489170468) (lf 16980353243) (lf 16980353243)) (node (lf 3162383) (lf 990899680093700116) (lf 3162383) (lf 3162383))) (node (node (lf 10403111055) (lf 1144039658604183652) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 963872582355566650) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 124809469722718) (lf 6778560549) (lf 6778560549)) (node (lf 3211583) (lf 990893083426488346) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3219847) (lf 8191147093527231856678) (lf 319495)) (node (lf 11745452195) (lf 1135030259721961500) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074081079438) (lf 9371981937213971415130) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584210993) (lf 936825693676224524) (lf 7584210993) (lf 7584210993))) (node (node (lf 11745222795) (lf 95666438012974) (lf 120959567183934) (lf 11745222795)) (node (lf 33538930286613) (lf 9371981913024715604014) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 1022435872601735188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 5903651739295679725588) (lf 2072827) (lf 2072827))) (node (node (lf 3825475609) (lf 1026932874152804428) (lf 3825475609) (lf 3825475609)) (node (lf 4094074909) (lf 1144016568389681206) (lf 4094074909) (lf 4094074909)) (node (lf 15101321435) (lf 124809335062566) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 6936723451720333836310) (lf 3293463) (lf 3293463))) (node (node (lf 1297089471455658000) (lf 837765192095219740) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 598085) (lf 9298185936127558189114) (lf 598085) (lf 598085)) (node (lf 843877) (lf 6124985642184786214924) (lf 843877) (lf 843877)) (node (lf 3375437) (lf 6493992592248802672672) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 125353386082309) (lf 8191327237512327004198) (lf 1253511)) (node (lf 11068532865973654683660) (lf 8264952088618760306734) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 101553901350691461164236816) (lf 1144039658134306916) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 6789068429939049660430) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 98964972896308) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 8264979113515059462196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1022407285701640218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 7969714097152671875092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 50031738724379) (lf 1144031962157006934) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090993) (lf 1008926169741606966) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 1022425979412856888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 8191201127926667378710) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1026919677798285340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 8412697194487219961932) (lf 14698520779) (lf 14698520779)) (node (lf 1007727) (lf 8191029985643268849676) (lf 1007727) (lf 1007727)) (node (lf 3277145) (lf 7674638256163890004000) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 990900780410650656) (lf 548883)) (node (lf 1035923583082487942) (lf 1035930175722176540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724033677) (lf 8486484176279750525014) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 6789140486433576091660) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 123154228576284) (lf 990906279042613296) (lf 11476770955)) (node (lf 1450033) (lf 9297996778346138517550) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 1022425976460066828) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 6936723447322287325198) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 8926396470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 8265123228703135580212) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825607806998102042) (lf 87967574507552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))) (node (node (lf 33537050976269) (lf 123154228707424) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755716) (lf 1144052852273938486) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101272225) (lf 124809335308356) (lf 15101272225) (lf 15101272225)) (node (lf 3424567) (lf 990879889286758426) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3359091) (lf 846766894060372004) (lf 1089541)) (node (lf 11879653541) (lf 117655261069340) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 1144031961552912470) (lf 16040730823) (lf 16040730823)) (node (lf 7584211047) (lf 8191147079233580695564) (lf 7584211047) (lf 7584211047))) (node (node (lf 112159649513604) (lf 139647037456412) (lf 882808885621538876) (lf 112159649513604)) (node (lf 12550840499) (lf 981880383795314734) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070428668052) (lf 1022401787740766228) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783975) (lf 999877188910563342) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238822162438) (lf 102262098051077) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126003273486450858) (lf 9371981916323250487348) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353229) (lf 1022425978070679588) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 693636810148102166) (lf 3293455) (lf 3293455))) (node (node (lf 87971266216078) (lf 126452897808486) (lf 87971266216078) (lf 87971266216078)) (node (lf 14430036163) (lf 8412697184591615311930) (lf 14430036163) (lf 14430036163)) (node (lf 1099008066820260004) (lf 6124958620587021942796) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 7969840201240773361690) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3441021) (lf 990893084231794726) (lf 1368199)) (node (lf 12550758539) (lf 1135032458745249820) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 8486529217773582450784) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 7969876222341210996748) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1144009971319816197) (lf 122060555403326) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 837768490630168628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1022405086409916438) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 6936669407425293664276) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 112157702848519) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 1026932871938015286) (lf 12685107381) (lf 12685107381)) (node (lf 1843423) (lf 1022420481317765168) (lf 1843423) (lf 1843423)) (node (lf 3244315) (lf 990883187553255446) (lf 3244315) (lf 3244315))) (node (node (lf 1319057) (lf 1008901980485435420) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 9371981919621785370682) (lf 13490512069) (lf 13490512069)) (node (lf 843817) (lf 666609714825691148) (lf 843817) (lf 843817)) (node (lf 3490125) (lf 7674584212968361459744) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 98964972404764) (lf 7231952435987167510576) (lf 1253509)) (node (lf 26941189316623) (lf 9371756733043346669614) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 9372081023002843512934) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 5903633721598635327502) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1144013269854748677) (lf 14027071633) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 9297996781644673400884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 846761398985261082) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902529086) (lf 6789140490831622602772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368996933625331722) (lf 1026940570868416602) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548465) (lf 1135026961187029046) (lf 1548465) (lf 1548465)) (node (lf 1585320401457315920) (lf 882808887701962812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 999881586957074454) (lf 3309863) (lf 3309863))) (node (node (lf 810740302977712260) (lf 1144013269854748700) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663115) (lf 9371927886321861476428) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 6789095450437302304780) (lf 811051) (lf 811051)) (node (lf 3391835) (lf 828750296527601696) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 999920074293493792) (lf 1204357)) (node (lf 3288670247) (lf 963882476215304220) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629957) (lf 8412724221582542372950) (lf 130306960629957) (lf 130306960629957)) (node (lf 925805) (lf 7969732107153134878732) (lf 925805) (lf 925805))) (node (node (lf 11476885643) (lf 125353386082332) (lf 7674692312553558081592) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 918829989012013102) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832836805) (lf 138003474382860) (lf 14832836805) (lf 14832836805)) (node (lf 2007221) (lf 8191102044336818536462) (lf 2007221) (lf 2007221))) (node (node (lf 83417800140907063963435012) (lf 138547525812278) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 9298140896832749518900) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1022431475360464928) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7969840197942238478356) (lf 3211529) (lf 3211529))) (node (node (lf 10478020865789331144716) (lf 1135030260326170720) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758963909) (lf 8486421110491804434490) (lf 13758963909) (lf 13758963909)) (node (lf 811075) (lf 124809335324742) (lf 811075) (lf 811075)) (node (lf 3309881) (lf 747682204699901978) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3539315) (lf 8191201135623248773156) (lf 565253)) (node (lf 1400875) (lf 1026940568519524380) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 1008926170815397978) (lf 16040730767) (lf 16040730767)) (node (lf 7449927727) (lf 7674674273965792755724) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 837765197262700590) (lf 999902477678002236) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 1008901981559586862) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 1022408384810631188) (lf 52232775721043) (lf 52232775721043)) (node (lf 958553) (lf 990906276760911886) (lf 958553) (lf 958553))) (node (node (lf 1253401) (lf 1135009369605242938) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 918836583665713206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 1022413883576811558) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 6789122477532624715798) (lf 3227925) (lf 3227925))) (node (node (lf 122056529330318) (lf 138547391594608) (lf 122056529330318) (lf 122056529330318)) (node (lf 8486466154191170060422) (lf 9371927876426256826426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 639588117061419020) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 972862187813453850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204817) (lf 3359103) (lf 7969840207837843128358) (lf 204817)) (node (lf 3288637453) (lf 1144040757645852700) (lf 3288637453) (lf 3288637453)) (node (lf 62127843418129) (lf 9298194964217533874272) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 990900779068473356) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 918833289090400308) (lf 990910679236673616) (lf 3288473613)) (node (lf 101716973740181) (lf 1008905279020384308) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1022424877619511318) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 990876590349172756) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393365) (lf 1008923973335646294) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 1144026463994478646) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587355) (lf 1022431476434206768) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 8191147084731138834454) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 1135002771930857500) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 8043744298613848326220) (lf 14564270277) (lf 14564270277)) (node (lf 925769) (lf 990873291277369356) (lf 925769) (lf 925769)) (node (lf 3244369) (lf 6789149504627947126816) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384593) (lf 8925921308) (lf 7231970450385677025328) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 1026916379263418414) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839151171) (lf 1022399588180606988) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 102263641554998) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 8265060178308352278580) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 1022425977399590938) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678942) (lf 7674593213570546450452) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14698111115) (lf 119854284357637) (lf 14698111115) (lf 14698111115)) (node (lf 1515681) (lf 123152819290166) (lf 1515681) (lf 1515681)) (node (lf 15101321437) (lf 1022431477239513148) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 7969930271034297679894) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682362613892) (lf 119852807667740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388921869) (lf 9298167931624653324364) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 7969687071156861091852) (lf 1941731) (lf 1941731)) (node (lf 3539291) (lf 846764695037116448) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 8191201133424225517600) (lf 90119)) (node (lf 88859811084653856798556166) (lf 138546787041308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 1035940071998275660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 6936696424625011425292) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 112159112134684) (lf 8191201142220318539824) (lf 7379454317793767374980)) (node (lf 131403384938639) (lf 7527109347266800336942) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1022413881831981068) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 6493974567954688507918) (lf 1024117) (lf 1024117))) (node (node (lf 12013707411) (lf 123151745204231) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9371864822732938641460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1022439171539320858) (lf 1794139) (lf 1794139)) (node (lf 17047716064) (lf 7231916391796985692180) (lf 17047716064) (lf 17047716064))) (node (node (lf 33537319477275) (lf 1144034161180262490) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 1135032458745249846) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 1022439173821022268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 6125039693076896153626) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3539307) (lf 990888686051000356) (lf 1204363)) (node (lf 335909) (lf 112157702848540) (lf 335909) (lf 335909)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1024109) (lf 990883186882166796) (lf 1024109) (lf 1024109))) (node (node (lf 1946296333) (lf 9060614172) (lf 120958627594296) (lf 1946296333)) (node (lf 3691421747) (lf 8486466139891008454702) (lf 3691421747) (lf 3691421747)) (node (lf 16443482309) (lf 1022418280012775438) (lf 16443482309) (lf 16443482309)) (node (lf 974903) (lf 7674674275065304383502) (lf 974903) (lf 974903))) (node (node (lf 12147957909) (lf 963872583899070522) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 9371954894725486215220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 1022439171941974048) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 120956211675156) (lf 3195149) (lf 3195149))) (node (node (lf 10805764239) (lf 1035953267681312868) (lf 10805764239) (lf 10805764239)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 124809335472216) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 7674638252865355120666) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 6936768496512700645414) (lf 1105927)) (node (lf 3154468875) (lf 1026943867054456860) (lf 3154468875) (lf 3154468875)) (node (lf 16040845455) (lf 9371972930014716657754) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 7969840193544191967244) (lf 2089199) (lf 2089199))) (node (node (lf 1187983) (lf 981880385204600878) (lf 8191327249606954909756) (lf 1187983)) (node (lf 31339638579221) (lf 9371972905825460846638) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 1022424877485293588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7674521155976508391444) (lf 1040507) (lf 1040507))) (node (node (lf 2214797333) (lf 981896877879017548) (lf 2214797333) (lf 2214797333)) (node (lf 4094124061) (lf 1035930175722176566) (lf 4094124061) (lf 4094124061)) (node (lf 1576329145255452758) (lf 1022425978204897318) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3211543) (lf 6789140491931134230550) (lf 3211543) (lf 3211543))) (node (node (lf 1297054836503805968) (lf 1144052852877934716) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 598087) (lf 9371954898024021098554) (lf 598087) (lf 598087)) (node (lf 1071983720075411622) (lf 5682263784414951669772) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260743) (lf 990906277566218266) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3506559) (lf 120957419634726) (lf 598057)) (node (lf 11068532865974057386020) (lf 6862999539014284247086) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 12396716465226405969936) (lf 9298194966416557129828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 5903624714399380570126) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 1035926877187244037) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 7527109350565335220276) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1022439171270885398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980484285) (lf 6936696429023057936404) (lf 16980484285) (lf 16980484285))) (node (node (lf 1269787) (lf 117655261069319) (lf 1269787) (lf 1269787)) (node (lf 1432179320012849198) (lf 117655261069366) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114587351) (lf 846777891659677752) (lf 17114587351) (lf 17114587351)) (node (lf 3277089) (lf 846759197478977558) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 963869282075574300) (lf 1351717) (lf 1351717)) (node (lf 6107521035) (lf 9298122895628379537484) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 7674521151578461880332) (lf 893003) (lf 893003)) (node (lf 3490135) (lf 6936768493214165762080) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7674728328156437577760) (lf 286731)) (node (lf 783718705347707014) (lf 981886979388424220) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 1144026463994773580) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 7969714092754625363980) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 119855693643804) (lf 7674728336952530599984) (lf 1812062219)) (node (lf 1071953480082866318) (lf 8412553062806469427246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134419) (lf 76972458229772) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 7969714093854136991758) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 126452763508790) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 828750299010629664) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 6936804515414115024916) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1035951068523839584) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1144040757645852726) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 1022425980218163268) (lf 15101304993) (lf 15101304993)) (node (lf 3424565) (lf 720660606935629850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3457393) (lf 7231952429390097743908) (lf 1597587)) (node (lf 11342766245) (lf 1008923970718318620) (lf 11342766245) (lf 11342766245)) (node (lf 14027415751) (lf 9298194958719975735382) (lf 14027415751) (lf 14027415751)) (node (lf 16980484301) (lf 7674638245168773726220) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 138547525812252) (lf 990906279579484216) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 8265123225404600696878) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854691524) (lf 1022435872199081998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798679) (lf 990895281644470286) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 1026922978682372154) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 9371972909123995729972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766861) (lf 1022420480512458788) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211535) (lf 990906277163565076) (lf 3211535) (lf 3211535))) (node (node (lf 14966546583) (lf 1144039658738401380) (lf 14966546583) (lf 14966546583)) (node (lf 12027736550504451858438) (lf 9298122885732774887482) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076771388835266596) (lf 5460875833932270125068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 8191183115727181119514) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3375485) (lf 6936804525309719674918) (lf 581639)) (node (lf 12550791339) (lf 1144037459110920220) (lf 12550791339) (lf 12550791339)) (node (lf 1071978771065159822) (lf 1135026961187209306) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856716849) (lf 972854491232059404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433743) (lf 95665028186119) (lf 120960238354494) (lf 1433743)) (node (lf 31339638464533) (lf 1135002771931398190) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 124809334915092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089211) (lf 6125012668180596998164) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 1035940071326973957) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 963882476215304246) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1022439172344627238) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455625232) (lf 918829986595848220) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 6913040425) (lf 6493920523659648335884) (lf 6913040425) (lf 6913040425)) (node (lf 3391821) (lf 6789140497428692369440) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 999920074696146982) (lf 1384583)) (node (lf 11068532865974057336844) (lf 8486313017503677579310) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15101206733) (lf 9372081021903331885156) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 666610814337318926) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 98963563118599) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 8412553066105004310580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1022408385213284378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 990879888884105236) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 1008926172224684122) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090977) (lf 1026940568519524406) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018337) (lf 1022431476971077688) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 936831191234363414) (lf 3260709) (lf 3260709))) (node (node (lf 99517145063587) (lf 1035926877187244060) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980235) (lf 8486484170782192386124) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 5903651734897633214476) (lf 909387) (lf 909387)) (node (lf 3293529) (lf 7969786161343779700768) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7969930276531855818784) (lf 548899)) (node (lf 1035923583015338118) (lf 102262098051100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960662733) (lf 981902374027870294) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 6936714439023520940044) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 123151744991239) (lf 990910677089189936) (lf 13624254603)) (node (lf 3288719401) (lf 9371783754641110941742) (lf 3288719401) (lf 3288719401)) (node (lf 14564352149) (lf 1022431474018287628) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 7305658328797149446158) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 7516635143) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 8412697181293080428596) (lf 3825655833) (lf 3825655833)) (node (lf 122610379350227) (lf 124805307678752) (lf 122610379350227) (lf 122610379350227)) (node (lf 3547567) (lf 990893083023835156) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 123152819290119) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931139) (lf 7896125300132025040954) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 1022439174357893188) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522871) (lf 990882088310046746) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3424627) (lf 7674692301558441803812) (lf 106501)) (node (lf 12416524453) (lf 1135024762163740700) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 9372081014206750490710) (lf 14027382927) (lf 14027382927)) (node (lf 8523751535) (lf 6936804511016068513804) (lf 8523751535) (lf 8523751535))) (node (node (lf 112159850864772) (lf 95666571755566) (lf 936852081955291196) (lf 112159850864772)) (node (lf 12148170915) (lf 9298140893534214635566) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269451923604) (lf 720657310883774484) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783959) (lf 990899679691046926) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429659287) (lf 102263507779642) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 1135006070466281524) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520908) (lf 1022435873675477028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326223) (lf 990876590483390486) (lf 3326223) (lf 3326223))) (node (node (lf 999887088542466190) (lf 1135033558256893957) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15503777987) (lf 8486484160886587736122) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 6493893502061884063756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178821) (lf 990895282449776666) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3473789) (lf 8191183122324250886182) (lf 1630343)) (node (lf 837765199679471754) (lf 1144039658134208540) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750395977) (lf 1026943867859796064) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 990899679556829196) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1144009971924451374) (lf 990906280519008326) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 918833285130797108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 693635710636474388) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 1144026464598868044) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 1035940071326974006) (lf 16980091067) (lf 16980091067)) (node (lf 17114603743) (lf 1130506872374657072) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083))) (node (node (lf 1843361) (lf 1026916379263352860) (lf 1843361) (lf 1843361)) (node (lf 14027399367) (lf 1135009369001164858) (lf 14027399367) (lf 14027399367)) (node (lf 925797) (lf 7231790286609372577804) (lf 925797) (lf 925797)) (node (lf 3539277) (lf 7969732118148251156512) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384581) (lf 98959536390151) (lf 990893084902883376) (lf 1384581)) (node (lf 34637904994319) (lf 963865983540707374) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 1144052852273938544) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 990874390923231246) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 9371783757939645825076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 1022420479841370138) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902398014) (lf 738671706910261268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627475) (lf 1035947767908483077) (lf 12550627475) (lf 12550627475)) (node (lf 1548449) (lf 1144034160575987766) (lf 1548449) (lf 1548449)) (node (lf 1585320401457315872) (lf 1022424880169648188) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375405) (lf 7969876227838769135638) (lf 3375405) (lf 3375405))) (node (node (lf 1026913085091496068) (lf 102258474139676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 8412724216084984234060) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 6936669403027247153164) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 7674674284960909033504) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 747687702258040868) (lf 1335429)) (node (lf 3825541159) (lf 981896874993221660) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 8486511197877514797142) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 990882087370522636) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 126450682527749) (lf 7969840217733447778360) (lf 13624369291)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 14832836757) (lf 1022439170599796748) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 6936768483318561112078) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 139647037456438) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622745) (lf 9371927873127721943092) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 972865487086747680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 990895282047123476) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799912972) (lf 1135030259721961479) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125907840344261) (lf 918836586081779770) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 1022439174492110918) (lf 811043) (lf 811043)) (node (lf 3359035) (lf 990883187821690906) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3252619) (lf 936838887815757860) (lf 1155205)) (node (lf 385067) (lf 1035947767908483100) (lf 385067) (lf 385067)) (node (lf 13624729743) (lf 9298167939321234718810) (lf 13624729743) (lf 13624729743)) (node (lf 8523735087) (lf 7969822179145682452492) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215997189231337478) (lf 963865983540641797) (lf 7969930291925018607676) (lf 1215997189231337478)) (node (lf 837768498751226002) (lf 9298167915131978907694) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775721031) (lf 1022413882368851988) (lf 52232775721031) (lf 52232775721031)) (node (lf 958521) (lf 990910674807488526) (lf 958521) (lf 958521))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 963872580610506806) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1022418281623388198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 6936696430122569564182) (lf 3277077) (lf 3277077))) (node (node (lf 122056126677134) (lf 138547525812336) (lf 122056126677134) (lf 122056126677134)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 120956614328346) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 3383707) (lf 990895283255083046) (lf 335889)) (node (lf 4094042125) (lf 138546787516444) (lf 4094042125) (lf 4094042125)) (node (lf 62128917192777) (lf 9371981940512506298464) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 7969930265536739541004) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 963869285229969460) (lf 999920077514719312) (lf 5435957261)) (node (lf 103915996995749) (lf 1035926877187260468) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 8191048004439824875540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 1026938371710943318) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 981902372551442486) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827035) (lf 1022435874480783408) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 6936804516513626652694) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 1144009971319816220) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 8265105227498765598796) (lf 14564335817) (lf 14564335817)) (node (lf 925737) (lf 8191020978444014092300) (lf 925737) (lf 925737)) (node (lf 3260753) (lf 7674593220167616217120) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646737) (lf 9060139036) (lf 7305757426680649449520) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1035923578652377134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 6789095451536813932558) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 117656670355510) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 8412634130898297126964) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1022431474957811738) (lf 14564384969) (lf 14564384969)) (node (lf 17114833121) (lf 990883187419037716) (lf 17114833121) (lf 17114833121))) (node (node (lf 14698373275) (lf 119855693824090) (lf 14698373275) (lf 14698373275)) (node (lf 1450145) (lf 1135030259721961526) (lf 1450145) (lf 1450145)) (node (lf 123710025179345) (lf 1022435875286089788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506477) (lf 990906277297782806) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 123151745204252) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9371954907919625748556) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 990876589812301836) (lf 2056429) (lf 2056429)) (node (lf 3162463) (lf 7231970441589584003104) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43d448179062205a37ac6cb06c24572330c85d0f3e1b1c37a8661064d46de4da884ea36b11ec29d850ca367214c403517f8d5218ec37946d78dae45fa8d8c671057612bc1cb8032a35f192c30b51ad87d2108a8d5c3ed090a14ac29150eb8da6439c19d90eb05760af48c1475190961d428d4c767234f1c8403450e78da61854129825521cd1e6e41f879aa34b2184379479d90061e728d1c47b0995454e27e91528e331c643bb47f58fea1bca82bc20320ad460631b86f29047208c2fc515f8da61a0415d82bd23021492389c71310a11fd6364885d10c21c64389884f0fea457c2f386dca2e71b241f1862522e54686369824f0671467e067844ea33b0e8c21147f38d921b5c3f9917ea2a7120c27447f38fe61bcc38c865522a5466e42f87f2a2ff1b24288850f0bde45fa892c6d32249203635686f68daf1b1442e88610e321c4c42787f50dad1c5638a880c8daf144428785e70cb21b5a8ccc6ef0e0d465e34a84b2a32b121c2448032867b1b4c19e51938da61bf2276c6d302fe45ea273c4ed0cea139a8c8c63f0d8e1ab41b286f4a31f0fd41f88032a31b1b1c354863b0de916fe2cd85bea317168c32183bb0d7217228c4c22f0b6908462d185a70421461e87f86f2903f1c6440f85f88ff71c543fd518590a61fd28c1c3f923030fdc01943ef87de0fac0195103a2061fd240ac81510c545fe32f86f2a2fb16942d38032a2f7122c2ad85248fa720c43e95179815a10128bbc85110a620b28bad0f5105545ce43087130fea217438c884f0dae196428651718c6e45be36386f4a2db1684349862b0b6945ae0f18216a2d3033c8b3c24f051d459605c844c8f0b453442e47178e2e1e1240ac8471029458e305860706ae0cd2410c8210bf145862fc87f91062208a8afc6c90a1a196436d515d855a0c9a8adc245055a0cba8acc61922af1b1436b51558916147a379c6c70de5454e42786d6a2a3143420287f310be1f328a7c7f3229b217c427478390621e0a8a5c783106221928a4c20f0c8a084a8a3c055041e1914895472190521c8217bc043045e076c0fc42ed85da19c417b51458e7621343b1509f89161482084c109020e1a0a164c2b506690b1e33b868109c90b0e16182c70592427a161cf1d05863c52268c4d109aa1a0a8a1c22b045a3f928a0c3d307a2405a89fc1db03ed44f634e82f0a2770f441e6900ea27301541198086a26f0414094513584520c6a899c10502ba04a2898c10505ce04a2897c37b1fd102c601f80b08ed721343b5512b845e44aa896c37906de41ea895c05503b6084a894c011000e000403483a90e361f0642587c08dbf1c6442786dea23b1b143cf87a70e321c5442787fb0a1e144432c85e70dbd443619686670a2517962f286df109e1c643cf8835064e17d433445e58bca17a43348327106e211c3d150f7890a149c368854b223943a63258452980f05e40be8032936b217c3cf49b3980e3124368856b18e626d44d990ef02ce05e40be817f17a20fcc2af90e921ee14fc616910d15920d8c31f82451716446636382ad0d5a0cbc88986f4a21b033c325844f08a60f5c1da80330b4e093430b828f082e0a8423b50f794b243bc0bf8bd107e643a40b3852d21ed43a62af86d121d2443287bcc71069643da886d12921a9441e8918574a2071c4c43050ef8da2157c2429118a1cb439429250ed876a00ca85ad0b51c860ffc85b4c0794b243bc0b68bd10da6059c639853d0d8e1a8460387f50e26218487686f30c7e440c5644c0798e61a8452c90ef02da2f4429e8c0718e21a1c8834c0794b243bc0b68c0717a143be6398a5921de2f441a3853d0d8e090435087a121f62e2a3d0c6c70f421e9c389871510c21fec37985ef0a214416314910ca1ef44a488750ef98e629648828719109e301c87b8c70980f31cc29e8357180e43ba894c3611715441629e885d0fe61b1c35086f30bde4414288816d17a1449e15a82f48b6716842d95125866e0ce433886030dd9448e87a8804a2430e64019511f8da2122c2ac911d87e6147a88dc6d10916156488cc3f30a4943de36390f6a22f16841d185b8a22b1a3c313834f0db1443e363910f0e32213c36d86550cb61bdc194911390c2444642987a0a21f1b1c3cf885d0652198437b510d815a09b2885c2a9064d442636387f30fea1c64389884f10c21b5c2f186f2a20f1b1c882885d0e32213c31386d6a20b1b4c36386f321da17bc31f85111592059c881c24f067943c636386f710c21c4c3fa83e30c524404331850ca1df1b4c8788334980f1b4c33890ef180e18bc29a86eca2031b1c31f823f0dea43fe2fc88611043214c41050fd8d0e189436c50fb855a0cb287cc2bb042543d642f885ca1e31b4c19b81670c161b248788c710c4e43dc42787190fe6144487a850ea1ef189c36e835314b143d62f786c908f6196432f8c2d0dae213c38c885d0de631cc35b85630df943c6369833702ce180c36490f10a220f8c603853521e71a5437650f1849e2b243fa871310c243c43808c72a1e318fc35086f2a1df1b34639853d07c61b2487688610e261fd441085110a1a059c3318339047a093c564863f0c5217e2876cb8b0d5a0aec4da86f70de60d943198ac9049e033c149828f0462084a875c5230d020cea874c5390a7e147c2458c2ca1cf148c872c491092600ca871c52d0a3d) (ReplayFast.packedGroup 6 0x2c2294c3ed0a51490e42c875d033549061dd8448a47f0d541645235a21214342f385ef246948f640388050e2643d48ab85e30de548ee87a850d0bde1bca91cc029057d48de3fd850ea46b1bcc919c8610e26455a918c7850db148be32285c2a45b120c257522b84464872061c25101860a3a914d1850a19489e1a886d8a44b0e443d98068873f18b41cf85b2a447093c14948278ff6209a90ac62b242948861478291049a084a0aec15d0251487e127833482130424094521d8e3a1e3414e521b826248663a2870ea42f1a642d952158d2616ca8cec46f07d218b4298919ca42718b48ce521188de0fa4224520f85420a7c04351ed87c620c28eec52b090a147a8ecc62522ad46d6316869923630e8c2d9515ba29e1b6a897c245225d4546343914d8c4a4434898d14f22ad44be1a586d9236e0caa88cc4d30a09443623d90fb87c61432294c5290a3d43963f284c8889718242254f87870e0ef242fc7090e1d214e15e91b0909b1b248a845e58d8a1792425c02123b1211e1f1910c908b1b44872483f86c2446241ec19123d920ee3658f869073012c8ee48358d8e4532418c6c9236920be1af915a901b1b1c406482986fa44ba407c15d22610cae365832a823b00e408e41ed807607b21c8c03d07210e4e01e8392815f00dc0574131809604c2097c04b025d04d602581348267012c099412d809604b2090c039024102f602480bc8183012406040bf809202fa103c04d040d08260268208840b013410241238072048a1cac03d0729047e01c811e8fbf1b2c87d43ab809e0eaa1d6c04f07590ea602783a8875f013c1d746f78d8e1bda3bcc8530ef11f3e42987ce8e4b217c3924019905200623dec8290f791dbe414876e8e5720a4395478b90521e2a399c8290e651f1e41487de8f8b20a43e3470d907e1c323ddc83f0f751dce41f87728e9320fc3a4473d907e1cf23dac83f0f891e5e3da87968f031ed43c0475f8f6a1d7a3f3c80f0fcd1f5640787d48ebb203c3ae48239062208a40ec831105d1efe42388448f1f211c3c747b38f661efa3f8c7b30fe11f863d987e08f971ecc3e54803900620723c6c8030f191dd640187748e17213438547b9909a1ee23a9c84d0ea51c2642587088fff212c3ff47ab90961eaa3b8c84b0ee119a641e8668904f20ec3344825907219a2392c8350cd117e641385f88e4720942fc40698e4a01a238ec72300d11c6e38e80688e1f1c6c03440198e1e0062388c71100311c3638680188e171c2c00c47a98f521ed443486f8864f1b2c193432f8d960cba194c6cb06510cb6365832c8dbb1b1436e50fd8d8a43f237cc6c70df1144636485108a2b1b2428a450d8d921432287c6c90a1d144e36485128b5f16642d744b98da212e28dec55d237945ae02a916aa28f08bc8a3514980aa4522906c0f1016143ce36690f2a31316848c451698c9645a28bdc6d122f5427e368909e85931b4c164513f845e44fa899c041226544de0209136a417024c058420f80aa083a109c0550425085e02a8216877b015c1de46fd8d9e1bf210ac055042907de02181f6a1f3015487c45218da21482292c6d10a49147e368851e8a471b4429150e38da2438a05ac03f01690e362d2838c8253010409445c98b46172209dc053027502ce01f80b2816f00fc05b45b58b4216d22dbc5a10b6d171e2d185c68b8b168c2e245c38b46170a0fac04303e907f602181fc83f3010c0fc41fb808607ea1d2c04507490cd63698334866f1b4c19b43398da60ce219dc6d30675445636291148b7316842dc46ed8d9a1bb2900c6c5240147fe36291fea3571b448d5421180aa0842384c7090031026e04d861687170ef42d2838b0d05482634181152409481e307825504a61a0c247c48d091e00ca902c60f0c1a02848be5203a08e41c417f8f58a4031b243658bba8c47188c0f58266a3ff1b243638c52a3fb18fc31d8acaa3b300ac1fa91d8a3f7120c25a4f279ca23c9c0c7900ca3f30fd406580a0a3ef060c0c78dfea3eb0fa422751f39e66063c73246df8d8a1b7a3cfc3630f3d46ce2bd8851a36621423cfc63f0cc31b1433047198e321e7a885c68d0c3e1b6636286d88f231e443bec8310ef93e267c48ee30312380a36dc6c50db53e1e122910a9c033e1c70081891dc1453623d85410a1d198636c914d0cc147c62a086f2a3df47b470381891f1947b60c1818f1bed1b7e36f879ea3d71b2c122835f064d47863c187a490234784034472d9062204205dc04910961cb405d51e9809202ea38fc83f0e3e01a23b4c7e103921ecc3b451e788d646fe8df8068a3cb1fa43a2c84b0e89478e0e491cfa39e1d2239dc84d0e754786393871ca3bf1d940e851dd81fa04ba8edcc65187e150461151d9877a114a8e4cb4b23922e528ebc8630f2b211c3ca51d58d2220de42388370cd11fae41f87eaa3a71d848e8c84b0e59473e41f8764a39b0d7c5ca4727909a1c9a8e5c36123930d8c54151c781ea021a8e2c53d182525d64ba8973010d1e4e88887928e4301a439087eca38701a423691bfa37e1c7a8e0c7eb237f20fc3ee49af80a20a4a3b6c83f0ed926b64d689af010d45560b2808689730fcc8aa44b1896219bc25c51bd8da2191c1f986fd0cea147a8ddc38b070e12ba8dcc7a90f6a1ff28aec6cb06c220323f2c8470fc9438e24290e2a21b1b2c0b6910c90bb)) (q (ReplayFast.packedGroup 6 0x147a0fec23703f921ce35c929e90e3168c35c855389064aaa28ec6ab08f648d228bd2310de5124e2a989d713a619d4340849313be21c443992930a2e1474873833c93af275c29c85530cea124c94989dea29f453c28949d7a2be275a4ecc6470ad2464a4ebc49313be4db44ea85530cea1a0423c866f0926277c25c887110e61b4c30c9157109e466c28781670c8e275c4e892070679275e25c861913b1154e24989df0aa61ad49b245538926277c9b789d30c8e275c4ee937113a2186423d84b90aa627544ecd15710aa1f9486383a70ba2170c4ec45538c8e154c8c953718926277c2b1849313be1adc949536fa6a2124c2ae89dea6db1c044ee535187e64dba92bc3a708aa11228afc49326a1152e29283f922bd124e92b89d526da274c2a583f309261a049b7449387e6152c9b7887110e61244249817f067a094c12a8032a6df05fc292536da4ae275438289dd0c3212e49b69156a35b0e8c31691aca6db4d9431b884f21ea47c495289d0a6cb17444ec534587761ae427251f18d5647c28efc71f23bd495e9a2863726ca1bcc4308713268e27744ebc70513aa0d5c38089df0d4218dc9b793650de621943e985d713ae1a4c2d986ed0c3a4db41c789cf08b6495a9b2c53f26ca27429b7c62b0bae275a9b6c62f0a6a1bb29b5c09306714da60bf8336a6cf14b487953658a7a274c9b1c48b26b94d8687a917ea6bf2174434916ea22f1a6488b509f8a92427a9aec17f25954d6e2a48528a6b31c144ee53578a6a43ca9aad16f0be20c9a276c81f0eed12e634389dd09721c144ea44b9897213b29a9c7fb10b21b7225cc4b90e02277a92bc52d08020f8c4e949c984820c9a276c68713b912e632c86850d0e1a2434589dd13ae272431584b9139a0d64376852d0a6a274c4e7853d07c614343fd886709da276a25cc24126a61a1c4ee868913ae18ac32d868526aa274c29686ed067e0c9c42e8869255e14e425c9256a6ab1a1c4ee868913ae18ac32d86550cb21a1429e86f710c246148888327067e1bb4286853507c6273a276c6370d4245bc379853f0a7a27444e983f309da27349a9c36113954d4638189dea35b11bc8d6534f872e0e329a6c67705dd4d2e30c86dca693152427253478c324a22419c78110654d1635689caa6871a3c1a286d8a247448c3795341874e0e328d5c17f235545d68ba86f2a4af14e429f853d24ae2a8294fc6d3253d4cfe4d98c5aa67b09e4102533b82760436087810d0d054ce600a800d23d21cde1d487cb0e6d10b6995870e884b03f40904421885a1804212440f8842103c30b476981c61da423253378576094c19d5335823a0c6c3ce87408f670f041c2811f0f660e42999c5bd040d4cc63ee8464a65f055c1198320a65b0c142de8208a6571d140965329806e037c387532781b600dc02580fd0e361cec992c18f023d4c8e07f8183023d4c863e5874e88a30e141c8444b889611427bdc04f00963dea98fc6410df94c760408504a63703dc23b531980f6141298bc12d002608128eec3ed23b947d632391f4a62b19ac33a84b2a62717ec30484288f671ecc3a1531182c61412987c74510714c361e3871ea6170c741c053098d2e1bb2206c40d0836185a983c14b01fa130c0984495892a128434153058b2211da981c0f3016d4c060798415016d4bfe39e8730a5fb044434152fb81fa047a97cc11f258620e297bc22f041d4bd626d813aa5e703fc0c4811e90031ccc40052f1812602ca977c08b23d202bc393872ea5db0474961812ea5d7022c05e52e98cba1994973d16f25cb444c19352cb87e6157c29250ed891e4b2c272813921d94b8e11a81f8a583463c96052e1846e07da96fc14125a604043988749025d4b762a0924aa5b714f455050c78d4a13cc29d84c8a17f431c85f857120054b6634e919509694b5e29f854118714b5606b80d51fd94b4e04791e8a5a3038c06c8e8688d31d24096446388c6018423452cf99c213046d252cd9fe2425c2b99094a597123c27452c9822a00ca7c3c3d51f0d471661591c518390e7e2d9839f1f0d4b1e1a992b8833f02b40cf52c581de02da961c73b0e8d4b063218616a57f079c88252bd81ce02da95dc78f05a94ae634386daa56f1cac39f52b587c6101a959c63f15794ac659181eb18ad4abe35086f6a55b079c1c785b8a5571a7434152a9815a101a953cc73254b190c35c83bb0b854a8e153883690770d1441d52a183d60b4a94fc2b5240e0b2294ec3310d054a6e8818510a483190c92052998d3616ca94bc5f30a194a563128bfaa527191c37e5291812200ca947c6490df94a363139156a51718fc56452898d0e455a913c68f244d4a1e1c78406a4df0ab493751098c4e0d4c13346d7a2121b5a942c31316714a0e2cd86b1106d4a0615a8336a4ff095419c527d849e48fa93dc3510d1e1b6a93cc725109d49de3318822a35346a40e352758e3e1cc2939c3a7099d49c634391d8a4df0a9c579526da4da2cdc1a18bd6a4db0d441a58af2a4d708cc10a5269869a0d4c59b526784064162932c07f0749498e1f990e2a4c3120c259525fa29e144292ec397095d495e2429256a4b701ec23b5259856a0bc292bc3f30a3d49562f39156a4a70ad4341525184820cb2927c3d1045a46fc233524d8ff6219c37b524b8d421a1c91a52498c3e1a348ab524784a609548ca5245812a) (ReplayFast.packedGroup 6 0x4b4aa37c3df28dd513e781814920e2051ca27547fa4ea47a2a3ec4db28b951ee21b907ea8f303cc058547781a2038c9788419210151d6011810b1f46060c0c48fe71c56055421e5473809e4fe2a05c0e30306051c07d8573281551c62219086a8df058c07a942ca8db01ec190543781aa50da96cc0270046007401692d8a8d7008c00e80d1010e0594838946985fa41eaa33c0e301aa420421d8e9ea8cb1064842544d8e961f141d4543d82620c4699083ac80cf019c116907084030eb43e5874f025d019e1139023005a08640fa8219005a08848238213044e408c011801d004e4654033806301f635546ab82c10572049416d88711e061704090907f0e721cfc3de820121060594188850500fe0f741ef907d21020e141c883fb287a5122100d44d1eb2019c0318200a8c74204842841108ed162e2c59084a8c30594190545f8ae615bc8408433210d51761888504a8b7107c0595459a8aa38aa9e0d3c1038d513610c822d20e2055ca265457804600741ed91c6a8ab0fec077c0ef0165514e25f81a9210d5136a268320a8a303bc058544d8582040c781810b1f4603ec1169071289a513e1be8fe6a89b018c02f818327ef047439d93f6a8970fec1ff9449816638aa100c2190e8a1f0407d802d098604c41d785bb0402511e1099046a88b037c1ff80aea8871b04a1f5441811a02ba2b1c6b70ac64a4aa1fc37d20e1478e0a091e3025d50f61ff90852877127483e54398f3a1d32a1bd081286b10dc74f542f8116161e06991e8862350bc2ca8fe709fa140c2b59085093e161c24e85311e06420483e80e3079250cc71583111eb250047d1818301fe502aa00c10b02750c467f380fd2816060c7d192f101fa012c01c8fe700fa50d409082c1039e1d843b287450e3e5004188832120e150d639d8763039d50ce1e483ff031e1da2a18c43720fe0e1426383a8a85f16547f384fd0a06051c0a08f031eb2040c09d4521890a14822c9c3df0b261412986c04f261950b600e8023010d077e0ef82be85d3006c010808685b70ba416d8682a857012c8d4438987120e92a14c04f070a4892a13c6430b894c8e0a39322a84b0b948995423812a025c30b5421807207443b187650e761c7c004811ea83f09e405e5371845e4dc29fcc03927f150761c285bd0755105e20b9304a837039c0585419890613ba21ec03f01de021a218c431087a185a982c3df26091ede1e0838507520e443dc87c2888b157c28f443f887e111430b4451877e01fc3db845107f602caa0bc4c3025d4ffe07f82cf023909be10f93fe84cb09942f4826ea82b0134a09c71d0f3a0c6a104c7750411504610d81d903d9503e11b85b4a5874b0c08f540d8f8a469c00283a8a6ef03849bb540b8392451408f4dc7807a0f2c8d3483d907a371c0c38dd299ef33dc0c9818718fd5026a02818727d9501e04c917ca5bf035496f54059a0215cc67f4cbb997634b46b482d1198132b606a8caca80704fca00c0fd02594ffe17d831aa7fb16842d18b290ba22caa9fdc14f028e33329fcd1a70e7e047a9fbc763038d33de67b818519194cc638f9330a7eb4c3c38753f383261b0464c53f19ad2064c64452e38b42169c97153ef81ca035c6564cbba7de33141658cbaa7df0b341678d2ea7db35f42b98d7ea7d7106405953e9844e088469453e7807a00ec69953e587a20f346c853e3a7c606440c38cb4a7c733140c18cf6a7c3036c0718c96a7b74f6c646818f19894f6e0c893daa7bf18143068448a7bb0b9c9c753db832631ea69ec22b044234f2269c3d909a54f666d48d211a4e15b468e4da99b5236842b78da49b5315cc2b88da8a7af33342b98ccaa7ab34640c18cfa996733242618cb2a7a71f4c20253d19b464f3e3288d62a75716842d193aaa79b05040a38ce326f233329e5c75d0f4d4f260a284c123cb04bc8f284faa7574eac9e3c5d10bae29429e2c5cd16614de60a99378a787474405e53c1a6561d829c7c5a10b4e4e3a9dfc5a10b4629242e68a46a77b35cc3608da6a7774ee462a85d718b54ee62e693b78ba2315a9dacd6f1ad60ffc64453b38b5a34629d8c141025d4ebe027804b19bd4eb6339867d09d610cc27453ab8b42168c9d4ca590b9a294a9d3c0c7089d4e962d185a704254e8e6d185731b4d4e860b688798a7611ec28744d38b46169426983bc90eb21d443c8086a73f10449cec3db07494e26020938893db27c44f785cb13d94e6e1ed80f3082a11da9cccc9b031e333a9cbcd231936063c0c28ccf240e340a9bbc71f26ed4e561eb8452a72705f40bc917ca7231814306805100ae114a9c7c23703f14e360a38221264d4e2e6cf8da90986339a08cc11905560b529c4c105012645f29c3c6930dd94e1631b86a122dd4e0e2a0853d174d4e065d2853f17651c8639084faa6ff1c743ce9134a6fb17ec301828ea6f7078c15f52f582b24bd29bcc10302511226244813a89bf137c2718682a6ef1d940e753758466084a9b9c10302a604ea9b8c1db03e94db69b6827726df09e4823536da6da09cc74f81b1210d4db683081b11d29431e23d90c6a6a30aec1298334a557056c094520782be44da8afce4b207a09748435123a24615da422c05300a206fa249c49313b5152e0bf854b1089439e2429350908b05fc422833c8a971a042a548458c2a094c12a884493af1ab48b743ed87da))) (q (q (ReplayFast.packedGroup 6 0x4147d1804b00ce03ec06d81850b1607246e3874b282e517c83f47c7804600740af83df010d162e21e907d007a03bc0818f5902c23f9c0a0804b00ce1d943b3871f1b8e0efc841815f28591096212803d20fa10f607784a92109109607783d102c23f9c07181031eb205040828fa30096019c38791d1084a4b4c74f442581de040c7ac81611fce050402583d101c6019c387842520fe04147d1843d1c56008c00e80e70b16420c0af872b87b2021a2c5c0fb00ce03bc0818f5902c23f9c1e881410096038c387842520fe1d1409784c128e1109607781031eb203ec0b08fe7028204147d1874523a21f0403383d1087a38ac0718023003a00b4a0b84252106057c9698e9f01ce021c1ee907d070a0eaa21ec185006e038c100c14128550586077802302b605848408201285a10f471583d1020a3e8c0818f5901d23a7c046803701a2012c03391e90e62421438f8145093e420a228d3b9267d0806a21908307b241fc07781031eb200b42128201028650fa100d44321060f6483f83dd20fa0e1401e83bf02c2420407781031eb2019c07d9483210e131c100416181de056c0818f5901f6008c00e802d28de03d4a2b9083010e41f40a283bf07ae41fc2618385282e1d2c3e2945481df019c07d8027004600747818039289e162c84183d302c2042c7d184510f8e0554077908101ea515c043907d07ae41fc027942927f20fec0c4944881df1f1c228816102163e8c2c5908307a6513c781803900ce03ec013802d0e5651d40c4807f1c56421407781a728b60fec74f907d0092469c38d873f0f725254090472b82c21f1c0aa84510b16420c1e9944f1e06019c07d8027004600749fc811f009e0124003800b0e7e41fc74f872b0f7a03a404383d520fa5114a2c83908f8f11440b0810b1f46162c84183d3289e3c0c0338fe703061f1c84085732841502e02791de8f8f3c0c0b0810b1f463f9c0c184510b16420c1e9944f00ce03ec9fc804f0092118ea1a907e88a303440b0858b2106008c00e87c702c24be4231907f02c2042c7d1858b21060f4ca278f03004e00b41ed907d070a502c71584510f82511ca2ac4250759511e2c5908302c2118c83f84bf210e10ec74f80d5286f06a47f3540b81a64bcc74f87390f8210ec1d484bf210d4be684080e301b23f9c0d38e9e88c705840858fa3289e3c0c07d8463023e4c8ca3a8fe7034e0f5ca35446381a205842c5908300460074231907d07aa1f1e0438157291d118e0b0810b1f46162c8418f0308c63f9ca05943688c71cfc3de87c702c2520484380d10b16420c1e9802702aa50b41eb908101be15b47159455072a175c231416182c23d642c5908307a6513c78180fb25f2012c03380fb0982130c843907f29024fe2212c5bb0b7a511a0b0cf590096162c841944f1e06058483f84c3084a3f9c2c594432105524e20a80b2a8ef38ac9b6d45b2109109684183d328ed05867ac858b21060f4ca278f0300ce009c0b0807f07ae0f54840907d28964db42609087084a038ca498fe6884b162c8418f0300960f4ca27803900ce00b48d3871b0e7e1ee42129495872a0b042d485ad03f2408a9b6c04b00724db47f39495210e15b4987c4fb261e1fa29b6c0e326d95256025803927ea524e06c81ab1d3d51de01c8067004e060c0c7948d1f4638ac842908128ee4db62b9872082c33d649b6804b0b16420c1e9944f1e0600e40338027004600743a591a701a2021c0b09081086e3a7c06994919c565194059416181c63f9c0b0948f8d8241c2a40c433088651ae84080d91d3d4db67ac804b0b16420c1e9944f1e0600e403380fb005a04bc09684c1210e10cc22190811d3e036438791d1017e09c410794868b17513c781803900ce03ec016858b1fce4db483f83d928d6420407183d1290251d47ac804b0e1e47443a2812f025a12eca47820f04e202fc0678e9ea91f480c0b2945ca90351ac84083d10b163f9c071936d20fe0f64a278f030072019ca408f59021605647d1942d018e522674f804924eb49d4969548181c6019c07d804b27f151ae9b6907f086e162ca278fe71d3e035402480271e065234033908528d60f34a1d546b807246a29b6d44f1e0600e4033936d21020f7ca358f59021605647d1942d01a203b498694811d3d51ae0138f030b163f9c9b69081291a0f7ca2780fb00460074016948901a251ac043812d02ca1d1c838873b023a0b0416781f5204552262c58fe726da42040138f03291252360c78e2b210a522e07993eaa6db013c03383c7289e3c0c01c858b1fce038c8d3873f26da3d6408593231f454db602783c71e0600e4a2780670b163f9c071870f0e8a4c34398802d1072131c843948903063e8c0d88e9f20f602fc138820f26d952260278067078e513c78180390b1646a47f35487a08e0c1483d458ba89e3c0c01c806728de4204a43907f0b16421ca41c1a50356520c7d1474f8e6247a22c5d48720fe162c7ac946f21020f440b1944f1e06131ca4483dd20fa0e141d487cb0e9e20e2a44c4c70096019c011801d087a021c71580d101d24ca489480bb1d3d521e2c58f59009651bc84083d102c6513c0338023003a0f6421e80871c56034407493291d3e474404591e88b17058ca43907f07b2136c2c58504a90f51bc840944f1e0652160858fa30072019c0d394839d3e036498694818e62) (ReplayFast.packedGroup 6 0x203a3c3c0d7053a4f0c3c349cd892627329abc09128354c7e35a931ea28f18bc9ab41db83b6451a89fc043227d50d632580cf05254d7e1b0935f0de950c61208361064d43fe2cd90ff231950ae91989d6a0ff0ae483f4f0f831e3c3aa14c16d0a21509e8dc832ca7eb14449f5d1030df14e1e2f185e925cd4db65c88bd706be2b3a8aac23922a94cf611a81f4a65b137409d5329879e039438753198d3216da97ec0850106083c97dc02d02754be602581450e3d4a660fa929903ed4bde128828701354b7e300844ea587192c22647bb845a054438f400b807a1eec38f800b072149e6078920aa4eb182c30a8452a4a70b3c091520381e610649784025804a0e928f1c09f013a185a8e3c0f508ed45de0799492a25b4624109507f856e00ca83ec4130b620e92823c1db25ed3e8e31283e3080105560aa91c68f270ab41868793064d3d6636992529aaf0adc15c918e8e8745dc3294737a44e0a9c93c4697a3a21d148f4800d02590a4603f931885130a44305828884ff18e413f44a18b3618d440f44638c564e1a21ec2c90d2e0f0630186ec826b0ddc17840ef86922842060c6870a2d02ce122883e80cf148c0d2851e802f04fc97d400f81de02140408017097610f400783c5078241fa007c0170166003c7ac81031e06019c07d80c120fe013c25f9087026a4fe4a3394531fcd04d60078f5902063c0c0858fa3030650da060c0b3001e3d640818f030072042c7d180670182522406080ef0166003c7ac81031e06019c07d813527f201342319046826b003c7ac81031e06042c7d18183034e3f9a060c00f1eb24be407784371d3e030406a8fe701de118c077837d0475030611b948e802f04d483e84a10182420c00b907f078202cc0078f5902063c0c01c80ef00fa021403380fb023e1cfc3a186c10fe241c427d82330ad6411c02691a72902421c2b694628943003c7ac81031e06042c7d180ef00fa009c0c49476826b003c7ac81390182003c7ac8103071e005c83f810f01de021401784a1026a162e33584b48943030484180ef08c708cca4740c1802e030483f43c1801e3d640778081010a0f4ca3e90828183003c7ac80ef01020214a3e4017801e3d640778081010a35546ab8017078a0f04841907d0942517426e810c802f02cc0078f5902063c0c0858fa3004e005c0c181891fce38aca3c94852101005e0078f5902063c0c05980ef0182411c1179023046641c40858fa327fe003c7ac81031e06019c39f876f0e721f0407780c1208e08cc838822f20460b3c1d783a9002e17340f640c1809e030474f80b3001e3d640818f0302163e8c03380fb034e3f9c0c1908527f23f9c077807d004e038c06d8463210103060078f5902163e8c047907b04f2162c06080170e6d162e2c591178b7a0eba2c5c00f1eb2042c7d1808f009e02cc0818f03007203bc03e806701f6009c3e187c10e161c3c1c280d901a641f484094931c5502ce0078f5902063c0c0778081010a052c841813928b9003e0778081010a003c25d80b3028a10f2059c00f01de021425d8081016610f6a2e9082826b509c1de411382264bf2059c00f009603bc03380fb0986130483f9087290210cc84083cf01663e8c0828f030072469c3a5812d026a08cca434395811610f209ad071001e130484384c320fe10cc84083cf00ce012ca4080b31f4604147818039234e1d2c07d9469025902ce00784c1210e130c83f80ef086642041e784431d3e5204025812b00ce03ec96987310e921c7c096803b204608dc1179202801f02cc7f3800f026a41c2007c00f0d82420a032c62d222d003e0598fe700ca03bc040800f0aca164a007c0fb072a41c40a180ef025e1d2c399874d0f3a1dd42c58e9f0256019c8968f0320f60bf418d82cf204608bc823933d04f2003c060512d820a06fa2c5c39520e2050c0598fe701f6068c0978fa30e8e1cec2c58f03093e42122c5c06501de01f401392f32921118e9f58e2a887b034c057439581663f9c09ad12d01de08cc8238237204607640328067060a04d43a68775265a4cf4231413581f604d2032c0b31fce03bc07d9081087a019409f8143028a3c0c83890830466411c1ca912d060a04d21cac0ef046e408c03e80270e8e1ee4251907d0b5a512c1ca443d87a2012c077807d00ce03ec013812f0e8a4ca40588e2a884b009c05840b38096019c0a080b31f4604147818039084a420407183d127e910960598fa3020a3c0c07d93b10282009ca4680fb258502ce07d93b10e8e1d2c39d87c525be3a7c0599081087a01842c5842520f91f1e0ec82048b1710eca189086887b02cc840804b028203ec9d8874b25be3a7c3a3873b00ce109483e803d234e0f04a3d4425a10a12a49918f028167012c0a080fb27621d2c059806701c6478c2b99083210a50ec0b0c03d0792469a059c0ef00fa019c01381851c5642149b680b320fa106401e908101c60f448d340ef82c23f9c07781051f46162c841815f084a10f474f81031eb24b7c25d945c8b1705847f3843d1d3e035407781031eb205040828fa30096019c84284a920fa00f41e59274884b05847f3843d1d3e0354212908101de040c7ac81410096019c07d83d707be0f6c83f908320fa505c6e3874a887b109484080ed087a38aca3292bc887b03bc21290810f8e420c21e907d02063d640b08fe70282)) (q (ReplayFast.packedGroup 6 0x2b4882819d033610142038223028e03841e4921caaa7075ca2b5547867e50c442e886922ba14e4120935f0c7618dc87b94fd0dd6551c2a08c33090613f49a28c70aa8f0cfca7e86eb2a8d554642e88690f4e1fec23d85410df2553e2f78514a9fb1a9c34386f4a9bf14f487d5445819e0a32974c48326891bae19f835b0dd61a2caa992a9890a553a375c35b067e0d8415686a729be1efc3c792e908f2554434a955306260b5416986c3022e079c27884b3096a1bac29a838f29fa1a9c1568361270e0904a22943103d64d7c3d28a53180617bc3e992a8aaa71c14120943126be217431b886916462c6c29e915caaa30cfc3538361055a4ba423c954f8a5a1112a65c0ad299555363318512aa9705b4a3d549d82da5272aa4c3bb09dd551e62782412a9154d612095472a491bd61568361270e1b6437a9534aa9318dc9af546d80fa51b2aa3c719292127761a389dcaa8b1ae41d984e4816718fc05955438ba22f52157c59f055e1c921ccc62d07de0e640195341871e4d02aa0c5d114b954fe35c84e8aa7b064c73143998732108aa9dc63f0c4e48c2a9cc34d2a6f08fc14d9490a8bb09141a380ad05360c9c38c945caa6b4e1c91846f5909e17c44da86f4aa6708fc14d8268aa131744a8446df8dbe0c9aa98c78f05a554be18e81f6aa5b01ec151469b86f61a6aa95c3b5071954a642a927aaa4f014c02881b4a5774aec42a5445a88a4e12a92c3472861548e120935ea52f080c3d18795060d031603e80c52441073642a884f106e466c94b41cb839601740e647a98f520cbaa90c34f2461503631b940caa3f4574a8a88630bd620da131c5610a95096612c8263104554763509180aa3720d4881d10323e1546631b91f0aa2f478c0c055158d921bcca74c86329d22182a89c52f223d54461eb8476aa1f0d8c9c252e786c618fc12292e6aa1b20dc3fb850caa17033c325919f0c2a0a3aa22c86122222722872d0e510c5124624894450a3d54269528a48aa0f18ec2df479f86920904313879eaa0b189c8985503848a0cb2a80c5d718a94dfe114937ea9ff518c7ff8086a9fb1a4c2da54fb816a513c04b8522a9f31adc34154f78dd2398aa79cd7f29e553d6021804105e953cea668e468abb157494954f18c7643faa77c33d0cee1bf2a76c0cf051153ae22a919ea9d320dc8c29296a5d31b1c97454e78a82493441a54e58c7e45baa71c6370c3248c2a70c0cf0379205640a85bea9bf1e8ca6f52e9a5d219a441b885d29bf218c9aa52e98bea4ba2a6ec0b90501520e2b0817f2905464e35b85672325536e2b492929bdf06546f754d98772170aa6bd4910f021ff2a6ac4550895534e35b8649299d16e6349862b0b7153462b4931ea99f159c37e4fff808a010c2dc4e079c0e40041ff8ffea99b508c05a54cb88aa1012a64c60d0d05531e2378596a3070adc8c154798aaa51e2a62d07f0d05530e22c91dea98303fc0b9544b841a512aa5fc1891c2151e62379478a97b0ad4a2954bb80aa015c2e454b990aa1b6aa5bc3e3080952d60b38198a96717dc1238407006e217aa58c62d0b651abe2cd86ae8e231dd438854af87e6467aa56c4a1105552ae0568e48a57f4afc17954a9873216ca195c5130bee0caaa53c093030152964198652a947153424854a1a10a51dc724549fa336144aa4ec5130be620da357c6af106d52663c1949904f5526e32086b50b89521e1f49486a93307fc2e243fd87fa194aa4bc46f292b0fa421452a38d4e4a8aa49d35703755246056862904d51a6e17682f1046a1a6c0fb548f9e0a3e940c48e2ca91b3c7c724818f200952260ca9004a90f11bc22751218d364482a42cc6b0b9a31c2a41c33d0c16185437e86750a49520640e8652a8fb3eb47fd81851c8151ee1f18512a8f30fa48cf547781e202daa3ac5fb0c12108a1e0c3c10675448631685b3224216d21dcc057077200caa38c6090a4945868b08512a8df03cc905428b8c960a2aa35c5d118d151a62e186090719519e0298051037951969b885b4a8c70214a2fc1f50b69517630e826aa8b31084214804507dd515e2aa9455819e06ea890c1f12241467e325919ea8a7093c19e4cf59916513c67a45f987c617e4411885d0ff2211a914d1f108f615049148860a89f024c05a534d8cd64d32a25c6450b89512612782c8a3071a0415c91830a49511e1db8448a88b0fe4019449189220fdc28f525f87c6497c9245443847e188a9adc48b26b550fe363863f048a0d8c41187a50ff20cbc333851289db0a6c11f84ed04d54dae056834d1c2d025605a809526d550ae1a7823f0536445431193438f02216a918d23122dd20ee9a191b7107527261548341139150860a39420a583168c96050ed8aca43b2429c68110a543fe36390fea81b1864a155383809e503299ac14926690e2e02b838a909b0f8c426535f8d5a4d7a3ddc3d30f75030635080c0a7034e0c9c0532782824c9a1cfc62d073d4ba62f592e8a8630ab4a1849d78c6e275a929c14924a505560298154a7ff05249ff543b81b24b4aa1bc0d923d150761e6941ca82f0514a0b53cd829e4f32992c14726494bbe06992eea6670884999532d82b24cb283ec3db20f910f61ac843c8b27058c2c952d9824a4b62222c3f30889506e06992eaa78708d40fb52d581b24b52968c0e525a120e609f8838905f1b2c417480f8082) (q (ReplayFast.packedGroup 6 0x18645e8417d968e1a1c0628bab0d4a14a45e084f3126224cc8ab885710aa21643e9877d0f7e1d74361830f06262bc440f85390a762edc949866b0cee19d45e892cb0bae059c0bc817d179228548908b9d06a602b422d819d080a045c2fb92be903f03145d58529178213cc42c87150aea2f442eb845b179246d45ce45298a521c0c5ea451f890a149c28f4529ab122e7440f8bb7090a1534294481f818a2eac2a0847b103e2f2434692358d5648d2ac4d58921ee2edaac4c81f17921a340628bab25bb15048a6481f818a2eac40f8527176e46b623d92dc903f03145d590f7176e15048d6915117390316ac48565018a2f4c5e88563103e2f545e08b470d5a1864343958f173a47748ab8bb7109e14f487a9180ab1f1a1c30c8b4708b649c442b940d103a0d943298a91052a175c067828926fa2f2489586990b6948ce38985338d0e4a32062cbd1018a0fa45ce861b07e62edc1f08b470ac62f5435695890a6648cc5e045338c3614f422d86f310ca218443387d3230a1c5420285110af2061450a40c597a22d1c2b2856317aa56242998a912b1e175c5e491b50189563e5e8861d246514ce30e8695232208fc14d88650bae1df440e8bc90ca618ac8da85b5173a079c22d826717820cfc29940c58c96467caa383d72636031423b481f97a2207c5e951238d4214f4891558d82c6021c1ec83df0895562e3828bc0903f186440f52338e0a207e5e9923315221a1c2b18bd50aa21b1cac489311266455c427919b03ae43dc5db80cf0c9651e4aa981bd173a059c09b83e30a26198c40f823d051e483c23983b1089548ce5e9856317aa48cc8c88b46a4671a1c919558997a218dc31c8bd529a62a42ac3c029005a0602ac2c0cf0aca0fcc60383b521d1560e067844ca62f1d243b99316a2ab0f74022805101d64552ac0c3e30c5202b420283c9256955fe29385210b2e55f60ad9136aaf745b452b5579816a513c12a833aaaef009c03d8128904f1b248f6847b104d1d5e1c683b5076e1aea299c53321e5006600c875702e554c688a834f03d654c442a51af849e46baabac097016955ce4da87de888b1214222557182da0f8ca5b85110ae2066aab7d145024555b62588487074955ae07e93f8aad30f8c4115489831e5222a54c62d2951147629e851caa0f1aa4a8354af8abe52ba216c04d085950ce2b894328e6f1a3c39b541580765052ab3c5cd18d947ce8f9901ca52f0ab494b91eaaacb1fdc3fe883710ba17d419655638ba228caab0c1e1042d557e14a949096534c7c59453d388aa4f4aaaec52f2ab718bc9845559809e012c266554982ce554a7ffc62b1ffd551e06790e8a6130d6c9845525900e15d2a8fd1b723d5531e1af8a74a81f4a9452e53f58bae295a9c3c38f242947ae15691eaa5db153ca6352e981fa4bb2956c6b92a91438e871860121e54796630853d189d18861c383a484030804310856b233103e606380f8a2bb033c0da4d1588b6186c3294c57890a4e1a60cc56b0e0d188610086ef0c421c1a41fc14523c91af6026804b0619049e34e84af09660e74093462186c21af462b8d1506c21af49c288650c6e08043658621048218742eb883f14aa05c40b781d71832208c1f1919d1451306610088a9115a0d842ce859f183134561b086bd18ae1af4100862121ee290a310c3610c41315e343940c98331c243b081cb1a291af635e820118c2080487b8c4f14be1a9c0b683610482549441f95510c7630cc638888989fa15449744885a81e0c82375c113057d1af61a494fc88c318242154201a2ba4ab462b84610dd6451c100450b8aca4d12100c2ad0d4e0d8429e938510c2444460c918510ce1c54431879510ca18dc365850b2a3e43ec44488850d7a0802956d15d0dd6451c3828c5714420f8c2308637245247f6a848a2ea2bb0d84230938510ce1c543758705228e4aa462b8a3b143e116c2e88a3f254a28b429f899a98af0d842308621a70a2184888952488c31bac38291470c4211845258a270a7a45744308a4b0a7a461487d866323da28d41f186ef0d96090431488210c7647f2230c6210dd61c148a383610d4e0ab4aa38bfb255a118462b52ad8dd6451c3828695255a2fea310c6eb0d2a451c9548bf11482188462292ad8c560904a9283470c5202b49af87a50bde1f4c3be8407255a4412310d2a90dd6451c5f88a4108c318849fa42018d4e15dc2ba846108be555c183830904420802aabc317062a46a2285c6630a161b2c12095558c3a208aaa3c16d0a7a1e8460c5535a54a28b2a65d00d032639429fac2412a4a0d1c056935f0f4a17bc3e9877d080e16b4882538782ce4b2a8fed2a5136545e61ee84b698330cbc2f885f727e9049e093808697fb0e3c25b499f86820d1c4f8499b89e615d2375c33f133653f4375824128624d7c42e863b10d2457429f853d133e30649528c4a933f1bac4cd833f0d4e0ab41b0938729fa09049af94310f4a1f4c42e886922ba14fc29c92e70c76267c52d92a5146d267e8ee863b0bde267c5fe94af254a11548bc8c0897fb4a948fe499f95562f9ca6594ae93371bac19f86a729fa551c19f8a4d048250c49af885d0c7621a462e915d133630fc2a092a51845266ea18885d10d2457429c824126be1e9c3ae87a50efa1f4c31b85ef133e266c1568361270e4b9c24283f323ba14945fe81672a6a) (ReplayFast.packedGroup 6 0x16949cf4d498b7a3522af3c5bd1a1557961e683d31b25578e69994111a894dd62d185a726e957866c785ad1a69577ea2995dd82ee05ec8be55db98da07ac59c54c7a98e2bdaaecd5d917b60d4c50d55d986920d1c5314cb5831e061465a55d79a1a096c6894d7d991a35dc1ff8d7cabab3204686825d1a11574e6768cf104ba31faae8cd631a72097464d55cf844a08a46954415882a0e92acdc5a30b4a136c1de55259a5216b46a253b3a76634229f6d3ed1a254cd61679334a9eb032c22740e781ce021aa6ac53b188d51ae2eb85a10b4651aaa03c5a10b4e4f0a9b0c00d26494d6e0859406a0770b34167903aa693295c2e68a5ca53f1a74a7a929ea5bf29742e88a60a577036c0a3818f038d498e2a884e6a1b73f647f8825d1c21427e2fd92de9247120c8cb452fa5761b621f6c3ed1256427c02b80510b22112a1f6c56b213e0fb4a92894087db15ac03680710a0a4d2449f909f1246436c494852f07d9436e84f9349127e248c29e9361213e015c02a86b9018a14d486d85bd20dd0fb624583ec9247248c9a4893f213e014c2789263125214f49ad8807100a461487a90fb22fe11e495680c4a6b7015c02894d50ae9498e84f9262a693427c02b8053269224a49ad848b09de1ae406285d112754d6e2b586b4a693427c02b805126b6248c9a4853d128255fe32383e908a54d269ad8923213e015c02884f108960fa422a84530aea191c321880526922502a92c06d00e25494282535ba13e015c028844b213e13c422a935b0a7614f449389412a4b1adc9b0c483085d4d6ea9291850e2643ec32c91d8a6934d84062509f8aca160435ac07100da1412320c6410d6a52ea5e9c3d907be11225d5d19f26f6551a2a5c2b517a5147e28f853f0a8230f228fcc210a7a305a1c4c51f0c1a185430084fd0a4e122c1c4442f80a6015c2774389885e12cc2588699071114960568c0e886b149429c8435175605fc29c88450a96427c88d8964a13f14e40bf88450a9614fc87b89949757149429c8bd925522f5c87b8bc30a7e2eb450b909f26922eac5a453498dba18948ee8b9e9757122c1f9911b2b36031449d893710ae213c40b90f523222a4c5d5824d2b09427e1a98bd6885f13f436893792afe10bc273438989fa427c9ad848b0712020c1ea9137269212caa41d2151795149629c931f28e203143818bc30a4a059c3518a170e02158c9498bd7175a19ac33b8b490d0e13cc8ee8b9f0c4a49c442b885510b21f4c3be87bf0eba1b0c187831315e602b41a9819d0336045c2b882f3080a079c2fb826c8a4b14e4292547182fe520c33b868128e110d65ec89c51382152a217c435085e185aae6c56503711cae02b872aab970fa41cb952a976f0ad45db455d89160fccacd452587e6149433a855cab930a9c357427b8c7a09eaae3c3492b5709041b1863f0cc155463559550a1ff18ec120862921fd1bc6ade87fb068e05b41f195c72a96144437895aaab8f09041a386c92a9618a433185f8ab8b059ca8d555f8c4e0d4c36c54c98482557a28bc34f0a2d443e1a5910ea98b063c72154a58c3618e414d94a529214dee1eb83bc87f31a74368860d07f2531294bc6d129921492358c6b1252d04362d186b90776190c95686830b9204349bd45e587ea032c22944098cc6195c32e86650bc9100e20485e70805570e31294b6ab830b8c25b52e5ab2e213a8b7c85d10b61b72330c66122de196c972516fa2de19543304babaa8e2eaca1a49d786c2275aadfc6190db14d563569354ab7b0d2431382410f4e21640b686d90cb60cb2928c16d24a147863be88570db909ee1af91eb0406478413d55bb8d3a411c107823305dd4cde99b8337067219c433b82bd0c06182c12a85b30b860e1c01942bb8576094c19e55b986ea45a2921d243222956de1cd84b6ab6b0d5c8a3554fa1ea466c23d85412a9e47c2ad9c6370a2d48d623d8541246956c60f58e16ab5f024c019524da49a1442ad6c1e7022e0b62ad5c6670cb217c42f186deab4b569436c55a9837202640de53a788e24e9a439c69d056a53d443955a7a27e1712ad2d1b70659132626491a307560be4990812cab470e9c8635471a8e21bf2ad0c34b0dbd567e333850eab3b1854211559b8c860eec95681ad08a5563eac780c4a6574cac3cc9134ab3351e45a75597a1ea4642acac3652461564e5dd959184022dd2ac7c201171948ee8cd923aab170f8c914558997ae08045c84b5b84022d6a9a4c66f0cd64d22a83c201140d4fde95280c4a7d709043ef46f586921bd29b4c55508954afe22e840901ba194a91ec14727ed44c61db85c297ab1ab437a4bd386aa4da25e8c3f30a492f062bb8575029a038ca094bb786aa0cda5d5c3a703fe541a5cec54127d620d25a3d51d08b6441a578c64708912a461ec83bc942b189432f8655226243ea499c71f0e624baa498c637245105f61f99546818b05f4062958a8a5318a4056884c818b14a40be80c5175624c4403918523da24ca498cbd102fa24c4499d2a9176d24c6294845b018a2eac29d899a903f1a8429f91808a532e745e885d7236a2f220becbd30a522f040628bab09e62f4c2948bc102fa2f540628bab0d5614fc40f857508aa24c4427853292632f4c2948bc102fa2f540628bab0d5614fc8cd90f50de617bc31f8831152252bc5db481f8d0e48f20becbd302fa))))) (q (q (q (ReplayFast.packedGroup 6 0x53c1b7457f9b22038c0988cc7039e1d943f582f306df127c6c942f39b22365c0988cc7079e13ecaff81ed020633720f6cd970262331c02086050c1a57fc66e805329ea45f209ac0e30262331c24f8d93029e0f3c0e787650d8235ac1b793dd1a664f9c113871e826304c46b581490afe07b43a38d5910ee324c01f8741026a34649ea80e1012636549018d9105e6365c2b88d89039e4e443b2917d0f36042c18d82fd19b90bce2bf81ed026a4f5443b8c931a32365490187471ab203840988d6b0e8205240d78cdd01fa0bcc090413590ee324c01f8747022e181433e860f0cfe168c2d385a5026a01544078217051e02440d392c8826b1d1c6ac81311ad636243a081170cfe19b46a293f104e60bec09a8a6490ef15fc0f6818f1a320654983480f8c0a183c2d185a703460a3c10b476b8b1e34623a3c57f03da1d1c649818f2bf91d1e1bf857f03da49e49ea457f826235ac11482251ab2501c69941ed8afe04c46b5814903da337407e8741023a445c1794741826235ac2d085a705824baa179c04b026235ac0a480390e7e4f948d341ed8afe36440988d6b0292045c01c867f0b4619b43a088770e7e1d1c4078ca900921c6c3b5938f1a660bcc167811d002607b42e689eea83f169c2d2803f2b5d4e3e2bf8d91101e32a4302860f0b42501c6ac913f1a8a0a34328827513b5203e43b873f00a604c46b581490b42169c9c78d3300864d6c67d80ff101e04729c7c8770e7e4e3c6ac8053026235ac9ff8cfb26b600fcafb538f826235aca038d3327fe06b467d48778afe445c43b421184620a0c1084877807215fc6c88741026235ac0a491a7009a35140988d6b0b424e3c17b8d33059e21da9c7c1170cfe168c336912b05e51d061df83cf078657e46c9457f8afe33ec07f81311ad605249c782c1023a1d043ce81170cfe19b417985a3225635141378d88a71f15fc67d80ff026235ac0a4938f023a1cec3b1941f1a32578ca3f8d58abc704c4a03857f19f603fc6b58149271e047439f876f0b46577caf193c58bae4f12a0fc37f283e34cc6ac95f52bef097464955f5a60610646ca541f8afe33ec07f81311ad605249c7811d0e821e742d0940705ee35646a295f722694e3e0988d6b0b42169c975c2cf03f634ca2bfc1311ad615fc68c92eb059a4c1e1bb8d76a5d715fc68c941f19264c1c0988d6b02924e3c6548d892bea4baa9c7c57f03463462983c0dd06fe35622bfc57f01c2036c9c78d588aff04c46b58149038e04c46b5857f1a66580c1609306ac0716842d381faa60f04c46b587630e760524091457f8ec61cec9294131a60e35641be8d19028e04c4a3f857f0ec951fe07081c68aff4c1c6ac822b06fa3464070814706de00e43a4871f2bca5812098c1310afe063c649941fa4063652983c131260e4e3e93c8c92a60f501ca0f8d328263580c68c813119264c1c1bc8d58826333ec098960686df0134b04413186f235641b7947f01fe04c439d818b023a0b04168938f1a650dbe2bf803f029604fc6c98cdd07be055411b8d3306de096c6bb5609a6ea3512b03cd192c0733ec098873b264515fe01c8d9127ca4dd46a291170afe35641be8d19028e362410e804d04e6194490e547f86de35da983c5a10b4e09749708d328aff4c1c2bf52f9a5f21cc2983d3071952580c649808b26ea351488b804d27ca00e40a394071a66086ca3f560386da169c2d093c31a6604c439d8d7705a248340498cfb01fe062c08e81470afd4c1e9c993071a66324ca0fc26106da35da983c2390b42169c0fb51179b221d1e07280d901be507a098d3750e8e00e46a2804d2c06337409f82212c0a1c6c09893071b2104c66a2960319ba1d1cb0281310f860f7c1eb8d931b1e130c88b530781ca038c6ac857f86f23462098cd452c0633743a386730cfe19e42d1866d0262364c9d6838b1b1e581c98341319a8a580c66e874702ca04c425d95ff1b2e15fc282413181fa04fc0989607860a3622b02ccdd0b4616941df83c71b1e0ef425d8838ac0735141bd8d59043a013401c95e52c061c6c0709600ac07051cb00c37d1a3157fe25d85a30b4a13042638d931522363a97fc04d04421c6a975cca900c64bac97f811cabfb0dfc68c55fb817e4c5c39855e5877e57941e395f9ab36363aafbc2fb1b11507e6548c931ab24e4e048920c901f0b040fd40638c0a183c03182058526577c147406399523624afa808b01a6507c39887730026168c2d382171a8a018c66e810101fa0c1467d8cc7040a087c10d8d6b101e34ca031cca91b1257d404580d3283e47443b087310ee603ec051805300c633ec90280ff0082331a031c0531b1219cc30281af0342365c37e8d1928d6018c02092bb198d018e2d185a7042e3514009939300c60d8417d89cd1ad6064c1b88d7680c7081453c80630a7a073aafac5a30b4e09c413c95f4a83f168c2d380bd283e09c4afac2171a8957ce06a80e11949577e2d185a70462084a4d7d5df00aa181430789af2bbf19fcaef55f18082169c2d28099020a00ca36fc2410dbd14be0c1852eabdf1d840e355edabda0d441a18bdaabdb298c1a28a1aa88b335c2de8cdea7e3181430794449ad335a4688819127e24e2466055eba71201ac90540bb811e02ec3b055e79a923662ab3d5e71a3551aea3585a10b46559c63955e987a60f446d0539f8b42) (ReplayFast.packedGroup 6 0xbc49fd95e927461da2669c86f19a60bc26cbcd030306333a669cccf0322360c4d3c371277921be03184150c0a1834669857f2712015c226486d808e168443785cd0baa21b4034486f808e16842d189a710de176c0344cd380c610549de93dd222e4de49d582f1279a57a49d1806319a60dc46cb4cd38b4634046768cd30076089c02587210976130c7c38cfca22f4ef417882e52756340c6cbc1871b0521de0298876994f329c6574d95879e11948e084fa9b27038406d8c869b23356438d8727015e326a6c7c3c707a6366a6acc14f0282338a656c04f009a351a649c14f0a3b05346b8442d807600dc64143ed81c632b2178c063085a0fb46ac80e900a2011433f85a30b4e1694336851d06ee363c25183dd06fe021c1be8c9305e200ccb0180c9042e08ea6c7c37d2779362668086c119e535de4fd820114193566216806306ee0df4254867f0cda0bc4b018ca99976168c9e293fc87db10b41f6806319621274657837d194f1b046534975820220fa216c3ed00c63284654842d0952348a216cd1d07a232e44ba8c8101be35dc2168149029634448aa8d20885b356468482111a160134113803b008a1c6c39d842d25e633aa216c2111a1601442d385a501324d6c0198cd501f610b468bc3051a2d35de4ba8d592ba935ae33e867f24f204524bac975257935666918d191a2212746a2c6c11a4134662d085a725c133ee20f92bc998b169c2d28051012200cc649c67d0cfe069c0d1811494cb220c100887e92f70d84a3543ed87da4eaa4bac41f1a4524be09f956a925719f42d085a50cda0e941ee84b287db018c53283ed1256348c2d085a5083e0e9403f80b6925702e4302860d1256348a1f6ca650172018c302860d19260fb4495d39f0b0a11322c3c58703160624646458798f606346624585a73e0114302860d0cfa19fc2d180571f0e481422784a909c2045228ec0450cfa16842d28083010201b403d81631a320e921f6c0b90c0a18342d085a51ab211341ed80f5074a0fb40b18d4487db340c05c860d0c0a356422683db01ea114c2c281a907da15a4a35860f0cfe0cf42b2867d0a460114047851d010e08646ce8c9b1b4e339401b80d30b0e0f1497c451d8b4216941d285fd00de33ec984897502da249c495893f125e1a3428e497580de16842d1897487db183c33f833d0cfa183429180450ce619e42d085a30cda128c904806f07da340c0b68975930625d42e5897a9ab3183c30680a1008a19cc33e867f0cf2168c2d3866d00ae3e1c902813921da128c9044c938172018c302860d0b4610546498f870aca113a6a2c0450cfa02040368d19824e33ee33e866d073a12cc0ad942d0251324e3068063082a18148b244158b4216941ed841494cb02e403186050c1a29946498cfb1a32024c8bb844e9a6736b46ce84c719c9346605c80630c0a18342d18d190342114c7c384bb199e326c67288390116034c3a5873323d1346605c80630c0a18349cf844e99bf4e2c68c84bf0982337a68ccd9b098e338a67dcc930172018c302860d1952113a66ec5a10b4a024c20f926528b5331e029810b283d32a69cf8d229927018c654939f192532a605c80630c0a18342d1844d0aca3e1a532c0630952299464984a91b59324e0d28d2294cb018c25484a3017219cc302860d0cfa168c29c8d2308a606842748f868ed71814227413587b2566a031cd9500c61dac03181350b1a364209ac0630ad604d24aec6730cfa014c02b84ea82630144948406380c6157c098478784ee1e1a3a7c15f03db0f7c282413183da04c46c986c11ad625749d58d950e020df41b885371a3235dc20c874e92bb04c46c98d910d8235ac3a385732c011d1e2d085a3277507b638393ab1b2a07b43a38d931a321b041be8d6a90ef040c8be4801a57a1132098c131198e127c6ca474f8326324a3a3c131198e1d1c64995eb0e9e33ea3a3c1930e8d1d3e0c387478dd235da2a1c66d06ee1bb2031c0631b29055617e937e80c7018c0aa8c9308e303cc20c80b682ab04c4663849f02aa365c6c9856f1a320ddc1bf8d7704be35620aacd9700c607b46c985430262331c339867d0cfe19b40aa8507252e480c649857f08e232a22bfc0512be1150e25d84bf06de363a238cd97285e20042a1415583da364c0318d970262331c02086730cfa16842d3857f097613a421784e502a6040c21b83b122fa32a402484710a6a4c0c649803701a61d1c0aa81f705d2346469980f7029e356411195e50e411d1e03e847688e307b433e86731b2e018c2bf84e5086e32a4024842f0262331c02084e9020645f404483b126f2054c6c98537083211c46498087006e034c3a787bb063a35aa2bfcd9306de363c25f85a1183a168c2e68c1e86df168c2d2937a85e702b45ef41ed8262127c663406380c636446cb8131198e15b41b740638262331c2bf8d191b2219cc33e82f319f6041424f8d93079e07b43a38cdd09d220fc4ae941f2be2018c64947478262331c02086050c1a014c9ad844e85e704c46638d911b2e01040b3849f1b261d1c17987e923a21d145328cdd00a6040c43b917d01220224a1b8ca894cb0404aff812e90ef01040298103034e48123a3c131198e05140a88cdd1ad64de49ee82e51a6635dc3a3826119251d1e0988cc70e83040c020805322fa18143068091089d15fe0988cc70afe)) (q (ReplayFast.packedGroup 6 0x225c38f4015800a018c093939f2bd20bc42d18da9002a32640918f8709c212a4671932727ad048e2c28015000a32640318127273e57a41d782f100c6049c9cf8da91b42038c25493fb27ae4c9c3f48ce3035e501200ac2f100c6049c9cf80051b42038c2c295e90b421694254841f27f64f5c1d2807f07aa0ebc3f492f1280900160318127273e0bc42e782f1000a15cc2c28063024e4e7caf485cb075e053c2d085a5039200e438d80690e4e1cec3e5886d074a01fc3f687e9280a00549788c96802b36640c79325264e048c00a8ce105820eb499795e690db018c093939f05e215cc1fd841f192e063c408d361015d0726178800500c6049c9cf84a927ad00162c28063024e4e7caf485cb075e0bc40a7830f000a0fec254881110da1cf438f87210eca226c6648c7b196612fc66881af196a072244dc3af029e0c3c39e87210fd2226c9d5818f192a130c25f8c7d035e327a44dcc7f196a4eaa436c12700c64e7caf485cb000a0fec400c6050c1a2002408c063273e0bc41f692bd27c100160938063273e57a42e5800483a3063c0e84769830a510239ec039007600dc6698c7a875f4dd4656400585e2053c031939f008a16841d787690fda11943ee87e10e7a21b400284a9199200e4991806919fa01249d7935b195500163da930d000a0eac2e689890a62252a3f6c2f1029e018c9cf8d99009e12fc2618da519c206bc67f87e90952332a3f4c18311411da6031939f05e2173e06883ed27c20244a2d43af829e13ec3f487c10b9e038c07083ed1b3235741d782111a91173e27d87ed1b2a4e0c6cc45cb80c6049c9cf82f10b42168c2d283d51f0e0e9425d84a907f6107c29885cf27c2172a2e7c12700c616842d283d5074a107c254939f05e236a42b993d70b9e325a2e5c14f09f636543f88c97199600dc0c7889700d1161603181270b9616141788c93273e57a42d085a509521da46b88d6f191233042b980e3083e00e41d283d51ada013c390871b09861cec66d9323198e33ca3b4c063024e4e7c254889b0b9616141788c932bd22044093806309524e7c17886c11b42038c3b448a181fe4fe244dc0390d823332408c063024e172c2c280490d82326467d8cae8ed3049c17880630e361cec3608ccd19324c8c66e8d008b9716842d38219045a089c0fb8d2c8b0b049c17880630ed216140c784a9198116160318127273e1da42c282f101b600dc64995e90b96502c6b6476980c6049c3b486c1095233323b4c58505e2324c0318127273e57a40c785cb0d821da46cd45cb8b4216941ea83a50a624efa2c2c2f11926018c093939f2bd2168c6d485cb27ae16146b8822d0ed2366c7c384e1264e338a3b4c22d05e2063c06d80370b42169c027871b0e76048c92982c103f634da2c2c2f100c6049c9cf85cb27ae063c6d480db006e324caf480450ae635bc11685850b9e3664027871b0e761814306801719c2014c9ad844c8b9f0bc403185a31f0e13849938ce08b0b0bc40c78063024e4e7c6d480db014650142e78d99088616122e7c0ff28e5172e03184a9024f049c33e866d09660bc42e581850326369c6818d83284a1b046b945cb8ed2326a216c3c50e41049e4d387690b46169c093807d01ee084c2e7412785e236440a785a10b4a018c4d383db074a0fec33e866d09661da42d185a7024e364c45082130432326c6b1842d275a3e1c6c793af113615fc651442d85e21da44d385a10b4a018c1ed83a51b2219b44508c9b0b4644ac21685a7042608640938d93029e0fec33e84b3008a21dc04480af0b962042450c1270ed2173e64d8d3d05e21da46c98d91029e16842d28063134e0f6c1d283fb0cfa19b425980450b46169c01b88a1275a3e1c6c78cad0e361c9c0578395011202342e7917d024a04140fd95d28b9f014465841279b221da42d085a32bbe049c029805712ba228c44e888d288a130c2e791171929049eaef8063134e0f6c2d085a5074a1da402281271936445eaef82f11b22053c2d085a500c6269c1ed83a507f619f433684b30b4600dc06d88a1275a3e1c6c78cad0e361c9c0578395011a32c42bf8d0291430bc406d8037029e018c0228877011202bc3938d4d07a64bfa408c3d31021049e33e85a10b4e08649f4812703f1226e01b85a10e3e0974394913f288233b22e5c5a10b46226c45085cb1149328e01b85a10e3e1ca412e8395227e328a6c8c67d0cda018c4d383db096616842d283a507f61da464c82f101b645943939117006e36446c78d4b22aa4bfa8b2c0af072a0234657857f1a01455664c93cd19260b949ee8d7f04c234da6c8c9a70ed2326488b8d8f1b36013c17880db006e16842d2806307b60e941fd867d0cda12cc022805522ca32bc076857f042234046af808d045602bc6c8872926f24554093516581b600dc2d185a7072a1ca41099155843208cc649930ca22f16842d2806307b60e941fd843725de32ba4d3cda705e2368c07180630b4216942fe87690c1a10a41d283d5077e24ac9d1814f134e13ec3f687eb0eca445c64d8d9d006e06140c9804f1a06360c8d39425045a35ca88bc0e303a1269e17880630b4216942fe87690c1a10a41d283d5134d334e64193dd1911269e66993ab134e33da669cd9d098612fc6d681af19c91da61788063082a1da4437c0e31b451da6031886f082a368c669892b07f6) (q (ReplayFast.packedGroup 6 0x37406980151942343421d8437002a0844ab38d1b19aa00141c786730cfa16842d18d2709de131c61394072765018e0318c95002a32040488c7901ae039a048c015190210dc091406398fa024463d80fd023a131c002838500c5047600a8c81193e04740d58c78823b327c0488c7d023a005464080d7190e31ec02e81a506e631fc646858725d20b0416892e31905047606c80d7190e327c00a8c8118f603f4002838500ba018426281a506e631fc2c3808f002e1ecc39c873f0ea21ef40ba83930b562132048cc7d002a320404884bb098e130c64f8c990b06047463c80d90e9e325a08ec01519020474091cc9701ca039e1bf8c86812300546408005070a31f402e8061012231e406b8c8701ce327c0d28c7f020204bc3a587c5075a16f439e40e7874e1814306853908a50246002838518fa15fc63f80598202018a00ac061000a036c06a801500b24f8463c8211190a10dc64a83850b7a024463e80e718fe040408e83ad26424ec208ec437192a131c21d8c9e81cf001421b8c95070a15fc21d8c7b193e131c18888388123036c02c801527c2035463c8211190a10dc64a85bd01ce01449ad809081cf00142d085a3008626942d68c828123036c02c801501aa31e41088c8527c210dc64a85bd000a19cc302860f0cfe16842d19407190616b4648833d018a06cc37e897b1705016600a805927260fb2031c05d00c2039a02cc0d500b211c4658405980b2480c0288cc7007e02448be80fb00c6339202cc5a7002a16849e1843b086e016410880050ce61814307867f0b4633bc6768cfd283a07642de87c90dfa0cf467c80c50eea51ac1b1933280b3033c2d380150b424f0c0488051007e45f407d843b086e048c33f866d0ce619f494b821103820174002838f0c0a183c37e81b9067a51ac43b80591992351c69a95e1030607243b7873f023a4ffc16881268393504416882cf024f35e41b68d6c80b3014401f809122fa03ec00a82110b4e16849e1805900ba0184002838f070a049c65e95250306072439c87c1075212fc96b85911a95072610885a70b424f0c6948051007e02448be80fb023a4ffc1688d3f06da3502093c005070a168c2de941d018a1f0c0938d3106c60d8453f4127800a00f42d085a303b216b438581711885048e33f866d0ce619f494b801504220164002803d0c1e16842d18d4f1a76341c6cf81d9070a16b42de941d18861f0c385833d02e22f22073d44d025d018e095805d00c2001421d84371a66367409783852899005607080e32be6364c6ae80912916358a002c06305e2049c00281d11b25001617881c9028e018c002849d0946161400a9399038d0056031800503920bc420a8123198e173c991873f002a0ebc397849d07ba566c6ce804f02b2014c0a38039008a368c1e1943b234e32c410c80e68247018c20a839505e207240a38039024e001424e81230e7e368c6b18ce50ae2012c6d684d31b3a0f0c11591a682470e5417881c9028e00e40938063000a12742d08da31ac633942b8804b01fa005c6d681210246134c1608d9d078607e48d3874b28060dc46b982cf05fe34e417b8d4c83f316842d38219044607e469c4585872a0bc40e481470072049c0318005093a128c2d085a70ec61d9c39d83af2732005420a8cc71b4633942b8804b01fa36b409084d3058236741e191a7043207e469c82231ac50ebe031800503920bc439d9323093a128c49583fb075e005c2c285cf198e33922e7c063000a1274681458580c6001424e8c9a872b0e540318005093a128c495846f0e8d0ebe393873b10210e561d781270b0a0e54116822b1aa516161e885ce872b16141ca81c928420bc22c2c3950bfa018c002849d094624ac306842905e207240a38039024e0fec00a8da3198e0f446b193cf19ca08ac236804b237d0ebe093839500c6001424e84a312560bc40e4814700720fec2d185cf0b0a0f443a384fd1f0e4f3c1d791c28b0b049c2d185a70432084c69e4395824e0bc407180e11ab9049e2c28063000a1274251892b07f60bc40e48c9b01b6049c6ce83950ed2340a093c063000a12742c28c9b0bfa128c495860d0852049c1fd843725de32c21cac2f100c6001424e85851936036c251892b0392051c01c812707f60f1c3e58cb1072a1ca4393930d25fe08b46a693751ae51f2e0318005093a161464d81c905e20114028821126b635349c68ce48ed34c8c95b87688e7b577c642458580c6001424e84a3199e49e40318005093a0bc42c2873d1962340c991873923a250ea2c2c2f1028e49e40788063024e001424e83dd0946011433e867f00a20244108917d01f604540ac959b010e32b46ce82190b0a0f1c9fc45cf80c6173c002473d80c6001420a85cf893a368a2e5c3c7234d161603181d1882a001424e886f05e10726031800509461274667412780c6001424e84a305e24e6493c80148247018c002849d05e206446c1401580c6001424e84a31b2e0bc2002c005043216142d085a703ee4dd49f4400580c6049c2548005199a0bc49fd858502460ebc0318127273e368407195e90fd2340400a8cdd1931005600282f100c6049c9cf93fb199a368407181230072366c9868765002a0742091c01505e2018c093939f000a36840718585061e57a42d085a507aa0e94254853107f6107c9fd8ccd08ca326439e818f0fba) (ReplayFast.packedGroup 6 0x1e400f80770ede13f490f833d0aa213a40d68375051e4524144476f8df21a643b746f980f21bdc3108043008a4c6437c873d0edf13148d6895f0bae259237cc04500864c642c186f08def0104022848309fa12d2378c9ab0bae26f2310c041008a121429384b68b9f0604aa945838e0a01e21b9c6372b150a4e03c8043008a0a4c39d82c3a6322532149c079008200fc02286f905250aae18986892a6101e603c85cf0ede0a4e2eb895280f31dbc2d482c300f2160c39e40798ede17341618621052601e4262927d121e080406240798d3a173c03a8041008a01e49528505096a121429b42938ede17341b9807500e600fc021804500ee01e414982ab11d24a9443a850511be02b42798e550b5a3872310c0750082011403c84b10c421414952897885570dcc3b784c50d4249c442a878f0b9a1a2415592a5121e07ac1a7855d86260a9c16942ab80ee01d4190801d00f2141409d85db0bb200fc02181eb05561b041898e1d015a21f2155c1eb24e221543df8689008200fc01a80432a62385477a86c31e8e0a9c15580ab027e13cc025921a85271dbc03a803f008601dc47988ab06420c4414945598ab2157488d4373858625bc3b78895090a01d4020803f0086011403b80790de2141425a89050d3a02b4471832103d60c4c70a42c380ea01e43b782c306e61414378c5cd254a263a1b9c4c506e646b44ad84830a1617344c74373898a010402283e3133a1a5425a848312b648a431b899485870b0c1b984c50ede14f42eb86890d42166436380350dee537c91d87f70ff6201442087e5106e219c8bf87b30de213cc8d190c70d8615d4aac83030786176c47d82a917811ece26286ef267d1bde23d876f098a1bbc3b44373898a1dbc29e85d707c61a8437b8861230a47b41b947518d3a1a5447946f1898a4a94492820111fd0dce377893712ca43fc3a842c38ede17341b984c50ede175c4de807700f21a2435085990dde01d4020933f254a14144b2927d06ae209c2798321058623b21b9c4c50a7a492c3b7925f02ce11e4262917322fe1a248a683730f660804378887c8f670314952892486e7033c03a8041008a01e41279453067245a433884b506e614143d8c56503751dd629e951c8edf173c26286ef00ea01cc0208043008a01dc03c9319129a262c4d4847708b6242c100892d24fa2394190831320623c4c168870706ae42722e7c4c50dde173c38347698bae17344b28751a54a4cfa39ec97f0bae25ca39dc041007e011437cc53109621b7e2c88420898b13144e0807500e6010c022807700f2175c98c89ac8b07121402080450d2a160a310c0750082011403c84b1223e14122e7c03f008a14d431785c187d210aa2d5c59923a9161e0f5936a8b0b097c81444c58e06536c03a8041008a01e433584c48b0714b425b45439dda383c0c48f92898b19d435b8505096910963358675096d105677794bf1f290fb66e98ee7030a3b521d7c14d1e290e5649681d112790de648581d112350db6480831311c10c4648d831311e50bc631386de852707ac0568e14850b250c2a0894683f3469c3d841d98082011427e84b083a31a4c7ff417580aa014430a8609052503ae02680491eae39e40e881d9050a37b40ba862d227e3d24075825d1eb905d60248e791ef607e40ba82851bda255405688a4850b01249ab8e7883b301347ab81d922563d240248e7905063d7412e93571bd908261ea862083b33dec0268f57009239e498f8f7505063d740ec865103f310dc7c041d9922e270c1b09169127107460248e79009a3d5c7bd8ce919ce074421f81e103b2083a0bac1750ca23d720eccf7b009a3d5c0ec8ce9009239e40e883bb0b82339c21f823d086e3e041188f5d0ca2233c4b389170d6607e494989c283f3012402683650c7e0a048a586f883b33dec0268f5703a233a40248e7919ce558421f41d1809239e40268f571ef633a46738285087d07260bb82bd28a505d60268f57009239e4098c28301d708c407582a2824f19441e8921c824705049e0411d892e129434140d1a492284a048c69900bf284c2eb8a1680b31c1450c40178bfa150a009c013002e4c0c20c935700b2017a030c005071e19f433684ae80bf358c06b8cb0802f005c02cc37f00b1005e00b8059002600fc6628060802f0164009805f01a2109400b40638dfa1c1a00bc15b0cfe16842d3866d002e04a403093c306e60bba02fc0590026017c00b837900c34fbc65280d91ab9017e00980d108490166009801500b2017c68e80d901ca328468680170afe35aa02fc01300b200549018d2280b3004c02c80170369016602c80150026009ca458d2280b300540098d1d01b24d5c6504017807e169c2d281308027018c06e801701224eb41b780131ab6336406e8d5f098600141c280d3194a01742bf805919e10176002838f0cfa19b425a4013802a047400995df06f2335468b8d0a8027047403180d3002a004c10883791941004e08e8091002e4eb41b7801500ba018402f800502460de46908d0b2ace346c1c284c3075a50f43e480130411048e08e801506f2335208ec017002a0dfc073cd451a2102460488062802f018c00b809181be005468e80dd06fe357200bc0050122018c06e80d3194a10dc6ad838519b2018421d8d65098e0ea43db87c301521cec6b18017093e32fa048c37f00c6)))) (q (q (ReplayFast.packedGroup 6 0x239a19dc905136e00ec1ac82b5067608f488245af8d0a24144db862f228e46c44d1869106b6239a16cc905136e00dc01d803d00720b640ce875b0e5a1f4c2d792b51346253c8a385350746019472b8f2d1f860bac89b807b24150b660b3816d018a24144db8037007600e41ab8337176e0ce415288e7047a0b643c8826c920b26c4482890b129e243c4bb8619006e00f436e88570fa6100c22d90f71319242e48d890b0189246e48d885712422414adf491b9236248634691b51345246e3be872d07d2186401e8005007616bc4d1862d0f8e232c48ac037007654ca487c90b018a186401b803b007a0f8c20387cd0fae1f4c8cd878110ae1b748ec833f0cb21a3c28988e702ce0ad419d823d049e09a414d88ca9217242c1a5889e921726c430c8037007609048f0826c920b0d4c44f490182860bf4995487781c2048a00dc01b10ed23fe00d89ae91f7006caee48f380364cda1fcc01b07f11cae00d872a91db006cac248e980365632472c01b29b10e6600d839891c7006c603449180361242131c01b04c50ee600d83b891c3006c89048df8036460a46dc01b1aad236600d907e91a3006c92348cf80364b02466c01b21d9123e00d848e9193006c90748c780364812429c01b10a5230600d90ea9157006c8c743ef80360fba452c01b2329228600d91388067006c01940878036021a437c63f10dd226e12f825b1b65225e12f825b1c35225633e8bfd0009223e36794f8910f456c287487d85224c12096c14302591a6e1ba869a89db18e42764621879e1882399c3050e65048e08081228a930ad494f43898a920e22437c6ab17390eee2b283ba8f8f1b4c8d746b187d24e9a1fac35f0d6102861fa80a08dbf1a7436f45db87b2176a10dc21b0f8d05f62af817c891b1234a95486d891a572a435c69d24b1216e34e8f5885df1a7417742f58d3a0bd2075c04b01d517a62f494b29097051ca1944ed8c3a13b239bc6c50e6d20ee1119414839b1b240e647298cd651921cac68b254500461759370800f0ffc0058729015e001c00883948c4315b4310481186a60d3c4fa47eda5ca47623f4c1ff09dd1f162fd86010899111e0a7814d0d85110622384410c2d1cce139821d262d1c463888e5f078a3962388c3c3079e396a103c04d0e22081a1d4c7330f8a47a400883a88f97088c13987c68f9300dc069870e8f8745dca4584b08b931b4c15a887089df033c32592228777006c32586b907761724aa385e5041a463c247813909dd1ef61ef931a8f6700e401b8dc88f3f0264425476fa87204ca3b4c27704ea419a3a8cea31d3609cc759473d88b647b429d919b100a266a39dc61d047e0a6c1334719854e0c4c02146f9805600bc0c046f7828a050c85846f5813206040d891dc8de31a7415c82f4819b051409740a184a2033405046df86b2449a337c7a710ba1fec42d85130bce1b72330ce891fba09d47f246218296130498745f981b202fa2edc4db25ea00bc1de44c585fa500a1cac03d07fe0f249124379a3d646dc87e436d847e0d1ca48871923d509ee14d94428037006c26241d186be20ea03bc2cf1f9901d623d851280e7063c0c18df2808b091413d40438d224a82020c6a5104d00fe36485f8803f3c14716818f1fd10076156945c80370db402281d10082006c03a8073007e010c03b801f06420a8c1ca8357003a26a4472829b062641c481082611c510076020801d053601dc03a8321007e010c47681eb062640ac12f8e14803b01cc00d8077054601d419085d711da0c4c00e401f803e0de21b6c01f06da0e541bcc9150bae0de21cac01f040224dc2eb8394808b007c3788699008601142db45d985a20b3c71b45838d3a449a28dd4df0cbe43c2161c2a925cd0076021801d0b5a4082142c51b0301010600d88cd003e006c468801b03a2176a00fc01f0daa466200fc041007e011414284b10dbe011400f85830086175c16142858bb2188437b801f0b06186431b8531110e251c4a182850fe61aac3fa816d06a224841b688da8bb3007c2c186990bae1cec4a6401fa4e2007c34c85d921ee1cf22ecc01f0d32176442790f50b06006c8c885db8bae23222ecc5830c6e562c00f869911fe222448585cd121d007e42790f50b0618dc00d86f70c42176446389592322007a2ecc84f21ea160c31b801b2b1623048c888fe8b07160c00d88cd0c7e176434e85db0dee18844b2958b12fd176e34386a10036233431f85d90dde010c022899523b2213c87a93190de626a429f87688bb3006c0218583119a254c03289a90d1a1e7c1b689368b9f0d2433045838c4e006c48a86ad119a23b41b2863f0d1e54821b6c04100861a741aa912686234604149c78522b1099609d81bc83b31ab437a4079809624ba01ac48526b9007e35586f323e214fc48090f71209007601f8043008a40bc71d825d20e9006e37c801b0ea21a642c189ab03d61a7414988ab015a01d401f804300ee0c841888e14803701e401a8527003a007c00d85ce806b0a4c31486f90d0a1a74262801f006a21543df86a100f2010402284b103b213c43b786c321ee0db201ad1150db20d2446c401f803e093c37c86990d3a1a1433882930c5201e42b5921f067a0cfc36c885710b21df43ae90f702ce00d443588e112e6223c0f580ad248617642ed819d04ca051c9bb401f849e1be4338866f0cd6) (ReplayFast.packedGroup 6 0x54b2651c6b3141132863259582992f18dc4d54bc98c962f2264ac16d065a46e441a42139dae3e3c0c78df883c7078c1094c9393f228ac1b08a0a99230d7c5044c899f5e3b7c1678f98990b021423b4c7fa07e393412e908898fb28bc2a08a3a98f72a8c2a08aae98f308fc22d94a4922b29846288915186931b61af836316b9309e0c481851dd10afead4818083cb079412b8027057d301e402857697fb0a9c35695149793033c9104bc18a7a0cec430917e973b1f4c8c2871510412cbe08989b98d0648e40c04897912e26e223ac19503263bc2239c47508e6021a575caeb0a7a14fc5844aeb962a15045854ad5964e2c7c29d8b12933b457c2c2c58504b6098471a45858b0a388200ecaeb15f62b6c535801d16350db614d836c905b20b47048ffd032a3ba2416c82d03222672563c1ab0f89299e1b289cc9387392c790818f200d27065228a0f06c227f24acc95915a926f603f8085054526e681b825d1c8926de12e8e469137226c749825d1b7526c6067937c929b0d1c4a649af807a00ec01b8e18935b26b45e38b8106be2b024d6c9ad151a0d945a149ad86c60d8453d49ab82da546a183c6ad060d255e3fd875d12ad268e7fa8fd3059e3ba24c3c16d110d0ba6174942d0301255e05686292ae125361208629007d23e6314890c867744448c2816d2852143c2fb833a87831a7415a835907812396347834517a90b0e1a182c290a340d484d82cf1e3120b6a628f1890430f8c30d845b129a14421fcc3e30a290fde1fb83f88f9f15e442886dc8eaf1a0c257838f00091c8e0a681c52825066e0cd872312fe1c041ab8b7717261c148a38b8116ba1cf45b585c90ba22e3a0cdc72303361c0457247238e0a066c4bf870106ae255c3918b1f164e0f8c59c845b0f9e19dc3ab47cfa43e0cdc53a8167131d1d5e39e8b130906116c30d83e30d9223e44d493510eae0ce40bd80330ba22cd41dc94690736175c5974757847a182c127825514ea239414d8639166a52b4329472392ae1a9c1ab89a926a225fc380927d056a0b245db9163047a185412a81670eae31444e28c6315a229844688033015a18a43918c730b9230d48f687f90fa6268c95a47238c5202b41f186c90b3618f4101890d0e4620843fc87d51026144420285bf0a72495a3abc23d0c361d5c55c8ac109261b241f1845b0e7a02b455694b70b921f342508acc8eaf18e430d82550c2a0a6c3ab898718822914468803308b602b4329882d0f9e17442018c4d13470e3c1db838c8eaf095430a83fb28d60f8c4c789a308b62344019885b0bae31641cd875692af255c1ab819b0e02451c58349a9857a05dc19b495786ae4d44380843d05922edc3728177228e095434e8957006626a41cd85b2935330144d2c5d7181d262e22d898e91af2e4c5ae845b1701066e1ab9351033618ac34982c111ae4cf42da491f9e420b3c81e48d7833618ac1ab914726a21a4c38282c10e0226a412782550b66518c1cd89a5123e0cdc15e8033116a255c4e289a311ae0d344c5491f935605dc48f49aba6a2268c0bb80329353066c3158357228e4d44349870505821c0419a8339057a16cca31839b134a247c4d18690934f293c530845b1455268e4ab89c508b6268248fd3510c561a4c160817b0066015403688b5123e22141a689a2934b25bc23b888501ea0e021d0d31b074248524d1d09d216e0bec82d499d9dd2064c6ea47d186261a9c361469182f600ca0cdc97f0e02066c62385d718a1066e4ce869106261a9c345870114ae0d34636861d0e020d5c382914718b2301422d83e3015a262ca5b8ac70fa21f343eb91a10f7e466c3af81670d8614442b7819a8d23267438083570e0a451c34885d718c51a463488599054e175c6078041186a1734953499d8e022e2438085d7172526563649160931f1874364823f0c720a6c329882d230a5534410498d82fe23024c5c23f294926268c4820e92ff0d5c291c4850a5a4d9c300817f0a4525ee1a683fb1fa24b149b54979a90221924bbc62f12ee4c0c37290c092ef1b9472449738f26131c2df496f8106496a4b3c62526a647b2149c293103d259691d884e92bf45e4259495d8c7618dc945495b85ca4de24acd4c706c20d9453340ff81fe4cd24a9c2ef056e083a4a8c2fd039e473c09643fd8c3620741fe8822929f1a8429e86f2929b15e40c294b69297038c3618447249d251e2f785eb2a19221e497853d246d195632a865f110d15261aa85489287059c41a41278456049a10ec21d2bf524f617e8132926f08d4177432f855a05b4197492f8a7a219c95743298cce0ca2496c3bb16cd24ae8da8c26924b0f8c8a791d8818f031c0ea81bc92431a5425a491b8c4a0d4c8f09104922b47b40b69426921f07540e98086921b1b24ab4490b873604940194905825200b40fa48e7914a0e32465c037007a38ec3608e54913f18b4369861704aa52a401947919cba16f47134781a7960cb23adc61d122916be31285ae8e5b00dc01e895112fa1a1631492b48b5f00dc01e92b485b30b644bb8905255226da16cc89f05b216bc0628905136e1c0438289b9131a26c429e951d10ca1df430e834d122a239c93e88ca8b5f24144db870113720804486433b8cce0cb216cc2d90c3a26c216cc2d90cb200dc01e85af129e0f8c20387cd0fae466c3c085132a96059c062833b0d16)) (q (ReplayFast.packedGroup 6 0x1964333847b104e0c4c8b681e7069a0b4a286c3570336451c24887850a1a17cc31b894f10c24614431853d0d8e143c1ca816711ba23cc2e88b00904f2be42e892a5160114360cd8637129e21848c288650a7a1434288866302ce0d5c0cd86370d8e0ce411e95548f0b066c1ab8491228e14f431b894f10c61efc4338715104e0d5c8a388db0aee13cc3c249338ba22d5a46dc35726a2451c56b868b03361a840e085730d860c3c8b6933d0701209e4cd8785969e17449528b568a371c141ab84630a5a0fb4315819b0b421e144538a050a3646444ed87c7a6a21f1c4d488aa8a37066c1ab8705149614f48a38a2707c621848c2851102ce46844ed83650a351e16382835708c614b41f6914703361e144f2849113d51e160cd86370e0a0d5c231852d07da451c345878513f2288429e8bfd08f6174450e92a514491e160cd86370e0a0d5c231852d07da0f8c914849123f917161cd803289230f8c31b8ccf129d0fb63808a4513fa28ec1ab8a410922218c3df83ed13d2174451f85c5145a13cc29f85d7147a118c5a38535143d171644888728923224440f9191145a124c8b4921f077613bc14f90f887db1a2c1898a410d5a28ec2e886c3147e13cca9a4327831606346e442dfa3de0fb210ec27504390ae6398942e81a3080453040c98e02298202cc05901a203241008a048193034416f805900ce0adc15286370922219443087d3103a44442e282410c3a0c9c15c862b03e6118c38289ff0a6a03244fc45c580b2080406840c988b6194c12f80c92531128629a955a89230344033938485b714f451642b999b62812068c0d10c5619dc2fd95a70e024d22068c05905be1b2c33886ed0e0a1c045278a610a6a4d9c51589a7148a0f8c39e8a390bae295c12085b30c360e3c20084a10f9903261c7840280b30ad450b82b5019228641ad9147056a27dc0648a1906b601645088681056e019c3808a1b0572175c509861d242a0e3c23188650fa6282c22d84010a5a0f8c5074059856a0164064c2b513ee032450d86ad00ce034442790f522e2285a068c2db056a034450886810ce214c49248a1300ca0e8cae042db856a0b6a068c2b50d020adc03389f70192286c15c88610e26124406844cf872e00ca248d1b505b749c450542b98d5a539440689cd0a7e0b6c5064067856a019c4fb82b9139a0d940648a1a85730ad40338a17099e283415c86870d122864509870106b618ac382914726ce2844505873d13810ae603382b5099e28342e28a110e06286c3828a1911060adc15c8681092246b44e045c580ce0ad42678a0d13ee1a9c50b867709e61e142e28a190e02286c40f88630fca1efc2e886c3018a0bf4939922e8f0b14e429f928f1435171603382b50cee1714a6d8a1a8b8b019c15a84cf141a0a4c50b44e18ba20312267c2b500ce285c44185d10776031216dd4d31436220c29e8a0f11da4b2a0ffc7852519019e03380c98cee536a033c2a519a20d7c1b089df00ce0cfc17082df06b6298c120862705b61a1c36c95a510aa059c3ca87e50f7e07fc06488b5056e0ae401986a70d0219dc33884e10b8a12d427886c305fa4d2491783a725ea0ee40dc8a390a72133a2e2c38719b913861cd85b683ff4b7c0dd8539036a04ac3538677054a19142e2922f03fe0e9c270830b14721b0426742db86ee019a055c3db08ed019e66c813119b233441b082b51926298430e8241015607540e0835f13be1b2c3408ce314c60b6c4e093670a5a180403342db934e298452783e30e7a28e416d8579100a1286250940e85b722d429c88db233e5444aa340ab99b202ac098d1470e0d02ae15a8c9319a20d84353835f13be33646738a63134e33bc150947705b604c41bd8a610bba02aa098c2b51926293c45a82a508ee0f5c1d088db2552551c52b89c10aca16643448827147102ae45888b313be02ac06781311fee3a347068315062e24ca098d5571d4e38f4a0d826123a240c43b082e325763c4a055c0ab1c7a383417d80d51c4a04c46df42db934e298445888b30d0219fc33b867b0bba175c96f8ce914ae19142e282db074204c48008cf101aa3ab2678d0012aae4272677ca610d0219fc33b867b07020b6c6744ced827606d2674c5d72af5339e66c8ce38daa1c1a66ed22f26913366668836106be277c530870514c618640eb945702ce33441b08241056a0a9453195d919b133466688a0499b345bc1964cd199a2281c5048363139633644ff86870d420a4c18889fb0a72337266cca0906c6272c43f82b705721a0466c89fd09231534293849099b3282415a8cd928f2324a66cc63710fe562c4fd83bb19a717445014cd199a21c144ff4cd1941228141ad836313960ad46688cd313f6336466ec87f056e14f44fe88ed11bd336650482b52a3a21948a389f908b6336466dc5d714013366231852d13820f8c6664cd390fe13cc29f881f10ce1c542ba845511b6467a668ca05141214e42b289fb09e62d1c8a38c9285bb0b748994ccf88b6333443248ff91fe1f1a666c61b0fa64e1c20045cf8482173a665c9b521ea0ab41b093549993189cae34cc784820d249af4cc5890613fc25a4cc187b64c6a65fc3cf12e932f63388681095d052e0a5814f02a23b9265ac099013a0a3a659c04b0d2e47a4000870e883f107c97844e1837613840da4cb18aea252c2bb4ca58102) (q (ReplayFast.packedGroup 6 0x567267ec08f11e533ee4de8ca50a0933e63288f3a99e7191c2278cf188960fc41de4ce781c60f448ef4cdd8096337256bc0e115ad192698f864924412bf66738eea94db29b456b43c7878e2bf2575c14715d50f1e32890131e820f1c7754cef844608a47e74a6d81ca29b2003d14300f2001c0a18ee5093e3fea003c0790096001c678930501da33bc733849f1d2133c6775849f203133be14d87c899270f446494ccd9c063fac79d913b199a3fb2674c45507a22fe403c8de100f2001c7ad4ce78ca23b8a671c6511fc91f263e491d128353376027804d1e9d336e113903299a3012c6684cd987aa07cc1044307860e13aa668c0491ce90ebe0a583ae95fb3b8c7ed822115f90e4e1c98dd6999f05240a3813f1e790e4e1e48392999b050c0034bf99e12373c7808bf91e0d324e1e6908e97f3053411683cd000d009625b895f004a021a5f7cbef01b6038c7174bef9c06037c7f6491d915643a2069c91d1d0e034c70140d997de2fe406f80d91b612fe670680d31d192fbe06d80e301aa36fa2e5c5cb21252bf67f68f3b07a201e2575c14d02823b0a56bd2d525a23a8256ac5d12a0129ee0a3956f038d247606d80d51b6d234e469891d0166271a2e0c5c108ed026e128809b0519236e78988db1d8d29b606b8e8c87ab015c1ea808693cb04049e4488f911e181437e49a79bb23b1c7958037009605041e691a893231ae48954909828e071a480c0d701ba36c21e3c3c700f123e638385630a0923ce8f491d12bdd23760d292748b97013c2e548db9db221a479148cf84e609dc735488781e611da434c1011201217e8d9928c90930914ad2483d8a7e14ec522481b95d62b5235ec36106c629e2349c5fd0c1a109a32cc0df0e1e4744a1742e38d3a0b8c34145e9809a0124742451b845608b411090448a1b0b34168902c89f3541c50c445d8e5648ba183c1af09c90b5e09f82fd098a50e418d428ba4fe00ca123c2df032620f2121c3570d2618ac9a88243049e091ca2f912d0515090e18382430a360d5c8a384630a5a1c140cd82d7162a2fac5b68aaf232221943be953885af066c183863704860d5c8a384630a5a0b5c56d8afb14d6464430d845b10ca2074184c29b0ca50b5e18382430a360d5c8a384630a5a066c18485d10d162fbc5598b7108b60c4c153919110ca218c8b692150fa61e3c0f3838f05a60b5c0ca840286131a4c31585b303360c1c121835708c614b428d9147071e0c2454d845b08ba21943e980ad0805117640f92a515410c261ab84630932127418382430a5a066c184881f2a3a464429c934516bd0c260cd835708c614b48a3851b04860c1c34586a110ca218c3df92a5061213cc29f86c3168e0c4c5a843098efa54e45ee430784860d5c231852d0e0a18ac0cd85a10b522c6c61e8b730d160a9c350831308ba2ad41b2919110c621a43cb878f0f7e13b418383090d86088427984f90bc245b440d81e70e8a20e416b445d93061f1a121c35726a2451c34987050c561c040cd824308ba4cfc896850d049e517c145c29f0515143631d859b0cb2059c2868a9d157a253c19c884910c9143632c81670c7617a44a7886510c61e5442f8b0316b21af4286485f8c76166c19c8849847a23e22f4cb7d06ca46448eb85e88cb318ec32c86bd07c6209c5be83651579209e29e929b129d1af65ac8365153919668c6886310c21e548c285e90a7a221c288866707c62c0c5ac84ed153917a65918b7d157a143615384ed8626080c183445d8d2618ac1ab9351048e262415e89a902f6190c2d9839b0066015c2e344598c861b4c19a88cf0cee52ea123c24f048d0af619b833911e619dc30594ba84870d5c8a387050a1a13b423d88db104e13b423d850d03360f8c1218ccd10ca46442e8835726a21c14349862b0579090e0cd8357104e13b423d850d26a21c14349862b048621948c885d1057b23741278247225a13ba121c45d08b2066c1ab861b104e13b4240847f08f6199c33186590a1a18dc382862b0b421f4c486823d0ba224241218247254a2a8a123c35726a218ac2d086d3243e191433b82bd0c2e52ec455424388ba116435083652322218c3ca87bf0d7a21242ef8243048e17a401e885e90930c5c42449098d422c8416c899113260c4c3e38abb06ca4644123824310c6177c38487950f7e1c3c424c309028a1b0a413c4ed08f614343828b61254a1e162e88b7a89db14340cd83570a36451c382862b0b421e144848add16a613b43e38a7a89db18dc1f1922916c21b1c27692a516f513b61f1859b015a0d3427647858a1a066c31b8357228e1c143c28afd07c648a458585d1254a2c823c2c78508aa14340cd86370a360d5c8a387050d2618ac34582a706262ff429c8541104e0f8c30d84591092174446e91a10b66059c1c785130ff225d63e98949815a4ad246ecaa3254a2aea424c6a106ca539443188610f2a1efc8c283090d8625d4a3d482792922f7c4d493511156490442447858a1a066c31b8357228e1c143c2868b17fa150441388db97be4a94424c5d117f1209e0cd835708c618dc3458bfd0a820c4c350870507c633343fc884910ca51ec36185d12322059c27891a1242a2aec55184990a151e16286819b06ae451c3828afd07c633343fc886528f646440b391a114d914363c2819b06ae18dc4a788630f1e124428d91470a1a) (ReplayFast.packedGroup 6 0x407253dd147257901661768059227929b68238217056e0bba4d3c105240e0ad40c049a39e3e3c5c1658ef892bf051c78b49018dc61c1a449c70706b644dc9bc81b480f3372c32880791ae11e7e07a93048ed345d4329475193522edc0944749805202c222fd2450671034e22f80d28deb268c0c281831ba115162a28ed91bae3e422a2c5451bae06146ec45459ad63baa230c4611a9d131666d91a889131514804407380e63e22230cd9f1e020b2c779445f81c2240220bc1951bf510560c4818b1c91102e2fd8460864f2b5c53642cf859e0b5a16cc3df08ed085604588f282430c9c20a41098ed21d446d4908a81fb216c08440eba03201e6797818f1cc1001e32385690912350438180c70e7e001c0af849f020a141489b872b237a2f4c2f28615247e0602003c6470ad21bf4339931f0912350406387030d9e01e400383df0b2611dc20b85050f3e06f41f4861702ca033c22f82d90701001e2448d410ad2031c9058079093a34d43238703263e1cfc67980cf0346117c10a80dd000e0fa48ee91b508921cac548813d02ca00c437c851b03ee03f409080eb19d20a6c24940eb8ca203aa090cd0b1a9503ae6cb81210989001e2448d410ad2031c905931f19e6068c323870308be037439f80cf042a01e424e87010dde14dc283817f07e611243958a91027a05941c183810a360d7416080eb000e29ec5fc8651134d03ae28d80eb081634a432885459c9a063c791440b8a36102c3288d0b1b3244d43cc87ab06d609cc7a882d71df9102e57e840b1a3510962e88aba81d7037464980eb084a3fa2075cd351b2e151422d857101d648948484545839e1d843b287ff0e3e1514075442595fa3fb4205ccf905ae338a03cc4891a8215a4063920b0c8e1bf433986750cd61c0c98f873f0e021b3c4af8425262214143cf81bd027a0594067845f0702085403c84770816104c30b82d98666095c01686f480f3146c2b481bd019e4c7c32386fd084a3e1c33a866b12be1e7c8de81670dde364c06e83e107d201e4191818106ba2dec07d82c117de48f416c8d651a1627fa03ccd3101ba337428d874917de071c3b087ab06d2342c03c8893298628823a4cdcb1ae235e468383690f5e1d2439994031dfd36ee8428dbb1fe1373e6f78ded1b9e064c7814def9fce380c0ca8ee29b2715a43238449263e364c37e44898ad21224381884505221cfc9ab88e9037516569ab8647089e47d4aba44898ad2191c2ca81b90e061c0437e815926e643bc282866b17a612241f485369b6f09747ea442987d218bc21441e580a20e5c24a841311b2079421845958ad2191c2ca90ef06fe0ddc380931f0b264c441ee8bd30c020fa490b8537278e36dc3288e33210a06347d4421d828608726f6c18f032238aa6c8c2b52af1363e6c78d911c9206147db4d91830e36426e5cdcb1fe134f60258f7880e734f403981851b9d375e0c1818f1bf535766ae8e729b9738cc0c78f0a884717f430684229b9317f4306842a899f0fbc26788e685174d444d4828a9b7f406486081931cc136ee0c98e329b6f3f1c860818d1cc136ce4349084840b183c1024da984f2412a6d3c18b1f29369646c913c83c744ac0f182ee95cf2b9c22d8aec9b3f353c16882cd2041366e9a88032843b0bfc10e4d999e26063c71e4d979c5e063c78440ff9e16409c7d480ff20ed351e0458d468b8317042104327a3ee3b740c28ddc85bf3bac0ca8e0c848f091c16f83271bde3b3269ec0731da1268e6fa818f1da520ee0c881931bb11cfe042931c898b2b5432885711e1904869e38ad50ca2063c2b88e3481fb2bac57e913b01fa342c7f68fd51a7a3fdc41d8fde81fb2bac6718cf9009603f48d3873f0e96048426289a29b2b047417081089b273e1c2124d91832637fa6c7d0051c2206347ca4d799bd6063c7654b7b8a3603748f98d7116f615c42ee8f2f1cc24c9c7bf4b7b839e1d843ff85450a8e11ec28987fd10ba17440628b7b105e2aea6b8cff10ca240624e7c9cf08b627523b4c7690ea135be784818b1f4d35b678d81831f6535564528d549abf35b46af8eee9adb52340c981911bb9357ea448e109803175c2e88c00999f40646af8fc695d72bac6674d6b83123832084c15f021112260ac85050912257a6b2c0791e5d357e0c18f2e82ab050c0aa4d5d831e370a6add4010379355e34c95b69aab1a64adb80329a9f408c83882cf1e05352e2eb8d168b8b171490b4d499ebe426c182904e91cf239c0194d47817a09d413b90629a8b24248a293229a830564a004d3d9a7a3baa03bcee300ee3f92633c5d10bae319a69ecff7059e3f5269cc68f2b7d34de027804d00923a5a69ac039007a00dc6eb42d995d6337428d807919ce174416c4bef878e03765f780dc999f333c76081431dc934ce10c82150a3534ae026804b1e712fbe0708bee81bb2fbc07280dd1c1933ee2ef85dd0e3d333601c803b006e372a003d13b199a19448078e0d1e820374003445f8ac6033c67d40798ae2117c79980791f0933368a18bef199a3f922e0c3df0b8133ce22583d919e5321e6438d5504c234aa698d08b0ca2433a694c6512011349e1ec911899b708b466d4d1b9e820b5c7fb48958cda2252685cd0b214a3dbc17f90629a2f17445c14d0b9a163d8417d8f509a170bf418290529a0f0bf418290549a030bf40914cff8c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c70147638ec643424dbce1d207226dc8414dc384ee09cc74c4d65939a277c10089ca99a33af475f48f39cc242bc7e390191efe036c680440da60649142064877a35a35da006cec10019048e07181228e87406c3a187639f060c1483547439f0621dc7e4400d9102071c3b091d10e8a1d0c47992d3001a3f247e294171e6d1d0e7418ebf1cee3aec393c101282d196637b87432032384480d8e9119a23fec1e78037045a1962057cd651d66071c3b1872711e602bc6e14ed1820a024ca27818126a23b3442984cf072e0cd42198cfe9d7b3af42b98e909d9b4d444d480329c9f37046f48e4f01aa1a5caf74ecba132425c2b78ff09d8f3994731856f1c213b0e325828e9d83053c0a08f829ccf034c1e381c70ec2474473380bf04be370a3a1c6f701b2071c3b091d11d8215cc7bf8ebd0e8642ba760ce63285e3afa727ce3f1c9e0bf46f44eb381b603546e14ea78cea12ba751ca19068227ca750ca170692297a74dd01d03223cca4cfc99f069a2bca74bc6ab0d5a27ea749d4cb21753a364088a629d0b57b457b834b167539ee93689f114be0d1450b4e7981e64bc2718c6970ec1387670e8e3104c2409270ec25f04b6387273ad37d1ce743cc3834c8592de51b46428320937b26f498d44c5829e13126fccdf90326406a737d5ed13e907be0f782ee851b08341464e6b86920d3c4f14e679c92506c7574b5b96b62e826e8cdd11431397686890cf0ae6403272dc7a30f7e1f445ca4e5997662e9c5cd83731785145631b91030a29265e4cb91e69cab44940bd817721e61a548a381b1087a4d4401988a5237612cc3e28e3b92de44da71ad0f3228e18042fd8a7b272a221a717cf45202a130c80d4e298c6e546a56bc2090df206049ce80cb0f891bde56b86f71e89389686290050ade4322710d0c5200a15cc8604e159c4238542b7857121b9388680d901d0ada406270ccff104b63f6270ad0df0ae64382706d0c9012e52ac16d4e03828223ca6fdc14f0ae63f1c67e8ebc9bf3398ca278fc89beb553c4274df3a7022f1a6f7c07319de08a437a48fb8c1e19fc47d833c9bdb2b4c8e68bda9a4b3f0479481891ca5025e9ab80b52606025c2274abba3e6482c55d4c9d9a4a061464e4d799af23d12068ca1701a228126aecd5d1d21375e5cc820116a12efe62c8bbf04022de26e8d50714c536de0568bfe9b6b318c5e1820116f936a652789ff040228426b5cd6b04e609dc6da4d6b9ad636f26d3cda704e609dc73d4da79d0209d47ce48cf919e3bec13a8e6e98db2a7c6368ba29b3f189c6cb41d18c4e07426cbc2412b493656ac98c529b270f340024d5786260fd26a7c2ad16f935160288057089534f655e91eb16f933768f58a0494db2ee455a91eb16e5273e6c98fe8937348ec402493d97720d845b948ed876a00ca3a1c2fd0d2d03b630c8743269501e61ba80ed00f11f061dc9418875b1f041d640ed8dd203b217bc227045a146c17b9020912704049d8488f87d22bc243dca790a7a2a123dec68724611bae7068db71fd9184626a86eb09a10476308811c8df723b488d46118ce2353a1d7d26b14d9051e0a383ae850b027c1424607828224f2102c605040917062438d568a5f16443de448d8ac251c21f8c3f10919132633384c8892b18e4a4c44318d1e14ba086c5650219102e30d92be824f0394093407986e201e20f2d46d241507860de9467021600ca07cc04f00923aea076c1e50c8e1c1a03cc0ed06ee01e407c40e181c2038c84a40f9a6ae10c2076c07901f203b425281e103ca1c1c30386050df636520f0c3770d9a12940f093d11b290b660278d3c83c3135467c40ed81f201e41ef81e1238e0b6403580ed0aca06dc26e810309b6231c2528d950c0e184422941e181f201e40f084a30816079638386b7299d078631784a30b8203d443d41df83c2077411d40ff8412112207cc3770aca01e40f2889509fe1404241812101ba03e44498051019e158c04381b912021c1c10c84dd027212dc36686e706ae0d6c24a9495021a077c8b5888f139e0a6c07f908b20ee0bec82548938aca112c26d81b6911f3f1c7978d452031079627f81e50f3e11dc43dc0ed086107962b2889509060ddc21880cf0196158c0dc84dd12021c1c1ab84b70d9a07922b3c5650896136c0df44d78d5a2782218c1b509ae06ea1e3c0d31c663a8c10a8ff080f3158c2b389010e0e1b9c1ab835b223e140489b88950e0e1b3404c81ad0346060401681130d7213645759357019e095c69982170862337406e8079078e21ec2ee91a88acf0ddc4dc815f226e1a74170848302be365c4498567111d26e688f89b88ed718343b54d998aca112a6cbc4d509ba06f24dcc483112a15942b181bd12021c1c08584dd1b2e1b341ad89b89b2f1b4c94e4d939c1209747e94d7185fa0bec7aa4d6b84ea388a6b2ce9125de38426a7c67b0cfe3652698c29b1581220606a80e11d4521ee458887b04022202677ccef1f9a08947f2407780ee0b5a532ca65116934a68e292d729aa316268dc20116dd33e61ad9379037133a65ff8beb0a822f7a671cce31fed31f69b981b685b70b6c527883d14710b6e63e883d05b52fe68648fcb030e40725f7c9fd0402283a5e9cbd317de3bbc0c38edc97df2f4c0c88da697a73c7c80281831f6d2dee843865121852b5e0a681411ec92aee7e58f330306) (ReplayFast.packedGroup 6 0x31840778378899f07540b18d45099e4c4439f83d907ba23a40d180cb0576110c1bb89a8899f4c441ee8707242a055a262c5d71a51130e29690e288d3082c14441638b26058a228cfb11e320624721416386ee06940b193110d6a349c1ee8569158e485c0ab89a926a20ce412a84439156239a21ccad508a10bde620816d178d08ae11582f6886700141c786928853234419e43f9aada465a1e2c3c520f50f1e336867f0cfa1d5a1e2ce4304ba40d21d4c23703e90c9e2798b0883fb374c2ec8e1682271f2405e91291c1502ee30c929480c3013c0248e8a801b018400680bb0226118c0fe90e31a52451c8798ce90bf60b6c04b832726a210f40fd858710350c9e16d914721e617ec6748df3068e38320fec00d022602ec0fe90e30336451c1828bf908c6066c8a3830502ce43241a68327087a2c8a193d51d10c2175c8c280be83fb451c87181fd17f2293c182ca2f149628841b98a3a83fb36a40fe90c8817f307461c80bf17ed044e05d800d02260c141d483c502f63b341e383f926e606f4058817b1d9a05dc9a8832710a6133c1cb8335086e33fa193c2db02ce33a419394aa878f0b6c1e38d5e87f301eca0080c6878f12c41cb8094878b263408943a9918206e416d937317a50c1608980bb001a0c148d08bf9149e27fc249836521a90c1608980bb001a43240b3898d064d02be452925d0065023e04783c5015d044e05d800d02260c142908df323b60b6c1a58bd318fa033c10a8fb702da31041b190ba860b003408980bb17f236a2107c8df2279044e0068445041e37cc8ed82db06960c1440d869d218a40146c2814f07520604082931502250ea6044809301323abc75991e923a6073a182c00d088a083c6f982db23b60d2c0b382a90d1e367a16ec51f18c5085663d8ac0841f02ec86484450176003420681fda03a3a6c0c98105294e39920eec68f1b2d02ee05d8e55001a02ec06ac46302ad02fe23d83f88177003405f80bb23422edc06a9357036608546c78a4f13aa0d944ff40d5836a4dcc5e98a4d015e07f205dc0bb26ae363c5278a110366033c0ee8214817703bc7db90c5200a3abc0a780d50176073a05fc1b102ce00340d783c7131a4d4419390c5200a3dac75790bb05ba053c06a830505fa073c82f90a10ec208cc8e880bf041d0c9e19383c524fa0d4c1d44327949a293c5178a3b13fe02bc93e832713a910365268a4f145e46b451d43c781de43148028eaf2176053c06a81cf0ec247444d680bf84e202fa1e2c353011d03be07783bf86a60d1c5e243a9987e308c6328b7f157e0c9e1b2886e85bb4314802814f200a3dac75780d51c62073a0fed0c5200a053c8028eaf01aa07f210ac43b0886433c7df90d11ee643342618cbe83fb3edc7578cfd200907761b189d4838f08045b641579b6a04262eb8bbe81f32e6c5ff820116a503be0778a4c81c30dec17740cd8d4a3092057c34f13d5023e526834d1649022e106943480771a3c15495a4801b0034383803b1d8e389470a914721e6180412f8ecb263626f41eb95468077003470a8e350e0d0036383800d007638841bd8e5d011606c40d9844326ae44946c788f3019a15cc0718f831f923404858408b80761c1c231808b036a451c87987c504124dcc258408b8076003472e837b1c421c1c0b381af19a21bdc024808f01b210a432c8dbf1bf215cc1e78f451ff60bf4116808a811f49e4006403b801a1c1c231843b01ee023c01d8109036900ee231843901ee023c21d8433035e0dec0ab86cd01c203e401d80af1abe451c4b78cc1226e32f417740af99b61bdc36680e11d6638443b38dc7038e0fec057800107a613120e3d31b198226f41df8e571d6e09c43e4403ba18a54f401d4157a0361b047fd410986f6451c66084b1197a0bbc9bc40e181ee1032047c235278644fc15181dd2869022e34b8cb30e1e1cc400184688077380c72780db1c06393c01b81c701161d9475c803b1d51022e10a8e4e807708b4986400d801a3884966803b035e06cc1938cd11cba4dcc13b8bd3017e1cbc8e887530ec2022c7ca8eef064a023ca60408b921237ec798403b8e0e0034710808b0362110c06791251cba00ec53d8d8e807700ec066cf951c5e0c94506403ba59a038470887610e8a00ec2b98f7f1f8e1c9c86b403b8e86411c01d408b836a1c1c0068cd108c6388470c8327259a397413b80bf0e621ccc222800d1c4206440c9808b0ae636fc7688f2e81173cc47688e62801b1c1c21c843b001a06bc892838126e6055c5e9808b019a436c0a783c71cce0a6c06840cd9c3a4312045c6cd05b1003621d8433001a406c7a28e911fe238bc80a80d7078a0ea43a593390199003621d843908661c1c366808b001a0b646c7408b888a10ec440843301f21c1c231838103fa022c0e187c31b76357c08282dd2266451c8798e751caa561c0c08ad72b7602244d7889b021247a439887350f1a08ac67d829c81171114383838103fa10ec4408e110ec247443e1808b029e0f1c733889b04ee50bc72847c3888a024c76887c282af055c231823725f607da16cc0f3081907f6231823703fa07dc21e958680770b6486e8f8321b2410c0a083c30076088c8d44e19a59a0c9c6688e5d04ee02fc39891d10ec23844399d01b1e8a05143998fe3227e3862708cec1038d380e0a681411ec5022e7318f831d7e)) (q (ReplayFast.packedGroup 6 0x1a1c36c884f136a43bc0b3840d055a1e12206d50308490e8e206816d0746569455185f700e9103655791eb16d90e8e12291eb2b4a05b45b643058ba2317204ac095081a293c1d1897f06ae451c182440d812a10341d1854b012a29345278a2f0d5627ac347859307461f2431385f505b656cc52545f5a1de164e04a8a4d13d6293c5178167074605fc51d8df522290e8e6d48095874602540cd83a30bea2edc1d180950b2617d40bd81771342318c47085d718b117d604a8c650c4e164c61283a3164e46ac620847b0bea188c63145f58bea2e0435987368c473194313922710ae1df41a9878d0c4644242208c588c9f1a3c1a886d90e6e213c2f9949e8b2702541d1819b012a0e8c6128035188214dc63283531b6e2ffc631861b0dba215c427878d0fa61df48cd826b2942570c886823f06ea115429c950b15811416243925c85e718fcac540cd8e264ae204ac3a30e0e02540668c2106b2512439a854b176e571461e40cd87461c1c04a854b06b251245db80cd02f6451c1ac8bb702ce4d4439a861d1b221414a8d8aa317be0bcc1f18b6106ca323c8804505856a25c45578beb053602b45b683650bae38b461c869b1216485204ac50507461c1c585834d06ae090c9a89147012a30740fd82f32b6114161d185050b261c1a2d5c3e911fd164e591835704864d448a38095256207ec9b58bfa8a0b141438383a30c6e0d5c1219351228e02540fd85930a8211ec8f88861230a43ec2eb8bf68b272c545f58587187114161d1897f0e0d1316347959487471c1c1d18bc710a637cc5e18ba7176611ec31b951d10c246143a185352ab62bb43458bfd168511060f3806487bb05b464a85f12a350e8e42980cd0e0e02641ee8c2505ee310423d83a3164e0d6c8a38bff28f61ff442e8b81068e4faa1d1c6cb06860aa4345843b2a962ffc29a8241065a1e8c3c785ab18b20e8c03295ad096110ee365956487bb214c1008db516da325c5b043c788f6552a132c673078d098e9bc84b4838f0d2c9a54179819e4774077d0ef02fa52bc0bc896f07ae471c132409981de02640038a4a82b31bd432c40ef81de1c0404c40ef8132098c0e382bb000e0a4435a873f01de15a4323929329a206e416e94ef0cd6316c0ac83550c0653fc9dc42dd837206ec9b9859284c702640038263042b2f0c61e816d0429098e87781c782ce026435a81c704c6001c6308c3d0d0e557c0038c2108f6213c8cd947b0a1e2fec29c931f18b646d49dc41c78132059c00381c7042b48046108c61178630f4343834b08f60854399850e842b353c23d8539263e316c35794b8838f0264003856123ba31845e1868701760d2c36c884f136a31845e1834b02ce2f0c12087df16f906be0da843b0371033635080cc81ab1a1c23d8924817f0aa442440998e0e026452780bf06ae02646d440bf949628bc31b87c308c6175c52340998e0e026405f80d501d70d5c89240d5817e0264383829101de127c3a986e908bd02fe07782910e0e026405f920b06ae10f49038d5e817f1c1c24e809902f605dc37493510d6a00cc22183b7013f485421c40998e0e0a440778099067e451c04f80bf016e363a05fc70701320cfc04f9147052203bc24f81c6813f1c1c04c833f01aa1c1c296849d01320cfc8a381670dca02fc6da8347013e2f1a05fc3471be5026604c81af0e0e1b3414880ef017e03ac8a3862f2ab60b7410a875285bb0a449ab80b1036a05649bc8505112a0f7c1ee9475284503ae07580b71b1e08560af86cd0dce0d6c0949379272e00b4013915d036a095c22040bf852202fa0e3c0b7048d06be38380ef052202fc0d7955b037206ec9bc93570ea506be14880bf01d631f495e8cf91b1d03ae05b8752817f127c37486f7048d026642995870e0e1cfc0778099036206bc05f80eb2ab607d4032815681d70a4439f887d01d6481c0af93090e561f12075c87d05224bc406c95870e7e03ac6af835b06e20dd40fa8aeb1b9633348b6822b07a219444cb40bf90a6026438386e90dca36d442987070a6a127429c81670c3a027c6128bc718822ffc6db824108f61cbc29483e319ea193c4ca409faa3a175c4309185242e02fa04cd5870e0e0a4439f80ef013e0264aad920703ea2aec03284c505b9026604f8707052203bc97880990d2647cc1ad920681330a44978887d0e0e03bc16e81c7240e041498481810132427a0e3cd5f06ea542c6e5829b0429027e37c95870e0e0a44077849d093e14d4374887d25e21a4c16e8df319d2381c425809f0c3618e4122803f038e3102425ccc31aea35ec4258c8a90a74aa438347c9976e023a04fc215233e033c04f81e08f8714b429a8a3b2b1628823c6c29522d234c207ec6d301f91d5e9f18d128ea7048437482468e9719dc99d4743974e2e6c8868bb28e6b18dc95947338ff656f2397c5350a1e535c5ff47278bc61b7237bc535016d1a5e48f90a28d27432424f84748427084c6138e090306375232ccee51c0a06247c545d9a3e61ba423ac9c308ea384c0c88dde8b274d5c12344cf9ab606ea214c8cf031e35aa1ecc6810851087675890a31eda421c06b906081df164c07740d781ae08720b1c27704f24132061d149018503be2678163263e4c441ec80ef0c8e33cc578852183461854a7740ef82c64c441ec931f000e2f0c679888f019e1c045be8bfb157a) (ReplayFast.packedGroup 6 0x215c3be816b23222c4ca1595390b8905ae30c83530d0e1b6442b877d15b250aca9c8b63233a2d3a08cc55503ae519c0e480cf09de515c106817b03c20edc48e40a5812a18642dd86c5007e0c8c34386a5014a11ec91a915710aa213c3ca87bf014e235453a8a850fa20a9c32782af062613d421281cd02d605a44f285df040e0c2a053c6390d0e18648ab88550f1e215c40e87830efa48d423d86a50bba175c1a9823f053609ac39d95370ca6029c23287dd0fb21db48e887ab285e09fc13e836905f60c04a08864f03120b52052c6a50d0e153430c85bb0d8a0d4c36c885710aa213c3e9878f0f2a1efc87a84c5157229e453588c52a3a175c3e882a7062612f42608ab1106e109408c82d30bbe0abc18586990be6079c8da82070b6e2a6c0529286898b186434383530db2213c87a88570efa13148c88b1f2a720ca45fa44c58c72186434383530db2215c3be8adb285654e45b7919d098919968da83c68a9b153487346638d5648c232ec34d167519666b083751b0109ee39d827b03ce01946374657816a02dc9ab802700f633b2311c34d1621176e322828e898b2fcc5fa8afb15362d4430c86ab06a21312294c55529c2188ca2b4513848252443bb919b136a211a045c3e3129a0d1c0454205819e192c0f0820523c510262eb91b5179d09ae30e829b047e09aa146c20116e500fe04a8705007d042e0b683e3011650fa059ca9b13562a62045c6570a2500fe04a8703007e02cc04a8bdb081251e45d08baf0aaa075caa994e1021614a41f994af01160a345d54529927e2eecac3847b0a8222aca758528881300fc059809517b62a5431f8baf21ee2eec2a0847b23e22f5c430918521f62e848ce85d7179902ce04a870301650a362c694a2849b0934146408b82fa0edc02b955311c609340454405877a176c37c81b68167025401f80b2878f319ca42432fa39637b2059c0b30c9651e406790f70aaa075caa994e1012e519cac386f9021607844558cb5233e0a7c2398153065d0e8e2a08b68865f0dd42c68d5e81670cbc8ce90f7080a05b41d180b30b250e8e63785d718ed02ce0598b910bae2e1a197d0f7065e164c569432f848a10141d18c37172a37b41e3832e874708041d14405ab22314a1e3c7a70ff605b4aa883c718210e8e5b48b9515062dd40e3c36302da21ba01fc0950e0600fa076c2ad060900fe04a80ed007e2f645c98c35069643dc628816d08f619bc9f5403f81da025401f8941176202540eb86190aaa43dc5de847b038e2a5c06794792aa606f45d181672b0e042c1f180ad28f622ac3fc93d3233d071e1a98095038e46742eb8bce838f2e8c9a588570efa54da01fc1d70c32155487b81c716d625b460d803f155a033ca3c9553037a2fa4085958707c602b4ade88ab0faa101201fd0f7183605b41a58619048a18e41af912f08121a3401f85c4838f43dc0e394792aa6059c1d182ad069618643438d9687472ddc5ae847b0e66552a0e3c1c721ee0e8a0e3d0f716ee11ec87b8b7702da0d2c9a5884f233651ec5ae919d0bae2e22076c09501da071c87b8658838f071c1008b668c47042c0c044bf86c612fa0e3d0f70d0e0d2c5ea923516e503b604a81c721ee18642aa81d701da2cfc4938ba50d0e4564a06885706ca1f4c54494792aa653845cb958702160f8c05688ab080b53ac20240ed86a617440768643018903b60eb90f70c6e15549a5884f21ea47c45a0892923222a2caa994e12b0e042c0c088ab196a467c14a845501d9071e1a590f70c6e071c4d5865d0c96190c31141c78c320d2cad581c7109e466c4da8ccb14ee2d7cacc8241108d197687b86870c6e26ac35581d706961554adf94e317aa215c35e877d29c2515ca3c810b03022d44a648cb48cb32eb48d68bb88c471864ad585f58ba22aca2e2cc2b233a2fa2289c6630cba199421d85128b27080454145618d425392287c167017302e409581be819b033443044bf86c22a0223ec20116bd10361008b4e877f196c1ee43a38d0e0d2c95c82ad0d660d2c4278305136a47ac55c436b90c21c4c9a3432b860a4ae2194c5d7236a311a182c84f23362154362847b2939025604a808f149653442e88a48811f023c38080948563130425f8f7881770ca4195409982da11f42f38510811f025404c80bb091a023c6108c61187a1a9423d868729a2316c1588b2306a6557c42b884f102e466c5be923f06aa49f45db9561157a059c31e82030a1e16fc25f905c8563166c362847b16fa0e54a94408f85620c1415880bb011e48fc1aa860304aa094c4d485d115aa264c2e2408f812a276430c8687091a026404786d910aa1e3c3c2836b0ba22c821b5c2a706260b5456a8117236a14dc98a42b1a9a2025210ad23f11a2216a05dc095017631842e894d118b902ee05d8095074609c41df8215081a186434386ef29a215840b682b10ba2307a158c6d9109e26d48cd847b00ea0cac2fb83e707ca1f7cad2890712060dac15882b30e161eb22b0c5d1187511f636c884f233605b4288850f0bee199cad244258b3a11f441b43a3817602541d1834b08490e8e1d18425978610362b4840c8747085434386190db2213c8cd89b507460ab4a688784817702542b080bb18c24c7c18240bb812a158405d8bc3081b4c7c27040bb812a15848ee80bb263e05e41a586870db2213c4da8d3d0696))) (q (q (ReplayFast.packedGroup 6 0x15dc0e181c50aea1f343bb856b065202cc13884090c6e26ac573440995e623bc4758b030482144cac0922b22090ca6355853f08f648ec40284f30aee070c0e287cd0eee090c1ab93510b8a07ec19488ef11d62c0cac580ad0be2560431f922b1c2d0ca62eb8b4715fd0c9e29f83271636175c5a38b17236a2bea0b4c2d5017e188c204868b09e614fc355843107f6132423d854d02d248ec49c893506511326954828d0bae46d421dcd1b176910c616a80bf0c46102434584f3255214fc35580b304e210c423d854d24761ddc40288410aee15d436181c503860f441168169127224d45cf921d0be110c6218828d851a2ee2218c4f30a7e2d1c6eb440984860d5c954935103f6451c34584f30a7e1aac2e2840908f648ec3bb87cd100a21042bb85750d8607041878381052a05a439685f112aa252a0b4c53f09e61aac23d923b100a15d442083d10d8617440b4440988122fc42c38c448813175c5a38bec87f3171c23d8964865320144208cb082d314fc355847b247620142bb81c30c6e207c71492292a2a218c0b483e50fca132208cc35309e902fe16a856b017e04641fd862303360ca440d88f711ea2c7c57b86a509e60d1c19d816d04821f8c403884310f2431c2bb85750ffa0f0c0e281c310ba0cb43ef865b0d86252c2ef94128653066c1a682d50d4a1a2c194842508122f62194c0bf06523142077c53b0fee20240774119817e0b543118119163e2c1c39e8b388233066c345834d09e61a94366946b0ad604641fc864f084a31445fa843b08b62ae44bb864b299a53cc43e8e448233046421280ad1745109623d842487f30fe40cd868b069a1a942b58291016e193c43e82a90be6090432e843117e9197622d89148be71ba473043f983360fe2212c2a908490fe6345834d09e61a9432782a907f210c408c442582da10921fcc69529ee02d405b8369005201fc03e86e70dd2517c1fc40ef8be621e205fc2f32552157c87382d50ad603bc05f4657869a0904154816d0f420cb2020c6890081164e3df87d087bb164c54a42f38abe4772161c4c52a39071e2b593810d422e945cb84c5230102ce05982f305862c6c0e38a7085871aac1a182a905860f7455a42f397722e7c1798a92816714fc2b58637103e219c38a80b309e6266c5a38ae713562bea059c81f10c61efc31b853f0d5613cc34587d1168e2cf416180b28c9f2ef45ec873d174502fe74282d521de059c3278c370d0e2c4c61a8bb1155a186405f464f9d0a193c5ed8b3b15a60aa4279868b1cb6540a327c64f15ee2c1c53a837915c9193e93d868f10aa213c3df89b50c9e0aa4a8184f30fa22a12327c68f09e61f445a6462398320b522f9c1850aed17c6a4885f12b15171e39387f48b8b513c96286568a9b0aa41ee451586a6188a27ac34d068e2bd20eec2a903b913164328861173a219a077c55f019e03ba25ecba12a722a5224ac2a924a11196408865c8877314463c8bf4886305b423d8425887621e2205cab9189a080c5bb43a388f614521b4c0b52aee02da185cff11f52061471943019e2e3fec0c78e4085ab0254382811a85a738dc7878ff2841b06e49bc875282370254381800f812a00fc007855503ae519c1aa89a9247e095412980330c1e182c15a927d2b76046c35d821482370edc2e34119815a2fd2052c59b0c7a2432007c03f012a029408c820d0a9a47fc2a681d70aaa046c00782c5966e1744599400f8aaa075c2a6800e84f71744625411b8d42519c47d8643001e2c445718b3714e62c742a0951906ca18dc30e823f053621946c6908d092a175c880890d06ea19ac59683e1160a4d444d4889e801f1a840078aab15062adc567847b0a825464153868b29d1003e0078b911866313c1b2919108f6150408d400f8d4209ec1a6829b001e0b4c162831316d10b161a6863f08f615048f888650efa1cec34582c52a290b4e16a837521460b4c84d42d5a0e641e4169c3650745046e6c6811a84f72dd41898365069a0a6c007909b06ea41ca106c54d18a647fc0eb8555041a046608c816a841b2cec5ca831318ee30dc352847b15a6197414d800f041a359c1ba8d50841b08fc30e8639054e1a2c1ca88250ef6243413d8c10801f0dec1b8946d001e0b740ae920b1b9d046e1ca8862814f1fa418540a5807e02940b580a7023608348d682af961e1744586420d8d1e49ec91a884f21ea083413fcaa90ba22a9a106d19116ce17445b2411b812a00fc0b580a70a9a075c2aa811b1636174458c411b8236081e2fa8ab482371a3c1a886a1040e174408d420798922dc41b294e282d745a42778375053e05aa053c095007e153410380a7166a174459c40a7814e30d42e88c30814f49ec42a868f0d8a11ec0538acd2b922a12053c47b24f6215434786c5014e1abc10640a786460a9c0538b92841b0c8c0538c72840f31442e88c4c82d743e490f40a5812a155401f80a503ae04642a6926902371a1c08d8c3515522d9c35083652a75046e343811b246a2ad45b983650c7e189c331411b8d4a2ce45c98c5106260a9c313847b0e6e193c0b3843105ba0dc468740a58c32025401f8119014a0d4c34386d910ae21543e9881d0f1e1efc0b58a7714d22ab445f88c30bae0c4c3e882a70c6e2a942ef85dd05aa0b4c08d81e7236a1c8498c8a99071e102a0b5c61906a61a1c36c884f21ea) (ReplayFast.packedGroup 6 0x451c08a93790dc200bc24184b50156069c27a837f06fa06244cf82df1a4a523c1df83470a9a2b9c2b68495151906260c489ad08a10efe792818b1f790b7e1a3834d12b1045627a884506ee00bc08a849d05be0fc414542df822a0e542c7870709ea00bc1bb91470f3e127c1be837f037e120c0e080cf09e20efc228899f291e194416f43bf85be4ab40ef42df877e0d3416f41df935a0f544ae91230d7a2e6422d893c822b00bc27a81d303aa0df41bf8377072a163c38386cd0dca06fc24186e109d219dc19b8115255600b401381de8a9b3eec0c68e4c87ab31b44d688d708b62f641af8ad083bf00bc27a848309d2139c1ca858f0e0e19cc36686e5019e077a12bcdb50a7a24f20efc257087d0456017848309d219dc33984e7037e211425a8115070e0f5421f80cb03be00ca28ac5151ff114863288e868a2b05240a68eec84ff370413f8e8e83b7411c0ed916688eb20e46f0818f1e751026204900283bb11d40ee85710ada383c0ca8eec84ff063c73841dd83ba15cc85f4189877e09fc2b68fb51c8e062478e450d9ada400227ac565005d13260f28380882f2c9c56e820115d90b7e1df8d6f11b6062c20b417982f220ec16f44bd99ee344a202d09d1ed242042028eac89673b140c78de2892b12548238da70316233a24ac49504ee0b2e2868ef705963c4224ac495059a0b2c73444959cfe062c73644419d563d9c06b9058884b09dc74a43bf9f663c6c0c48e4482f33c6c1df817888133c740c78e46880b035c82d43d787ae061c0c88ed887af3e440c58eea877f063c72243958ac600ba1a1c5d10bae2b0a19dd05f217609e4757432ba6f2127c27442dd9ff23c540c78e3e858b0f3c39042b1a6a2561a157d36f1d3d09fe7dc8f210312392a103c1891e3d07760bc84551c2a1ba4803856d200505e680c86e9200103b61eb91c6818f48ec60340bf86762182059cf312036063c731402f81661c04059802f017e534415740bf805e02cca6882c50ad24a4c34f94d1017e0774063868702f203b49348b1b15e62b84937832a81db1a1c2e8915915be03140768b1882f315a42b5817883bb53442b480bf21ce07749348b1b1662259c2e68b03236a2caa0eec5d11632175c1a98967165246d458040c78d0e031c30c85d115be29bc062835f048a0ab4ad040c7a4da2bcc5388ae1012f47ac8db92b8805f02cca68802f012e30cc2e88c2e812f5344017851524f6213c4da8097018e07745d68495182d077630c85d1182a03140b681dc81df174460b40c7a9a215a494986750a2a02fc2b592cb02ce05e413f4097a9a249ec42a87bf0f1e1a3c0178515017e025c06380ef16ce1c648da8c2881df175c2e8892a818f15a4873856b0a6e031a04bc4f1000e1f445b3402f8ad24a4c34f94d1017e15ac04b834d01de081c067802f0e7e1ad414888e919e621f41ef84052afd03be0778569252619d4a6880bf0ad64b2c0b38179069a0bcc15884f517ad0ac61a68441099212f43bc884281df0d341ae856925261a7ca6880bf0ad603bc10380cf005e1cfc35a829111d253846a082dc805f033c1ae8569252619d433594d1017e15ac158853707d247d45d58411005e1be425a92ab05b90ac625784b3219243147c39379056103be05f8569252619d4a68856b2596059c0bc927b069a13cc20483bf0189025e04b83510685025e2b494d121ce161c33280bf0a7611ec36484f30ad2439c2b586470a6e025c0638dab1cca001c077839517210d0ea6880bf0d1e49ec42a87bf068613cc3e891b51a962e2c2e68b84839b11ec29d81cc868749ec42a87bf0d1e15a487380bf0ad614dc06384f1000e1f445ac896716e5031e2b492930cea19aca68856b0c8e12bc2598f8726f2031c0558af11c2a1484225427fa4f6213c4da83430552540c13f4343818a17445d6420786861534103868b084a161e13d8c4e8a9b03142a685d117ad153627983be840f1a3c93d8425109e26d41038a6d23d617445b843439cf60d0c27044f597222b3c6ab8c7089930aa422088432222540c23ec5d11595110634584f30fa210c62e88b8c88131a2c27982a910aa213c3df89b50fa2540c53f85d115010efe345927b0ba221542c98b48864f13cc08dc68b0fa102fe04a86ff023502ce05980bf0c4507ae363863f047e461a05fc2d50ad602fc5898b0f2552206c584951d10c2131457c95b515d2071e1a3833a817f0b5419392a9038e56d435080bf077e195c5d685d7236a2ea20e3d2a9064e0b540f586a1077e14f432b81c717590efe23e8ba483d7090c1ab85c526a207ec1df840903d62f942eb8be083d74dac0f582c3185110265ee858718250efe2b5853d1a52161c5ee432992de133a193c2d5033630d41a68bb1055209049548c1b02da0cb43d287a70fa6255c2eb8be9236a30aa0b4c6a10d0e0c4205fc56b0a7a11f49c040b3817e188c05982d525520d3419f853f0d5605a423d923b09e620142bb8575030e1154714951b106a267c478863f0fee4d444d48a710fca22acad18ca082d30d3419340b382d20b5405f8623255214fc355832708f648ec402884109e615dc2ba80b307f656d41948af311de23ac1df894a86531aac29f847b2476201427985770eee18dc2eb8e29135648a40c28aef0bee179c220826c81670b5405f86ab0c464aa40b483270a7e11ec91d880509e6)) (q (ReplayFast.packedGroup 6 0x1f843a287ab00ee044c162812f07f608242d8843e825f03742368afd031e11d2089c4891fda0d9c7fb4003828e073c3b08745000600e41e88d0b026608aa01cc1cf0eca044c38f4003807200dc001812f1b89044e026804b1e961b047a940779e7220e4770405b80b605841e790ad1eee181c8654001801204dc00e8001070201ce9a883a8800304dc0178009003a0e54383856b0b12007c0d681db01ba13d4a3388fb0da612ec1b88331028e01cc69b851b00021ecc8a082d30e3e1cc403b86c11d12198408940018a3634dc0a380dd039e1d843b2876723a2000438f83d10e22172c6a3814a800300e401b80011b5e50dc6ec4073828e00bc06e84bb09be146c2538d3500e617a48a080690e1e0b4c3f891d109f601de13f900b202e370c2fc4073894e34d428d814701ba073c3b2802f097610146498429050d007e06e8323057601cc10983a926e207d40a38159043210243d991411c0201340fc8366801304dc1ca870709ea00bc00483751352007c9bc91530252018633b808100f6487c151401f826e00241ba89a926a2007427a9467072a1c1c2c4802f048e05ec0198061003a00241ba8247035a0e543839369003a00241ba8247005e04dc4d4935109ea519c0bd88ec801304dc00e84f528ce23ec01786d3072a1c1c2c4818300124de489984e7037a14c425484ab07020ccc2db8631087d002609b818302f605dc00e84f528ce00bc1ca87070b1200241b893510066007c030c3b509cd007e09b8183003a13d41ca87070b1200241b881ad003e0cd43058615089d007e1ca84f5003a1c1c2c48137030600241b8802f02f6519c9a886771199002606e946711f600bc369856b09760e04198806122a61ae4a708d3300ee450400487dd0dd611ac14e8afd003e338a14ec0dd0ca211aa03bc147039e1d843b2874500120f4414e40098fd6051c666871f09f6012c00482dd059e3dc200fc01f00ee3cea162c4830b16454a14ec4890456181c41c8f1284570f4c7be418f8ca211b2030c147199a03742b5802f097606b41158cef058a450416984a7031e137c398878900c21c8416e827f2016405c13b829c85a70b4c7f242c599de06b40a38ccd01ba15ac01784bb0796063c16287310f121f74190829d05a6194423689cf015a09dc6d8429d867a0a74169433d8bf21482115c1ad005e08ac25384df26d1052e13f87bb029508ae2b5814701ba073c3b281ad005e333425d8483096a1a6411582c5031e324c1e88489050e09dc1e2418f8fd6063c38f4287839e1d9c3c587650fd60a742ee9377031f13ec024827e8307007406e84f5026e519c0178323072a1c1c2c4856b097606e415d81bb02724de41238545042601cc1b8814702b237bc228833d050e120c0c191410a8613ec3f78803031e554c10b418fa28201cc2a285bb0d72139410485a90ca217820c1c1cf0eca1fac1e884fb0306376c0c28eda8307063c0c18dfc850f23ec1f7841d050d0cf62b5832301ba06e49bc8545042601cc228802f02720aec24184b50cd619c42729453067a085c12a83b888a333342048e01009a0bec1b387af0f561dcc99487cb1fad10260e784510ec21eac1b342878da6102412782870c2d0d9e13982fb06cd11462288dcd030a3b3a228c18f030637c2204d2a5042d0f5e1eb850c880b1fac38f84fb009a012474c43cb880a405c1e5900e880b0f3c1e49010878b1b0413f43218d82405a169c6c11fdd0b160a382dd0296012439082c5079642aa0a5cdb91cda063c7444147828e052c28a42cf859e2544764818f1bd10b3e7768fd7059e3d0a10ecb49097e2e4a09bc01d09ea00bc10e8139026e4d5ca5381ba826f00741ae821d26f204641239587072a00bc09b81ad02720604044832105a61c1c2c486c108110c869bc882d06f60ea41908dcf0432226c44b86510f0d0b7e298944e843b0e54383858909ea0d7400e95a90372060407d8105037a4d5c416802f0ad612eca7082df08120f4c41f84b31e7d007600e83950b1e1c1c1bb8115a28e4b1200ec3950b1e1c1c370837703aa00bc08a957d03be0e542c78707003a090c08a81a106ee13d40179147043a127410484e6843b00bc27a811503420ddc00e935102ee05ec1e283950b1e1c1c1bf86e10dca0df410e43d587e200ca1e2c6b90f810876abe802f198a4d4412181fb043a015440787c7042d087611d8d45121d007608a957d072a163c38386e106ee0754017801d03bf120c8a39305015612d200ec4f5003a0dfca85401d822a0e542c787070dc21b941bb837f09ea087424e81df0312561c2d981fb228e00720efc1152b0e0e542c787070dca1b8410e849d0b6607ec278837706fe0df40d081a3072a1c1c36681c1005e120c8a383c507aa101495281de87ab561c40782170d722cba10ec02f09ea0df408a81a109ce068cabe83950b1e1c1c37086e50d9a0ddc1bf81c10906451c25a805d165e082435c8729043a267c1a384e083130d3420b401d85be0d3400e8585068e062210ec405043a0efc78c90b90c423d9a1dfc9ad0ada077a0c4c53d15ed045608a81a7005e0e542c7870706ee451c0c4879f0acd06261bb83950b1e1c1c8a3802f090604549bc86e109ea12d40c48243066e082416341898b1e07541bb83950e0e451c08a93790dc200bc24184b501560dfc27a950b0b1e07541bb83950e0e) (q (ReplayFast.packedGroup 6 0xe3c0fe95d5039e1d9438f800b00924ed43608cae840f183c10341f580ba15f40dc81458afe1daa072c05d27120dd42be874104ae0dc42be82bf07f619f433984e9028a07f407295e90ad6001401e86050cfe19e42d1866d24220e2c04293a503ea1c3c9988d890e8a34746708da1259e224a15fd2bd0ed50abe1a482f084c309846c3429d90360d049c04261993e098469d428b800a16b46974287845a088469f427f84b6097c64142578b42169c115c2eb03f508461158211195908deaeb8d08846b323412e8d2e844735fc2b78d8681cb005468e80e51a1907f60fe95cf044634b20a2cd590289053e0a7851d1a4108ae02780491955084e6d68da30ae2348a106cd091a2609846404207a3f2006a0c9c1931a41053e0a8814f1a2107f6ae78d5283f33684a1b8cae828b34840a28cd483eb01340258cd6832732640c98d7e83bf1d5c9f18ceb031632e20eeccf7097a32040c68cea83b715ac2a8803e836f0d1c28941af80e201ac23b418f80020d6c0c4c5690e0d060e34e874a82c30614713415d8ede44d20acc3c92825052e9ed8c811a26065465c414796b6304209ec691051500b601682ae81fb129407e402f8d4e00ba089c1131a923d9c17f9058826f120c195412f9b360602089cd4905fa0bec7a641079a0e35c47b240ff86e20df46af40b3816605344af40b39ff60524777407987ba2b4a039d0a11f5a0634720402f8d462e3a016c2730849007684d844120f5000e8e4832f1bda464454a4001800200bc88f800300020e542968706800700bc1c48001803a000c0ad8129004600b401784832afa4de4000839506fa0dfc1bb81d70aca4ab40df8707019e118c10b81fb0476243c27f80698762139a01cc84505160ce41da9274803b13d401c800100060e5400e83770e0e118c017848309fe451c8798695238e17ec30080ff096d00e60178001003a0e5401c4061884251d49ab9486803f39241038fb6803b075c001400992ba463435488148007000c004801d26f206ba00ec001001200749ab8120803b00243d8802e8013000c1ca8009003a44dc00f813112dd007e00e802f0006481c9bc855100b5007600180090002357c1ca801d1cf2106c739401d88de39e2004c395005e00243838357003a4de408281810aca56a200ec39500121c1c1ab95870dc61b34017800328de0dc4000801d00f24e5c3088068803b0e5400487070dc600bc00092608013000c01785510b2200249bc805a80130004001859128de0dc418086c10165000e000802f00c2000c5e993792b99000e03080010006481c00f8d5e80070024030800300020e54017801f1abe4de489b87070106120c23191470d2a329425783a504121be42758677243d0026000800900c2357c00e8d8e80c300240018001072a00bc03080731202481c0af93970e0e04a4366810709a20832078d00d030a3942039c06126f200240018001072a00bc38386e30dce0d5c03995cc80ef398c0c2901a80e7120c2579137020a1be4ac38083010201b40fa94590b6a0e92030c009000600041ca802f024201844808079272e1c1c1b886cd06ae120c03484d5165d01a6793830123e6095c9428b9280c3000c0008395005e00e649187068013000c0008395003e00245e98707228e0da200fc003072a1c1c0048038803b44cc1c0400980060e54383802f06ae4d5c27a800880070004017855109fa165a000c395005e13d400e80010b1a1c1c37486e10006018400f80f7228e38ec0ef405b80b606f2030c02f0ea64de424f81b700b710dc273401f800216341ca87070dd200748a38c850701000e20c888729164e6c4b7802702523312000c01d09ea0e5401780010dd21b84382800300b6519c106801f093e05e42ec882d00c2120c8a3850109fe23244d680770ae206b495683be80c3000400e800309ea007c374820d28ce00bc9a889a902f601a4019401f8002007400184f500b608343748395003e561c0309379020a0afa030c37b0e0a05e40ee8417228e03e499e8189015a07f200fc001003a000c27a805b041a519c38286e9072a00bc1219351135205ec019848f003e44dc030832a80b7000c000801d09ea0834039800300021c1437086e50dd2007427a839500b644cc0bc85d901e205946e7882d28c2221411b91470ca236d412b85711672576c4bd8c0e81e320b40ee950b135901de366848308961dac26c8b2e80e7000c00087050dd2007427a8395005e090c9a889a928ce0e04106815d02f6123c019801f00d312741f8401f8dd205e40ee8921070e0c1c35c843880070004374801d09ea00bc001801f28ce03c49a889a908be024c20f83d480b7007400086e9070100e68a3944e800700bc00e80010dd2000c27a801f94f600260de81bb0272529a001c4c9070251b422f4001803a13d41ca80010e0e4d5c16f81ba800304dc004800106ea08d400f4001801204dc19183950e0e16242b5801d09ea00bc25d80dd00d24dc40009379037244dc254813d0a36232c0018d2b22821c3c39087ab1ff23f8480583671fdd000e28d81cf0ec21d9c3a287ab0072016c6498d0b02663d847a883671edd000609b800900d20e543838589003a13d4000800280d30dc4039401fa6a207d2001c1bd005e139c2b5801f01ba519c47d86d3064612ec1c0814706664dc428d80030f6634ac8a080690e1e) (ReplayFast.packedGroup 6 0x28fa03ac0a900ea1544241868722b2213c87a81f50ba24d140a741f58906055e3439159109e43d49a2816b0926055c515919113f1055e34385d114ba1fb4501414f82ae297203ac0a903f615540a781f910ee07e40fa83e30d0e4564427919b147239bc03a81672aa6277c1bc8a0883f31a1c8ac83e3109e466c0fc91ad13f61a1c2eb87ed1462274498c937109dd07e651c80750bae059c52b81b907b21a64131414fa5b207ec293814f03f107ee51591ad143907e634381f908f224940b3955303ea21dc50489df06920de20fcc68722b20f8c34e884f233612d49b98877147201d40b381b883eb28348d68a1a829f0014343927d042a2edc91f812f0ba2124c33a8167047a18541c683b7144a18e40f240a98e0602a400092d90a4e15ac007855109061a1c8ac884f21ea00041f89345025e1744626814f03bd07763439159109e43d45a0814f177902a6381800125b2149c2b5800f0aa2120c05481f503271a1c8ac884f21ea4d140ee814f126503ce91f812f0c2a54aa054c0010d3a47ec08b848325b207d42e8868722b2215c3e985af10b21d7442789b521ea466c42a87bf0aa212ec2b59345005e03cc062834b02da552c423819d0332120423f8249049602a422381cf0ec21ffc3848547029e2442079c0f3032605b4aa1412f976e0d540bd812e83eb2edc91f835502f60ac430a8033076a239a0f2c3e30c321b148ac892524ee215a0f0d3451405077e9a28b70826f19c433b813723f507769a281a58ba2302a0c9c3e30a221fec42c9346831327f42a089fa82cb283c505958b1419057e5218a292b1628da0abc14f140505565a487ed173d053e4eb84e0818702dca3b807d257a02d405b82890052030a030c46f00c1052e2a083a280770d1401d414589e23b2a031c2a700c500f61a3803c8027020c009402f8d4200ba09ac645049903ce8b98a152301039e359897281cb1c141f640e182ca23e200ac0152a2903660f081ba80c70d942764049a6a2116201ec7d512ad005e48c892c802b17b44a34013810a1172005c6270b9d00160248063002a0dfc009800b1ac600149d54013802a002c00b4005800a0f3400a800b007a19cc30285a10b461c1c1e3837d06ee35cc6c586fd1b06134c0d48351002633949d78154808f159427440158016348c00a80630cf2002c13286b50976015c6c9805300260154023800b000a00f46728d4d1b3a050411083850b7a0eb438740158092018c0058005007a0e3c6918015112a057c1e680d907f6108c6e483df0e9e03cc9c484bb010e340c10c80e119ca012c0a092191125038625d800b000a04d43db8d9c81b3012406c852f2606002c64d88950b42169c6b180e104be08ac6c140e18016574206cc0490016368c6918063000a1d1c10984d31b3a03641ff88011935036600283850016368c1e680150b42168c60083910f721f6c23340638092164402485a30b4a16049ef84fd152101762a7800e809319e4132800b8092002c0378005071e19fc2fe85a701b20df41bb800125320bba024c00b0092038403580210162017403140e180ae014c339867d0b42168c21786b519be25842e6896281b3018c005405d8092002c036806b00de01c4307867f031e077419a805c80c716842d1889d0b9a228a02ec51905d10126302800b00a2183402b857d08a5002e005837f01c20394005805d009219cc33f940701ce0dec238814f05de098409b836f2bbe08446c98287280e083400a8005007a1c7c3b291a9039e15bc0c9400b801600141c785fd0b4e018c0a580d9028a4a640428535238d051603180e10296002c02e870128d623ec1be81150a5a0124339867f190e0984177815704690366031805d0296038408a80490b42169c06c81fb024a05142d385a50066183c8fc40d981c219fc307814b00c6002c024805d022a0cd4380946b06fa14b4339826101b20bbc0abc1370539052e03186e901ce11c40728049001600141c785fd0b4e1d1c0a59299010a01f429a847682975754643827f0445039e072804900164f643a340e5893e017602e80e50cfe16842d3837d227a07ec65440638092002c03140e586ee017602e80e502ae052ca0380e681cb01742d085a72786055c33f82f50b4649e40ef80e482af0dd402ec0e102ae01740fe415781c20e04070805d01c219fc17a81e503be4eaa070c00b00921ba4031c6730c0a018a024d3ab000207d4070867f0091039e33f85a10b460bd4072c37b197627b2070c0e101ca062437480e7022a06940d58125118d039e0c480e501ce11c4374838127ba07f2073c00b01ca0624374849f000a0e3c2d085a30e02055c07393ab03f235a49c493f3086635f49f68c0117f5055e307867f0b424f7411b8335275607e49c48c870326225c2b9815683fb321c13f823483f350243a340e581ca07d6374818881cb039402ec67f0b42169c02e81fa8313002c0c440e58cfe0bd4070c0012755002e2c685890015017668c913c8017163c0054049a80e0382005c049001615f402e814503ba4eaa06cc433000a0e3c2d085a31afa0a2c6008c02809315f429882be803715ac01f400b8ad6039402e81f50036256c9bc808905d6081c2bf80d900164dcc25d80492bbe4fa2024c14f03f2012465341f9abd2001401e870f0e4247440fc400b8afe0364175895b029e57a42b58005007a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec1f1873d131e2aaa050c14f014102ae07a80aa851b1a542d982430952077a145c55b09850a1e04a950914950a160568bea84ff0d24ad2426787c6052a132c66b1d4d098e000818284c3000453042598582000212bc16d130e24bc32f86670ff650a42fb85ef0f5107d62798c60823304640fa42318ba2526c5b8421584620852021c34f0085093631386db2686099a125c48b07ee45ea124c247046e2f9a123c6d5036215ac381800f143908d60018596836306c462b8a1d046e2f9c00081b10a962e5c1a586270482091cad282ad169d06c650e823717ce2f7412481b1172e08d41a5911d048256f419687fb2b3d08d65ee8bdf0a7208d20d8c2370a6e2f7450e800117be2f9c5db8355056a49f41588a9906a606c486482358a7a2fa498f823517c906c60d895bb0675092650e800102ce05b45db8b96848f08dc3438be6846f2f9450e894500020d6c11b8b97135202ec2eb8be10736485211bc701081a2fa211ac5d117c5031e29e80c6845708044f041238ff61c543f388790aee15d409191a2844720bc50441839aca53440c142218d02126c89e40d78442088c0c68fa51e6a3a0406b8f9c803b015400e8113116d0076016837d0039088e7168de51b7a035c71142219c7206347d54215a08e254a109c6ab23e2150423d90e4841b3a5c6518a3883b307642b587030e0a273400785310419084610885cd0bae2b22103c34913b907662aa846f040e16540ec421186862b120ecc32303b1081e2aa83230a6211bc1f4842126260e741cb8449040e07660ec85310ad600fc106c4fd03ae4bb20ecc4b926b2277c0ec89ca840f53442b183bc83fb13f497641f59cd63a8a0f4c1e113be324450d41e1814e27dc1b189ca83bb4dcc89e41cb8ba24fda07dc0fb1415000e382800283074d944ed40038b1a000a002c005030503f600280fc8327001410a4189800a0b8a0bbc00505b10476002811c82e30014a66409b800a026a0b7c0052a2d0596002889e82bf00148f14157800a4bda0aac00510b5053e0029422827b001426f411f800a154a06ac005081d032e0028682811b0e3c7d14075863a0c7c2394019855a2822001c5310e06000c03a84990032032c2be808d01a24d1406a84e081f708044fc40d5840217440f040cb803201d425485270006035406580fb0402062206aca3914c628ac5228a1b01aa1a1c0b3816f02e2476442b8a630c4a22cc458856b14c2554c4ef8639048a24342ce859f0e1a1c243b287390396347c65b84f7023d03ee0a3814f02ed032e50b863702c9029e1b08a66803301d424c85270006029c2be801902ae06e409c8154811b29842e8934514b9006600c808d02be18dc52f408d8032053ca2b813d0d0e124c3f68188803347fc1c78a631456291406a862507c61a1c8ab945710ae124c3e98407011a1df445988b1064629845db85d70c7227d474681bb0576295c065873b073609640f480330b3a03ec00c414f9d2e051c0a788612301029e03a80030afa029a0bbc63702bd029e0bb84990a4e029c0aa815794be4d140e4415583261a1c0ab8a27140a1fb40aa89da832729840ab8a62814f05dc0b380d5028e18dc0af80a70d0e456442790f5270a05542498365031105561279169233e05ac1ba86010091029e74b80a72349051e5208a5f235a28d206aca3914c628ac06a8a44814f051c8c2814f014e290a0a7c71324e204f20a3ca3914c628ac8a88a4480071c0c2be80750a4e12640fa81550a4e36540a38193000608045c88637011705b404540039b2a0e3c5a58bd70d4e186c00187cd1291000e87a9171000614a4013814e8327051c1c78bdb18ee2e5430d816d2bb2252412095730f9905562b5800f071e07f425d819301e60774100815483bb4d140ee41938c4e1a1c8ab88570fa6064c103820112922d62103c949173d064e0c98687040e455a0fec1fd18a217449a28c4c83fb0d4c31386dd10ae1f4c0fe816d0c4e0d4c36e88570fa607f442789b5041a4fac5ae420d86a6189c36e820792ea215a0fec949174507d60008075095207d41aa81df02ee4d442c1831d017607ee1cd81f683f302b4342405d8ad601720fac3551b22091a0efc35510d505565af85d103bd04f60fd8a1e81774d4409e40a78a2220d41f18be680eb1c0c03a8527014e29045138a5f14c2189434391ad22ae28d4427855109064d1487a80d1140a46440b589da814f01d4293856b0002003c96c80a7189e303463b8b9107c608045eb85c924fa48fc6388acf047a0d9431494f0814f154429380a701e602ec607813796b208045cf40f3851a314205dc687029e476442789b5233603cc1a5816d0176211c25f824515a103ce5ec8155152501d6381800500ea149c0798a630c6e057c2a8848309f21b4c0fa81370bae295434c86830d7207220fac5c90393174452d40f380ea149c2b58001001e4b6424180a70ad6003c2a880f2829f554c142919e81e717449a280a9ab1e31d2053c48301e6000203ac7030152149c03a8a1f148a1a1c8ac884f21ea54749c28539014e120c2e889fd138228fc3f686b90b92274c272944b026e0724a29817b0771029e522868722b2213c87a9385145a27043439159109e43d4a8e88550f7e1e540a789e913fa1a8434387ed06260a9c08d89d30982029a0a7c00525b2085491f812f0cea18542e8838d076e) (ReplayFast.packedGroup 6 0x39c0b380ef01ea220c0bf87f3112103d607088b5114e18dc663887e81df22d429c946703ae226429e889121ce2992073c0e1116a229c31b861900da01ac037807110fe1ab40738bb7108a21d429c868f0a2d039e53280e1914e19042e888a281bb189cad5818281974c5493084b109ca1a6410440afa92220cc68a40978e02001a041c00114090206a8f86da808b1a7446c80ca800f1c0c2b180950ad253442b180a5000e01140418097010203740008e7b015d03760008a16815f27c40c1831307ea2962040c081012f15a42b194d1008a001ca6d869f0cea029416080af067e0ddc1ba859501ba038434380971692245c5b389131716281412084f30db6215442788590f7e053c3ae85d30baa1b0c5b994132596070c0a494b4812f15a434386c50ac6534404194db0d3e19d404b80c51526166c31e8627047e1b6c1018857102e208c2df83e1074e2bc204bc687055a025c1208aa90306189c36d95a5109e0c140b389b517a229b2070c56906ee0cfc2b194d1008a020c00394db0d3e02945678bd726da2e4463882450c7a080c8f587930f4a04ac3c194dd037902be2b4856329a201140418007014a0ebc0578acf17ae4db45c88c71040641641a38ea0815f53442b48563008a020c1d7800729b61a7c33a86770cd6029405780e1018a2eb4549820301ea41841a98ea081c31a1c07380ef01c22aa2073c2ad15920d7c15740e1855a090434386c501de081c31386db2b4a21540b3928317a211ec55a40af8d0e1b143238b4915022d9c5c582410c7a13cc2cd862706921b6c42b8855102e208c3df83e10d86113c57885cd061e0e9c7c38b8505de16fca5881e716b24af412682732169020600080071409011604084550ad2001ca6d869f0cea19dca6885630e06029405782c1008a0ebc07380e1028a03145d68b491526080c27980f520d905161208349039103be1a4835f24cd03861ef874f01c244f2073d4d10ac61c0c0528acf26da2e446198c71040607d4832866510f9011605782c1010211543238569000e536c34f867529a2158c05286cf067e05dc0a28acf17ae4db44dd8b91186631c412283f523d6080c022863d062e0c543d280ef0b7e039c14c8783261a394c15c8280828b051412081c98d0e1b6c42a884f0f7e26d40e4814f14da4b2c0b387df122e2d9c4898b8b09e6217c36185d30baa1c8a0e4ccdd0305053e4da919b02da4e843ef8b66828b1a1c5d684f30db6216438a857501eb10d429d8bb8815f020400380a50002060c50289f1142e074452f40818c8e15a400394db0cea19aca6885630e061b3c067808106fe53840dd84cf1a8202ba040c0cf179253b404082330e7e44ac2678377269a05dc0008a3509e626da003d4db0cd615a4a68856301ea033c0038bc929da26c4040820b046644ac89684cf06ee4d3400093c6800f15a42b194d10106033c00394db0cea19ac381837f29c2133c057d37312de02bcabf4083819e467ca858cf106fe020c26740f5a9a20294270814501ea15a42b194d129b619ac1a4829b0c72187434385d10db6175c42b884f103a26d468a865323d62d5c22a8b83073e223a07ad4d1086205142b1800729a215a41af85d101ea477452d836d181105162b1856929b619d4a6880a508fa187434385d1018a2a9c53f82ad04820d24ad286db02ce213c5e8919b15664e840c140f5985e312c279853b21a502e6156835f048a1c5c3cb828101720c32077c2ad06be0914409881922221c5c3cb882f0502143c18640af9f0e12d2052c0a50c8e464c4ec86770e06025424680f529a21a1c0778619015e059c19b8bb7067e000436c88550f7e17444f78a03064e28ca057c6472326123407a80a501de001c34385690d620fa44ec8703012a534433a866b028a000491f835522b2180c12a8253248a26a442c80af0eba053c213827b096a10dc08b9373037a07041a98198828b1a1c8ac884f23360724ab140ef8c8e464c4ec86770ad21c0c04a94d102d612340a2816701dd051615d8337176e085c1b8800113e2124c5208a0514b228d4189853b20ad03be343864723261c0c04a848d01de290451a950510f103be323919313b21c0c04a94d102d61a7c2468001247e0d5412a89a901de25a461685cd11c230a2077d23f2ac21a1c94684f306aa1a1c42a884f0f7e466c3618879061e2dcc0ef835326e6044a052c6472326276433b85690e06025424680f529a205ac34f86270a6e051491f8355176e08f4ab081670562029434384f322ae215442787bf23361b0c43c830f03be4d349b981e701de246c5f840ef800e1d8c11840a58c4e091c0528c15185a2a9c1f1898a814b49c442b80a50ba22aa2052c0a501dd0ac631382b103920afa158c7fb10b24a220e4c8791482174451f41458002124c299884f23360724299884f233621543df8145066e059c15882bfaac628d2158c87909e6046c4f441458a6621543df837706ea051408d89ef0ba227c20a2c14509e60a6c51a429d9ca238cc1398e26839327f44fd91ed13f103d62b4864729a2464c381816b012a03d46278a5f159e2e446198c71000214ec101923f0b9a5584635906f236a14da07ac64723261c0c04a94d102d6072400080f529a2199213dc45300a2239a0a7cf870822223a057c3e908563e1c2298051015d03d607a85d1181103d65db816708b6)) (q (ReplayFast.packedGroup 6 0x4b400c803b21dd00663438019025a1a9427986c3148a20f48ab885510b207343f28231024500663438843230a1c4c00c8a4524aa20c200cc8430e2649c451591ab1436210c38992711456210407286870d8a1a948da8a570b32006439240e581ca04b6312861f145603ae8da8a5681cb11ec52290ef02fe286c0b386670d0e090413f403b82ce1a1c8ab884f233621e4522817f14361a9427988550f7e1b0c11689b50fca0394266814304820d243ef803b2b4a0c6c15987990e8a04b2072c1670d0e455c427919b10f229140bf8a1b136a0e9c0be82230305001e0728d77000e28e2072c70101c902ee4d480ba81cb35dc51c40958002286a024d37909ba4c52019c0450781005600a87050e0200cc2eb85cd267d01060008a40806700540c88705009201040198c4480934edc62a404186ae451c382819b0d8e1c0429e8041267e300c2cd863b22fe0f8c31488651046209c11e8167067101060cd86a10c6e1bcc433871510c2461443287d306ae451c60085d110422942019c5d1188500569528033002a0d5c879860303361a840c891470e0a1c0400080eb066a0a1c16d80e502ce0a9402486f3230217ac5298a350082289a024c861230a008200ac357135202ec00a83370cee083a00ac35713521b94024870100660004106870503ea093c0b3819106ae451c382819b012a00040728015004100ce21e8bb703220d5c9a88165020a48fc30a82550065059615a8357227a54bc36f4033806612a41db8164802b14f43fb87fb0fca219c49786f3230218fc5628a8115521a24279847b002a0c0c8d1419186ae451c0cd824324fa06440e1853d049a064c33a869f040e059c01087f90fee1fec3e987e510ce1bcc8c0863f247e2a745548183135218540fc90c7268204ba103c3572502090a0e1c24d0e0a02520c8c35708c6090c12581e724fa451c382819b03222abc61e8235050e0a1411f861d04d21ddc87a919116d906461ab84630486092c0f391471b2249f42d4819b0e02091c55a898112fa2fc4520863f047e18a435080ad04a62194433877d0e2a09a4136829505320a5c1038245182e13cc07a857708ae07040e1819113520e0438d812f05ce1ee41c1839b072509161ab9147048e2fc452080ad048649f455a93511b2218ac34a819b0e0217244c48b7313660d941018e22840f091410342538336091c350824324fa2ad431f87010de60934103424b8b7212a436f424786ae451c121927d03361a84123824b04a62a6a123c24324fa16a40cd853f048e094e1ab914704863644231862b0d2a0a6c14685b506fa0dec1738dcf01c909361218357048b26a4122424b88b618745a3817509e60a6c55085c90be9091e1ab8aa1156226a41218245825e0e6c1f8423585362aba119c5cd0ba22f2a0e2c1c5030508c617c91a2838b08cc13182351512091c54684f3038a2a541ad8a9304622a5c5a39147150d08c611981c5046108ce1238a8d046a2a2429f8244838b071454785d71525071645d8247151a092c11a8a8909e615d43438577258e21543df83d10386071445c86a50d8608b438e8803109e43d42d48245046645fc2f0424b8d0e201c389955e848f15ac11a803f0305091604b8a96846b072c549423386d6207a118c7011529083e3219130840f15ac28f8c510a7630d20fac00105b5077e5148701145501162be858d0b1e16240e4401d803a01120e8c01d0a91072600e8234837b00741254075803a01d2001c01d000502ee00e80ba836b0074107412f803a04ba0d8c01d121d064e00e8192835f0074221400d803a00320bbc01d1b49059600e88e6829300746aa40e7803a2472070c01d08e5035e00e8164816300741dd40a5803a0fda043c01d10e501be00e86fa80db00741cc406b803a238202bc01d1199015600e848e80a700744554051803a0fba019c01d0065008e00e8086804315ac43c851107c606c200ec05100ae01b422580e10002007415a8569014a01b402b80510e0e0d640bb8334803b00741bb81b4803b01bc03580e70546038401080b10ad20154011805100a6157c0c081b506fa007406b834702922502073c06d01cd05de3058615089902960708071800201740ed857d087901b6036806b00de01c40528177039206bc0e885652a2621140de82e883a305dc2b2946683931c140524177814a038400081c9035e05dcaad41b580da01ac028805300de01c40da94670abe0ba20bbc17701490726000856b007e163421e40a5814a038402e81d728cd01762ab805c814b0384036806b00de01c40d780a5000e07444e28999127626fc1a582f305d2260c0e4853d02da19542f187f483a3029400381d1138e18dc49f81af07d2015c02881df21d221140b388d283bf03842b2855f12d626ac4c241d181c20d4c0528619035e008c01081c905e606020e4c45501c2211429c85652a4e023c0e087ce814b029438341bd81c2015c0288001247e23745db41778a6a06ba0bac6370ed1053e4dc8574829322f41b288fc828b25e49c240f5a20e1bca077c6ab29cd039e02b805102ea4b0a070c0e1115e039c3808a6481cf0384457819b06ae039c0b3817f112203bca3381d71132451c44588a707c618dc41340ef914e039c0bf889102ce0384457819b1c52159444640e781c222bc5db8243114e175c44e40e181c222d445386370c32) (q (ReplayFast.packedGroup 6 0x3be7ce9059031a388a061c6b706ee075c05cc1150e0d00de017800106ee00dc05c8991269902e601b8377005e00040d081a903ae120c05280b909b6030c24f82ec818700040ad80c3075e170c98f85fb26121c1a061d28f01de030a05cc1a9006e0ddc01780010906029417782b70cf60dfc0d3850b042e4df40b08056814b08bc823912b0362004caa24037805e00041bb81d3000900be1bb81a7034206a41bf837d005e02e40529373036a00da052d17b091600dc30a8609014a0a3c823934c817302e41be83770352075c0e98165215242f40b4814d000b00140ee416985820b349bc8f2882cb025c16d40b986ee069c0d081d7017207541bf81a906ee42340b28e53016e00cc86a4037829a4de49b8803682cb097c85e40b9812e00e41438169254a29742e880d0805f0df40eb828706ee069c0d081a906fe0a240c18077012e059416d918b007205a450d8a4514ba2824365802f0b3618f410182ad1f3a414405c85090d7e19a20b4c53d17dd05960d090ee82c3192c050415b9f7e39440c690ba810f2e1404380971711021e0ad8087109e05849a38b8682c305843828b7882c3021c4278a0102ca05a40b0801516de2d14074836302e629f2043ca0102ca43d40b98a7d2a1e021c5a241738162345a043c35502e6021c68b417382ca28020b4d2c7170d05960008b630c6e059429f816302d22d545c3955d16de00544d58b4482cb1bbc5bc8705001d05860b08b6314020004382955d16aa2de40b1c53f09e62d1a0b0c55b140200041ad84c282b70004500415982c63a741398ea482af00c494c407380e614fc96d4151847224da0a6c0010239026e128809b02ae0a3a0a0d03b20660b44850413381da114a080d3c7275103f6022870681eb447c00640efaab61c1a072c377075e342a071c0d108b6037607d8a2a80e72ae429d8aac807700ec0198444807729042eb91b5147900ce29a803b0066025c5314065812e286a01dc53100660a1c04b801914724a948da9348806700ec29882870a5600cc4fe853d02d22812021c28713fa18fc34381ff129d00ce01d8033030646449198860806700ec31386ad0a620a1c019852b00e60374343927d22ae047442a834f06260a9c3c780fd0086079c0328a3c81bb14ac2988287006600ec35680730a620a1c29e86ad00761a1c0b4924b0dae199c0b394bd236a04741558a5280e7283c343853d0622285a01dc53501ba00cc03981830c7e14d42958a430a620a1c45488ad01c628dc29a91b514aa173401d40e38d4224bc3f387150a7a11ec077922909e6431c1f383e5099603d42bb83c30282040407181730eaa1ed438f85d5075501ce29a80730a6a037652f85350066286429a85d701ca2952039c0a7140d00ce29a950706461bbc29a8073006653f2039c531050e0c8c295853513fa14f403980dd257204ac427800721ea02c48bf8a0282571aac1fc411d823a04ac4f18133002a27ca099c6870256278c4f8811d13d2025c4fa923522b2279c42790f5026645c44f080a7016205aa099c09709ae27d2095c097045627d208ec9f1023a15642e889ee823b43dc143811d0d0e025c4fa829313cd047695489f2820f1c0c1434077a0d2423413a8eb480e701cc03b402187f60082081c4651d1903f6345855c8143057c05040e98a7a095a06bc49701f901fe1f5934e800b19ec002401380fe004a01cc565007100262dd800881330d2c04c405180a2035a066c347169901de4fb8349140d01ce1a38353169501763a8817f0029013e34e8cc509fe0e7466c82c68097041c02e403785962142019c3491ba1007e3508363019a5392008d357006600447ca801f0002363c1728fad029a0bac7cb82251bfe036c160803706361e6c3b281cf0ad6012c0c78fca80973e5468285390ade06e47e48103265a047201bc0111b1e00040198f95003e0b947d682eb1f2e08941708dff01b61a7401b8fbf029a341417e8f3703664dcc09e812b1f9612ec7e28fc9009e15bc21640118066069c7df8f3700220bf403940118002007c0ad80e9035600cc7e581a700e63cdc02582c11bfe00dc0a18011098e13047e28fc9086e1cac2518fc704323f0c06f815880233cdc7df82c1061e050c099874d0f3a44d418d826f1f5200440a88f9e80e70df47d64011843e08947cf80111f2d00ce0198377003e00cc039937905c2327403b812ba6f205949b9407780e6007c019937905ca51f4360807681e315ac0c78ec680e700cc1b8803306ee070c0788375061651f412c88688067363c0d38001058204ac019807302a30a0c10a412b86fa363a019c03306fa000401981a702560b041bf807380e606540c8818d1b6642ea02ec05d20cd04ae1bb803280bb041c7b982ff214d00ce000801f1b1e0584172947d00660bec078403382c2007c0008d8f05d60734172947d044a0b8464e82c10066070c02e816500ee054418d87990ee2086c1ba830b04ba0a7202ed373003d00ce09581b9031e076c019805c82c305847f141cd9fb2061470f41c39bd606147a241959bd606347b5401f824206541bb801f082a06346ee41959dba37fc08b80a3032a007c1bb8120832337ac7198dff1ca221a4720416589ba047a0a2d379095a0b8409e9372806300c40fd40cb8906032a096c0a31d25048e1b1829b0289039631685aa80774a9452d401981ca) (ReplayFast.packedGroup 6 0x7422d825b00020074056835b12ee4d9a027c1e7003a1c0401c404b86b60002021cc47179e021c01e8347048205b43d387de8073175c2e8916d18d24a94018cc470e7a30aa00ec7010e0a012c027801d16ba00e4602837d00861b540ef862b06b64d9c5fa816d17fe09041a387df0f4e1fec9d082490aca016200ec04300961b5401c8c0503be18ac027835b26ce2fd40b68c0f26122ffc366822100ae09041a381c100ba44f41768b5d0cee079c0f987df0f4a1e9c3be87fb0e764e8454f82490c96028400e803107e101761a3824102da045c0cc8759136a1f7c5ae4057809e0d6c01c804b180a18ac9b38c0f03361b3402b86f90ba2302c321815f02de04140bb40598072012c602862b009e0d6c9b38057289e1b540ef8bf5181e4c2402c85d90952485202ccbff0a76019c12440578086012c36a8039180a077c1a3862b009e0d6c9b38bf502da4c245ff8f8d00b23ee42b780571f6901660258039180a1b540ef8bff009e0d6c315936700862fd40b683472612015c7da84f30aca092202bc49d2429013e02586d50002077a025c0390c5e14d4984800101d5010e0cd8ba30336128404a40398e0226942eb84a104c100be0e2863f06ca1bcc59e821d098a2d02002c56503ae0ddc04b8131000a4a9404b802700020df41bb81d70072060c027803526a200bc29b8217009628240218a06809f060c14381e901ba038c068861b009e20ac87a93852a81013e0688639061100e695281d706fe2f24a858085238d00be9b18014804f025c013402d8a960052013c05706ee0a2c00a837700ae0a2c952802703ae4cfc1bb80391b6a00bc1be800506fe03cc016912b03e60164a76804e80b32e4c5ec83470225013e1198047897e03a2016c05706ee0df401c802d005e0dfc176934d0476085c023930926fa068c00840478906001424f8046807300140d884ff0aca01a2013c02f06ee015c8a3848305820df425d800503ae0dfc0e981d5038202dc2b284c3004e0bb489e804f0cee008c8e384e9014a08640f984f100720d1c02c80ad00ba116c084405d9bb2393471e82d71bcd01665d18dd701f218dc891403980b2044c5bd80ad16a22d4c29e8b5c804f0ddc02b81c103ae451c01785650986075405b8117004e00e402e8067a54a069202ec62908b60b041be8377097600141bf81c1015a01640668347177a52dc3eb87d30ebe202c0cb857b02ce13c40df92a509ce033c21b80e480b3390c6f18e37002638aa01cc2f71b6e2f1c5c08197055a0d1c1208780804f075c02b83770aca120c00280270072127c254953f013d00e62318108804f07041bf81d7000a0ddc1be8057005e009c30d86370aca130c22d803700724a9402c930913620ebc025815b024621ea02cc4c3095248542eb843a807315e440290f52a3900de29e82c2804f451c2b284c30d3a0b0425d8dd701f214f401386e509524a942d98c00805f0ddc02b914706fa00140eb81d303aa016402e80b70aca0a1c8a380e300b2120c366837f005e118c01b9419023e0624076806718fd00de35c8100805f0164241849f095254fc90a8100805b0adc0f740279f0a4354859909900270bf40a1815c800b0ddc00281a706fe004c144802f0342009c04b803903d1009e0138005034e0dfc0098289005e06840d481d700022edc03b87010986024401b802d064a056c1b28bd923161382048c9ad038a21ec8c58361159a17445684077812e015e0eb8706804f069c1bf8013005e06840d481d706ee0df40ac8289030600045db809702b207140c1802709861c1a013c159004e0d8455c816d1f420bec7d7402794f205b401340379b4e3e6c13c8e7c804f0d1c7dc400583a604ec0028001034e0dfc0098289005e0ddc4d4809703d100160e9837706fa0012009c377034206a40099047004e00dc98f926b042e0ebc15d814d26f21c0408c8696806f009c00981a903ae0dfc82380b91339009e04b8013005e069c0d081a903ae0dfc0e981d5004e00dc4504027a08e43bc0138001029a4de40fa818308c24a9413b82170e92226a013c005254a0eba009c1a703520dfc0e981d50026008c450820b045e009c02ac1390c96039c14784db09c6094402b4027834206a40eb837f03a604ec0028027021e514404b899d259607d2009c1a706fe4df40d091a1005e06a40eb81d303aa0214324837d00aa00040a6937900ee004c0fa813b021e4b2a009c0851792176c309801280ef4dc46448697133a0c9408c8749258a491404886cd0dda452406a4055810a192400287070d9a078c009d37d0c8a04d435c83b30136004c02a84e4805f0df40174037a4d64bf427f84832a8900be017800106ee074c00281a706fe00dc1bb81a1005e06a40eb80c3012e00040de8289176e03bc03b8fa51b4e0d1c0e2407780022edc0de80ef0512045403b834702b6062c8c580c5040641246a18efb0906062412d901e82b72d045a1853d169904560e2816d14f2080455c40ef85123ec4755907b20b209d40e2816d2316102c53c895d2a45030e0d3837f006e0a241bb81a1005e00049a686b9018600a40f89451022a03bc10840c386ee00bc00084e309ba068434e81a70186056c91693011b31030e1bb802f000219dc89e84e3027206840d381a90952030c93a91f9035d045683d8fa5031a38b2077c0ef1b4e09d46b5818d1d55)))) (q (q (ReplayFast.packedGroup 6 0x25c00c803b01ba1a1c1a486db109e43d41438bd5103e281200cc019050d015e0478373014100ee01d8a0b00ae286c0718a16807700ec143919d00bd019623781c880af041c01dc065142e025434386a100ae038c01d803e81c7025434380e309c1039606a8a5c81c71a840718d770ab222245078057050d038e31b958b141e43dc0b1828681bb025c06140918ba2024206ac20119a50336063808514361a1c36d884f136a47ac50440cb8ad60b5202bc53d062100fe5cf84e100ae1a1c04b8ba3254a0924149803f141503163818bd900d2031487b8bb8818b011431283e301961a1c8d691d9175a215c27e88890a9e1f4c06280050b2e11542e6840117960e3c34c922c81970f8c49887030ad6072c0078d7680ab11a402a401980320212016c5270a6215ac00781d70095005600a802c8193005407e40c7802a5762061c0151ba102fe00a811881730054ac440b7802a051a054c015015102d600a810280f3005403c400f802a003a057c015078d02b600a91e48157005445440a5802a3182050c0151485027e00a8a068137005451b4095802a2862048c01514b5023e00a8a28811b005452f408b802a22b2043c015166d021600a8a6280fb0054619407b802a2e4203bc015159d01ce00a8c7680d300545eb4067802a313a02ec01518e1016600a835c80af00545d0404f802a2952025c0150a6e13f400140478282268a021c4fd0392000c22a808d245900f601e804311122d5c2e88b5880874b1c42c875d10ae1f4c1a984fd015a570c22a81c90382067c08b8045019500f6502888919a500563828014807308fc3be83fd04d500de1b0943122262032017d47903b100b6ac48c76804f011488f4021812e007600a8706802f00540198536802b005c0008014802f00b400e835b002a451c01782010072005c5ac8021006e375a00bc027003a080448b8913002a0d6c35086ef068e02b43148241007a2dcc29e83e302da011c0db81c71782042ca1487a1065a1f8c4d987fd0cce005c3af884d09e6468c0ce813f024d00f68a3852d090a53ec72440378a5a118c2eb8086804f007400a803702c608041ad92a916be009c100861b08b618dc1a38123048202bc53c829526164a945e44039803a00bc100835b228e00545be86370072130c2b2808e8073007437780f9040200540458b6c805f0d6c8a3801d255200bc5e181cb1cb100be1ad9147002a007401c8043007a012c5cf83e30a7a1a843778827249a18ec01780b11365012e1ad9147173e18a41f1801d0a7a1a8437781670aca009c95289b30b3607aca2a81c4808700540e58038807b007437781cb01e500e61ad9147003a1bbc01e8043007203ca021c35b228e007401e84f327021a8423d923b0f9a21040218b9f169243ec3fb87fb0fca24bc26582fd0d8607e4344838f2905010e00e93810d420d6c8a3803d08f648ec3bb84f3029e115406386371c5248a41098185030e0f841d38ca104d6071201ec01d27022e945d682c3046d00e60b18b98805304cc1944021868e14f405f8774802b0054ada8021002b00a400a8a270bae00e45114021803a1bbc06885d7236a0082014c01d01f6005600a8029007300b41214029a5521c141438015003a00a410089fd002a1c14143801d0dde12440684029803a285c2488a0e802b0054014801d0dde0342014c5d7003a008400ac3570a460052010ca130402280200ec0290042066c3808039003a1b3434a870525520a1c522873d000e120c086954080730084064402980421c04530835b005218ac38280210e0200740cd9367050e291439e800700634a94aa040298e024fd4010c7050e0200840cd8bc700520074000803f06b6130c6318c41011606dc31a8d310162317a014c0210336159401f4021803a1c040cd86cd0c5202b40108bd9068e090401486e50dd200c401c8c51007a05b404580010efe37dc319826d02de079c08286f0807314b4014403183361c045ec801d07f61b340b88633011614b4628402983361c040108bd9068e00742b583fb00524b1405b944f2606012c7db8e2102da0a4488f8c508053066c380802117b20d1c00e80ad00963922010c01d015a15ac38083fb08b6013c2eb8021005225bc981803103da398c2798c2b08c60ddc0784031803a00840cd87010bae447c000835b08c6010a014ce6120824b1405b944f016a01f403d8ccf005207dc48282eb08c5008601086e90dca4d9c02c801d0e02066c95285d10c9a313404580c48043007438086e90dca4d9c22d80ad0bae00c402c829b00ae11c41fd856b0d9a00e490a838f07b612a41cd8403238e1f343e980010ea6466c40581f102ce008429c820500e5008622d899b0042306a02cc05708e200741fd87010dd21b942eb856b033601649b385d100ba4a9401883a1242a02ac6e7405d989a06dc0624059803a1c0437486e50bae127c9b384a90936174490a8c690a1600c202bc6e90dc21b9400e845b0bae1c041fd819b0d9a015c2968059258a513c0b883d7095218cc02e808b0b66311a02ec5b3179d0166027801d08b602b4380819b1c8a386c1a3834d177a2bdc39e8bb1004e0e04173817880af1ba400e845b015a0fec1bf837b28ee05e471e849f0d82397a027c01d08b602b42b5870107f6013c02b852d00b23984719852f06ea0dfc07a4059a60651dc84a4057809e) (ReplayFast.packedGroup 6 0x11540ba85411112026a00cc00d012e0d5400e93510122190c4d485550176014ca234017a4fa003604b801d0ad60324014800d030618e408e802b002e34e442a87bf10ae20743c1877d0d1e1b1430e875b053608fc39d826b0ca6089c06f86a10182177422a853903ae072427886c30632006499892ef009a09f200cc29b0cb20062014c00d030618e408e802b002e34e442b881d0c3a025c14d865308aa1df413580a32856295c427919b10aa1efc064801d25be00a487b92a5148a28e48868095145500a629c81d7039213c408d8a08802f013c04b8085003a187400b8183003e00bc0c1811d0d16025c04286a10ad618dc055808b00562194431877d103a1efc39d8653044e00e404b8085023a075c04f8313014e20a47fa4017802e025c00e8085012256e4014402fa322027a006c00d002d00ae04b802f00560072017c34f023900ae04888890136013c19f8097016a0244014801f0c3a011419f8017057a059c01590f7014100ae350854104ce052c0ba808f07c211549094029802e487c8d0864526a219c4088816700a2023c87b92a50142099c04d4011808a004200bc059017e000401d814d0552009400b82870e06000c061868f1a72213c4da80c71392059caa981e8802f025c00080c3000200ec015814d11ca1a3c01482a90ad600bc4fe853d002e4322017c03b000e122c9658167018d00ae0a6802900022824034868f0076001c0408183019e02c45e4805529c100a60008565000d008e14d8078803f0a6c0c1401b81ee008a004c54b025d000e001801f1409000e00f8097004215ac00d800900e2003c27e81d700064bb401e401f8052000404b80210ad6003c27e869d003e1b4c15a802d24c2049424184af00121a1c438802f0036141c93e812f00560e6c8ab884f2b2e0842017c01f0052000434e8097004215ac007801b0a0e13f44448c73005a498409281d7176e49f41aa812f03fa513c1d783b50a4a1e42014c09714c200a4010801f0aaa002405381830d0e158401788610a6201841cb871301760cfc019402f80121fb45134029803e003604b916906ea003200fc01f0076002401488610e264b1a014c01f00422d2404b8bd9232200bc014401f804200dc2a884bb012e15ac00d800909fa075c00180350d0e0344000816d06964ae434e885710aa213c42c92610fa61efc8cd875d022e010c04c819d0332036c22381cf0ec21ffc2a3801f005e04da01bc097004215ac02f40358d421a9c5c9402b8c4e002200dc02121ee1c0c2b5801b001e290200dc0350056006c004803718a21ab4313803f0b9249f4520895d156a0d4c1b287bc807f00ac0204037806a00ac24186b702aa010201ac02b177200d4004834b148100d60158035109e26d4520802b177200241a5803729a629b201bc0f30057009c010401b80362dcc04b855b23ba439c0048b93140a2d645a4802b06961894ad58a810d3a00142ad86d129c201bc0be82b70279006e00d8b72806b002488590fd188a46d45f840338db60022014c0c5007d006e041854b000e006c5be80830a962d24004800716ce111429590ef012e157c1f98167172614fc887821d295e033c325802880570024000814d007628144728a60801300ac00480158dde0072004c70300e602e400a808d0e0601cc0048037000201eca24836500ed005600a854f008a4354004c035001202b40154009802a001429c870300e6032401986770d7201ec05c805d02d6023403b800106ca080c1aa8bb7247e002405789a926a256ec096817b074e01ac71192bd24e900ce00a870300e601ec05c92a500ba05ac0e88077010e46448eb8062802b01ec00a802b812e01ca00ac01500fa00d4033802b014a00cc03b8365125e1fec046800112862eda019c01524fa00ca015c6ef0ad600aa01ac0150a9600ce000808c8057003c0464015812e0052012c097001b003401d800701a24a942e880e4801b007401a800d06fe02ec436804b090e4d441bd84fd0aa20fc41c3839b058e139427393c305de0122006c0bb00564834006802500660e5c21085910039009600680bb090e00ac01a89a926a2011c0c182a1053e468490f8671134e007406481490a060092023c01d04e2329405d8035008e011402b8a6114722914515847b0bae1a1c492807f14ad015e0228271194a4d4405d89a9006a00341bd863f047e02dc02b85d7147a170406b81290cee0b249a681510c06055a02bc00d008a32949a880bb135200d402384f100ae1a1c2eb92dd1462079403fc5c102ce1d4202bc02b0492084c2eb83a714460e6c0d740478136023402b8084801b02ec243803513524d441bd837f001a011403f8ca5019a0e6c9e18046819b099425881550251011e023934d0325011e08e8129008d01fe05d89a926a201fa006c017001901fe243816b0c96033c02983b708a611341c6807f0aaa3302034c005000d00de19f807b011a00041aa803700d1031e1a48d9e812b18b4a4b405f801e001a01cc44719cd006631c8038800f001c00c8095011a017c047919d009f175c027405f812a023400c805f07f643dc02b40958032017c01d8349012a43dc52085410255025602f803b1992006431b8cc70016025401789f8812b006402f8637012e562c87b89c080bf00ec04b8241018e021400c8687019a1b6c0c1884f136a2824aa487de8033)) (q (ReplayFast.packedGroup 4 0xe02009c69d05ce16d2005c007004213f42a781a100c9001e01084fd0042075c2a7805b0391000601081d70042011400080170241000601080450196001c0d684bb00020b049ab8d791abe3c9c07f83750602004c6e54007804243dc03880070016006404980148033005c003c021008a357c003802121ee011409095870df2059c6ae8d5f00e20dd479383711b96034c13b80d90602022404e80bd0e621e6c761822900020b0401080450e06008c0e28687018e0ab4059831a802f00840389492802b1be4ac380d880170084003800b0ad6025c36980bb000a000400782b5176e48fc00680010d3a15ac00784fd005a46ec931400d800a000434e81ad027a49d2003c355000d002e0388004800f0004002c003012e0074002800b1472001c006854b148a11ec5db817b02ce0d544d49351004a005402281d707024c2c343831f124a0384515806d27e9002e0028007001a0d5405d82c9004a49f40c1854b002a032400e81d707024c2c18f80e100160dac8c8400b8c6e00144fe89fb2b1627e41cb8cfe800b00c4002803b0016078405880d4801700c4002803b0c6e002c00a4005803a00342a8800509fa07241aa802500ea0e0200ac017002a1c0c0614015802e001c00a85630109005e04b8085002e007c30e801d012243dc35080a10032) (q (ReplayFast.packedGroup 3 0x19ec37c800d273a004c00580e0802717fc34e800105d616d2006c0210a9e0192005c151261500260058021000213f42a780070342072402293790d3a48b40138105001a1414209800902dd0036010800109fa153c00381a1039201149bc869d245a009c0098209273a0b1c37c800d247d004e01080010a9e001c9bc81a109fa0724022869d245a4a940058027020a0e6c004818102de41f400a80750025005600081450bc9004e0108001000e4de40b3870305de0a942e881cb01521a1c063400b8042000427e854f000e06840e4804526f21a7491683db02a6009c2fd860b001648fc37c939d002616d417581f30036) (ReplayFast.packedGroup 1 0x280030042075c0108071000206ec00080110041000601087030ad6003c010800109fa153c00381a1039201149bc869d245a054c01380090da6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h22 h46 h52 h60 h64 h78 h79 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z7447,(R u1 Z4 1)⟩,⟨Z926,(R (R Z4807 u78 78) u91 91),Z926,Z926⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),Z6780,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3993 u78 78),Z7646,(R u68 Z171 68)⟩,⟨Z1155,(R (R Z5218 u91 91) u120 120),Z1155,Z1155⟩,⟨(R u57 Z2102 57),Z5970,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z6923 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4338 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5358,Z1352,Z1352⟩,⟨(R u106 Z2272 106),Z6274,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7107,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4635 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5493 u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2486 128),(R Z6553 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3534,Z7280,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3803,Z7501,(R u65 Z24 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4842 u78 78),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1970,(R Z5798 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z6803,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R Z4031 u78 78),(R Z7693 u46 46),Z225⟩,⟨(R u96 Z1216 96),Z5277,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2176 106),Z6042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6976,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z464 u42 42),Z4374,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5398,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2344,Z6330,Z2344,Z2344⟩,⟨Z3355,Z7134,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z732 79),Z4672,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u106 Z1752 106),Z5530,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z7329,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3858,(R Z7553 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z4879 u78 78) u120 120),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u103 Z2018 103),Z5822,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2843 117),(R Z6835 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4218,(R Z7755 u46 46),(R (R Z307 u15 15) u39 39)⟩,⟨Z1288,Z5297,Z1288,Z1288⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,⟨(R u60 (R u52 Z3072 52) 60),Z7038,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u4 Z551 4),Z4420,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u22 Z1505 22),(R Z5423 u91 91),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2413,Z6410,Z2413,Z2413⟩,⟨Z3418,Z7196,Z3418,Z3418⟩⟩,⟨⟨Z758,(R Z4718 u120 120),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5567,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6726,Z2659,Z2659⟩,⟨Z3642,(R Z7367 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,Z7594,(R u4 Z154 4)⟩,⟨(R u22 Z1093 22),(R (R Z4900 u78 78) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2050,(R Z5848 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2922 57),(R Z6870 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4282,(R Z7843 u46 46),(R u4 Z351 4)⟩,⟨Z1320,(R (R Z5323 u91 91) u120 120),Z1320,Z1320⟩,⟨Z2233,Z6210,Z2233,Z2233⟩,⟨(R u128 Z3196 128),Z7069,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,(R Z5474 u91 91),Z1566,Z1566⟩,⟨(R u79 Z2443 79),(R Z6477 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3469,Z7242,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4784 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R u52 Z2689 52),Z6752,(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3696,Z7418,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7455 u95 95),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4812 u78 78) u91 91),Z941,Z941⟩,⟨(R Z1950 u46 46),Z5700,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),(R Z6784 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z175,(R Z4003 u78 78),(R Z7654 u95 95),Z175⟩,⟨(R Z1176 u95 95),Z5226,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5986,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6935,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5382,Z1364,Z1364⟩,⟨Z2308,Z6294,Z2308,Z2308⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨Z657,Z4649,Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5498 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2492 128),(R Z6570 u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7509,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4847 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z5803 u120 120),Z1974,Z1974⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6818,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨Z243,(R Z4041 u78 78),(R Z7702 u95 95),Z243⟩,⟨(R u57 Z1242 57),(R Z5281 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),Z6070,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3010 57),Z6987,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4392,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,Z5403,Z1470,Z1470⟩,⟨Z2376,Z6350,Z2376,Z2376⟩,⟨Z3375,(R Z7142 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z738 79),(R Z4678 u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1787 u39 39),Z5553,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2560,Z6678,Z2560,Z2560⟩,⟨Z3596,(R Z7339 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R Z7569 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4884 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2024 103),(R Z5828 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2847 117),(R Z6844 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4230,(R Z7763 u46 46),(R u79 Z321 79)⟩,⟨Z1294,(R Z5303 u120 120),Z1294,Z1294⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7048,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4488,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u22 Z1509 22),(R (R Z5427 u91 91) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2428,Z6426,Z2428,Z2428⟩,⟨Z3425,Z7212,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u15 15),(R Z4768 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1831 4),Z5572,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6733,Z2665,Z2665⟩,⟨Z3649,(R Z7388 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R Z7602 u95 95),(R u4 Z158 4)⟩,⟨(R u22 Z1099 22),Z5199,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z2054 u39 39),Z5856,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2929 57),Z6887,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4294,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,Z5331,Z1329,Z1329⟩,⟨Z2238,Z6224,Z2238,Z2238⟩,⟨(R u128 Z3200 128),(R Z7073 u95 95),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z606,(R Z4608 u120 120),Z606,Z606⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5479 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6494,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3475,Z7251,Z3475,Z3475⟩⟩,⟨⟨(R u22 Z869 22),(R Z4791 u78 78),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5679,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2725 53),Z6759,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3725,(R Z7425 u95 95),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7463,(R u1 Z14 1)⟩,⟨Z966,(R Z4819 u78 78),Z966,Z966⟩,⟨Z1961,Z5707,Z1961,Z1961⟩,⟨(R u117 Z2749 117),(R Z6789 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4020 u78 78),Z7664,(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),Z5230,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2126 121),(R Z5994 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z6942 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4351 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,Z5388,Z1396,Z1396⟩,⟨(R Z2319 u46 46),Z6306,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3325,(R Z7119 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z664,Z4655,Z664,Z664⟩,⟨(R Z1734 u42 42),(R (R Z5504 u91 91) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2497 128),Z6606,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3568,Z7301,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z7516,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4870 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2007 103),Z5810,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6824,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4045 u78 78),(R Z7723 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),Z5286,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2184 106),(R Z6086 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3014 57),Z6998,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,Z4402,Z517,Z517⟩,⟨Z1479,(R Z5408 u120 120),Z1479,Z1479⟩,⟨(R u106 Z2385 106),(R Z6366 u95 95),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3385,(R Z7163 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z746 79),(R Z4693 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u103 Z1796 103),Z5558,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2605,Z6716,Z2605,Z2605⟩,⟨Z3610,(R Z7353 u95 95),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R Z7579 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4889 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2028 103),(R Z5834 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u52 Z2878 52),(R (R Z6852 u46 46) u95 95),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z334,Z4246,(R (R Z7787 u46 46) u95 95),Z334⟩,⟨Z1305,(R Z5309 u120 120),Z1305,Z1305⟩,⟨Z2216,Z6158,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7056,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4497 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1519,(R Z5446 u91 91),Z1519,Z1519⟩,⟨(R u79 Z2434 79),Z6449,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3441,Z7221,Z3441,Z3441⟩⟩,⟨⟨(R Z784 u32 32),(R Z4775 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5577 u120 120),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6737,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩,⟨Z3674,Z7401,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3982 u78 78),Z7633,(R u68 Z163 68)⟩,⟨Z1129,(R Z5204 u120 120),Z1129,Z1129⟩,⟨(R u103 Z2060 103),(R Z5864 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2934 121),Z6896,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4300 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5335,Z1337,Z1337⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨Z3231,Z7079,Z3231,Z3231⟩⟩,⟨⟨Z619,Z4624,Z619,Z619⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5483 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,⟨Z3498,(R Z7260 u95 95),Z3498,Z3498⟩⟩,⟨⟨Z899,(R (R Z4795 u78 78) u120 120),Z899,Z899⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5683 u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2729 53),Z6766,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3732,(R Z7430 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7475 u46 46),(R u1 Z18 1)⟩,⟨Z970,(R Z4824 u78 78),Z970,Z970⟩,⟨Z1965,Z5794,Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6798,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4024 u78 78),(R Z7682 u46 46),(R u65 Z212 65)⟩,⟨(R u22 Z1185 22),Z5249,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u106 Z2167 106),Z6010,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6966,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z446,(R (R Z4356 u91 91) u120 120),Z446,Z446⟩,⟨(R u60 Z1410 60),Z5392,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2325,Z6318,Z2325,Z2325⟩,⟨Z3341,(R Z7128 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z675 u46 46),(R Z4660 u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1744,Z5524,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,Z7317,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,Z7526,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4875 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2011 103),Z5817,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2810 53),(R Z6830 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,Z4197,(R Z7736 u95 95),Z281⟩,⟨(R u121 Z1271 121),Z5291,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2188 106),Z6110,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3039 121),Z7017,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4407 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1497 u95 95),(R Z5414 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2401,(R Z6386 u46 46),Z2401,Z2401⟩,⟨Z3412,Z7189,Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4705,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1805,(R Z5562 u120 120),Z1805,Z1805⟩,⟨Z2611,Z6720,Z2611,Z2611⟩,⟨Z3633,Z7359,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3878,(R Z7588 u95 95),(R u4 Z144 4)⟩,⟨(R u22 Z1082 22),(R (R Z4894 u78 78) u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2042,Z5842,Z2042,Z2042⟩,⟨(R u57 Z2917 57),Z6863,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R Z7823 u46 46),(R u4 Z341 4)⟩,⟨Z1313,(R Z5318 u91 91),Z1313,Z1313⟩,⟨Z2223,Z6186,Z2223,Z2223⟩,⟨(R Z3180 u64 64),Z7062,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4590,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,(R (R Z5450 u91 91) u120 120),Z1533,Z1533⟩,⟨(R u103 Z2438 103),Z6462,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3451,Z7228,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R Z4779 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z5583 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 (R u52 Z2680 52) 60),Z6742,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩,⟨Z3689,(R Z7407 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3988 u78 78),Z7640,(R u68 Z167 68)⟩,⟨Z1146,(R Z5214 u91 91),Z1146,Z1146⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z6914,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,Z4312,Z384,Z384⟩,⟨Z1344,Z5354,Z1344,Z1344⟩,⟨(R u60 Z2259 60),(R Z6258 u95 95),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3237,(R Z7091 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z638 79),Z4630,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1649 96),(R Z5488 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6542,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3528,(R Z7274 u46 46),Z3528,Z3528⟩⟩,⟨⟨Z914,(R (R Z4801 u78 78) u91 91),Z914,Z914⟩,⟨(R u117 Z1917 117),Z5688,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),(R Z6770 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,Z7439,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7448,(R u1 Z5 1)⟩,⟨Z935,(R (R Z4808 u78 78) u91 91),Z935,Z935⟩,⟨(R Z1946 u46 46),(R Z5694 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3996 u78 78),Z7647,(R u68 Z172 68)⟩,⟨Z1161,(R Z5220 u91 91),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5974,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6928 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4341 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R Z5359 u120 120),Z1353,Z1353⟩,⟨(R u106 Z2281 106),(R Z6278 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7108,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z653,(R Z4636 u120 120),Z653,Z653⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨Z2487,(R Z6554 u46 46),Z2487,Z2487⟩,⟨Z3540,(R Z7283 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7502,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4843 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z5800,Z1971,Z1971⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6809 u95 95),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z228,(R Z4032 u78 78),Z7694,Z228⟩,⟨(R (R Z1231 u86 86) u120 120),Z5278,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2177 106),Z6046,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6978 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z466 u42 42),Z4376,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1447,(R Z5399 u120 120),Z1447,Z1447⟩,⟨Z2346,(R Z6334 u46 46),Z2346,Z2346⟩,⟨Z3357,(R Z7139 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z733 79),Z4673,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u106 Z1755 106),Z5531,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7333,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3859,(R Z7557 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4881 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2021 103),Z5823,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6839 u95 95),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z310,Z4219,Z7756,Z310⟩,⟨Z1289,Z5298,Z1289,Z1289⟩,⟨Z2198,Z6129,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z7042,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4478,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1506,(R Z5424 u91 91),Z1506,Z1506⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6416 u95 95),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩,⟨⟨Z771,(R Z4719 u120 120),Z771,Z771⟩,⟨(R u4 Z1825 4),(R Z5568 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u116 116),(R Z6727 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3644,(R Z7373 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3883,(R Z7599 u95 95),(R u4 Z155 4)⟩,⟨(R u22 Z1095 22),(R Z4903 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2051 u39 39),(R Z5849 u120 120),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2926 57),(R Z6874 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4286,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,(R Z5325 u91 91),Z1322,Z1322⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨(R u128 Z3197 128),Z7070,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R Z5475 u91 91),Z1568,Z1568⟩,⟨(R u103 Z2444 103),(R Z6478 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3470,Z7243,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R Z4785 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z5675,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6754,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3718,(R Z7419 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R Z7456 u95 95),(R u1 Z11 1)⟩,⟨Z944,(R Z4814 u78 78),Z944,Z944⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u117 Z2745 117),Z6786,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4004 u78 78),(R (R Z7656 u46 46) u95 95),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),Z5227,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2121 121),Z5989,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6939,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1365,Z5383,Z1365,Z1365⟩,⟨Z2313,Z6298,Z2313,Z2313⟩,⟨Z3319,(R Z7114 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z658,Z4650,Z658,Z658⟩,⟨(R u65 Z1700 65),(R (R Z5499 u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R (R Z6586 u46 46) u95 95),Z2493,Z2493⟩,⟨Z3548,Z7296,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,Z7512,(R u65 Z30 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4848 u78 78),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6819,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u22 Z244 22),(R Z4042 u78 78),Z7706,(R u22 Z244 22)⟩,⟨(R u57 Z1245 57),Z5283,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2181 106),Z6074,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3011 57),(R Z6992 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,Z4396,Z493,Z493⟩,⟨Z1471,(R Z5404 u120 120),Z1471,Z1471⟩,⟨(R u106 Z2379 106),Z6354,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z740 79),Z4686,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1788 u39 39),Z5554,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u52 Z2572 52),(R Z6689 u46 46),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3606,(R Z7344 u95 95),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R Z7574 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4885 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),Z5830,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6845,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4233,(R Z7771 u95 95),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1299,Z5305,Z1299,Z1299⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4489,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,(R Z5429 u91 91),Z1510,Z1510⟩,⟨(R u103 Z2429 103),Z6430,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3427,Z7216,Z3427,Z3427⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4769 u78 78) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),(R Z5573 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2667 52),Z6734,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3651,(R Z7392 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3943,(R Z7623 u46 46),(R u68 Z160 68)⟩,⟨(R u22 Z1100 22),Z5200,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2055 u39 39),(R Z5858 u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2930 121),Z6888,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4297 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z5332,Z1331,Z1331⟩,⟨Z2239,Z6234,Z2239,Z2239⟩,⟨Z3204,Z7076,Z3204,Z3204⟩⟩,⟨⟨Z608,Z4616,Z608,Z608⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5480 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2454,Z6502,Z2454,Z2454⟩,⟨Z3489,(R Z7253 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u22 Z882 22),(R Z4792 u78 78),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u117 Z1903 117),Z5680,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6760 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,Z7426,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7468,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4820 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1962,Z5790,Z1962,Z1962⟩,⟨(R u117 Z2750 117),Z6790,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4021 u78 78),Z7667,(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),(R Z5231 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),Z6949,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4353 u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u60 Z1398 60),Z5389,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2320 u46 46),Z6310,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩,⟨⟨Z666,Z4656,Z666,Z666⟩,⟨(R Z1736 u42 42),(R (R Z5505 u91 91) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2498,Z6610,Z2498,Z2498⟩,⟨Z3574,Z7302,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7518 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4871 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2008 103),(R Z5812 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2806,(R Z6825 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z277 u86 86),(R Z4047 u78 78),(R Z7727 u46 46),(R Z277 u86 86)⟩,⟨(R u57 Z1254 57),Z5287,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2185 106),Z6102,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3015 57),(R (R Z7005 u46 46) u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4404,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1481,Z5410,Z1481,Z1481⟩,⟨(R u106 Z2386 106),Z6370,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3386,(R Z7167 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,Z5559,Z1799,Z1799⟩,⟨(R Z2607 u116 116),Z6717,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,Z7582,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2029 103),Z5837,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2883 u64 64),(R Z6853 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4248,(R Z7788 u95 95),(R u4 Z335 4)⟩,⟨Z1310,Z5312,Z1310,Z1310⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7057,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4498 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u22 Z1520 22),(R Z5447 u91 91),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u103 Z2435 103),Z6450,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3443,Z7222,Z3443,Z3443⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4776 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5579,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u60 (R u52 Z2674 52) 60),Z6738,(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩,⟨Z3675,(R Z7402 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3984 u78 78),(R Z7634 u95 95),(R u68 Z164 68)⟩,⟨Z1134,Z5206,Z1134,Z1134⟩,⟨(R u103 Z2061 103),(R Z5865 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2936 121),(R Z6897 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4306,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R Z5336 u120 120),Z1338,Z1338⟩,⟨(R u60 Z2248 60),Z6250,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3232 u64 64),Z7083,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4626,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1646 96),(R (R Z5484 u91 91) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,(R Z6518 u46 46),Z2472,Z2472⟩,⟨Z3501,(R (R Z7261 u46 46) u95 95),Z3501,Z3501⟩⟩,⟨⟨Z905,(R Z4797 u78 78),Z905,Z905⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5685,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2731 53),Z6767,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3733,Z7434,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7479 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4825 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z5795,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6800,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4027 u78 78),(R Z7688 u95 95),(R u65 Z214 65)⟩,⟨(R u22 Z1186 22),Z5250,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u106 Z2169 106),(R Z6014 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2981 121),(R Z6967 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z452,(R Z4362 u91 91),Z452,Z452⟩,⟨(R Z1415 u32 32),(R Z5393 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2330,Z6322,Z2330,Z2330⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩,⟨⟨(R Z676 u46 46),Z4665,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u106 Z1746 106),Z5525,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3583,Z7320,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R Z7527 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1018 u116 116),(R Z4876 u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u103 Z2012 103),Z5818,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2817 53),Z6831,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4199,(R (R Z7737 u46 46) u95 95),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7018 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4408 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,Z5417,Z1498,Z1498⟩,⟨Z2402,Z6390,Z2402,Z2402⟩,⟨Z3413,Z7190,Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4713 u120 120),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u103 Z1808 103),Z5564,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2613,Z6721,Z2613,Z2613⟩,⟨Z3635,(R Z7364 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,Z7591,(R u4 Z147 4)⟩,⟨(R u22 Z1087 22),(R Z4896 u78 78),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2044,(R Z5843 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2918 57),Z6864,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R Z7827 u46 46),(R u4 Z345 4)⟩,⟨Z1316,(R Z5319 u91 91),Z1316,Z1316⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),Z7063,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4594,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1539 96),(R Z5452 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2440 79),Z6466,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3455,Z7230,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4780 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z5586,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 (R u52 Z2681 52) 60),Z6743,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩,⟨Z3690,Z7411,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3989 u78 78) u91 91),(R Z7643 u95 95),(R u68 Z168 68)⟩,⟨Z1151,(R Z5215 u91 91),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6919,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨Z1346,Z5355,Z1346,Z1346⟩,⟨(R Z2264 u42 42),Z6262,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3242 128),(R Z7098 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u79 Z639 79),Z4632,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5489 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6545,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3530,Z7275,Z3530,Z3530⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4804 u78 78) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R Z5689 u120 120),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6773,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3739,(R Z7440 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R Z7449 u46 46),(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z4809 u78 78) u91 91) u120 120),Z938,Z938⟩,⟨(R Z1948 u46 46),Z5697,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),Z6782,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4001 u78 78),(R Z7648 u46 46),(R u68 Z173 68)⟩,⟨Z1167,(R Z5221 u91 91),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5978,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,Z6933,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),(R Z4342 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5361,Z1358,Z1358⟩,⟨(R Z2293 u124 124),(R Z6280 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7109 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5495 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,(R Z6556 u46 46),Z2489,Z2489⟩,⟨Z3543,(R Z7287 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,Z7507,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4844 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z6812,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u22 Z236 22),(R (R Z4035 u78 78) u120 120),(R Z7699 u95 95),(R u22 Z236 22)⟩,⟨Z1235,Z5279,Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z6054,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6979,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u106 Z476 106),Z4386,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1450,Z5401,Z1450,Z1450⟩,⟨Z2347,(R Z6336 u46 46),Z2347,Z2347⟩,⟨Z3359,(R Z7140 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z735 79),Z4674,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1761,Z5551,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6662,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R Z7334 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3860,Z7567,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4882 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2022 103),(R Z5824 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4221,(R Z7759 u46 46),(R u79 Z315 79)⟩,⟨Z1290,(R Z5299 u120 120),Z1290,Z1290⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7043,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4480,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z5425 u91 91),Z1507,Z1507⟩,⟨(R (R Z2425 u15 15) u39 39),Z6418,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3422,(R Z7198 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z773,(R Z4720 u120 120),Z773,Z773⟩,⟨(R u4 Z1827 4),Z5570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u116 116),Z6731,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3645,(R Z7379 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R Z7600 u95 95),(R u4 Z156 4)⟩,⟨(R u22 Z1097 22),(R Z5193 u91 91),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2052 u39 39),Z5852,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2927 57),(R Z6878 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R Z5326 u91 91),Z1326,Z1326⟩,⟨Z2236,(R Z6218 u46 46),Z2236,Z2236⟩,⟨(R u128 Z3198 128),Z7071,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4606 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,(R Z5476 u91 91),Z1571,Z1571⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6482,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3471,(R Z7244 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R Z4787 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1888 53),(R Z5676 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),(R Z6755 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3719,Z7423,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R (R Z7457 u46 46) u95 95),(R u1 Z12 1)⟩,⟨Z956,(R Z4817 u78 78),Z956,Z956⟩,⟨Z1954,(R Z5703 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z6787,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4016 u78 78),(R Z7657 u95 95),(R u1 Z180 1)⟩,⟨Z1178,Z5228,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z5990,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z6940,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4349 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5385,Z1367,Z1367⟩,⟨(R Z2316 u46 46),Z6302,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,Z7115,Z3321,Z3321⟩⟩,⟨⟨Z660,Z4653,Z660,Z660⟩,⟨Z1706,(R Z5501 u91 91),Z1706,Z1706⟩,⟨(R u128 Z2494 128),(R Z6589 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3550,Z7297,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z7513 u95 95),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4868 u78 78),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1976,(R Z5807 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2785 117),(R Z6820 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u22 Z248 22),(R Z4043 u78 78),Z7707,(R u22 Z248 22)⟩,⟨(R u57 Z1248 57),Z5284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2182 106),Z6078,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3012 57),Z6995,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4398,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1472,Z5406,Z1472,Z1472⟩,⟨(R u106 Z2380 106),Z6358,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3382,(R Z7148 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z742 79),Z4690,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5555 u120 120),Z1789,Z1789⟩,⟨(R u52 Z2576 52),(R Z6690 u46 46),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3608,(R Z7349 u46 46),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,Z7575,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4887 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2026 103),Z5831,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u52 Z2866 52),(R Z6850 u95 95),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4238 u120 120),(R (R Z7778 u46 46) u95 95),(R u103 Z323 103)⟩,⟨Z1300,Z5306,Z1300,Z1300⟩,⟨Z2213,Z6150,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7053,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4490,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u22 Z1517 22),(R Z5430 u91 91),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u79 Z2431 79),(R Z6434 u46 46),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3428,Z7217,Z3428,Z3428⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4770 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5575,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u60 (R u52 Z2668 52) 60),Z6735,(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩,⟨Z3671,Z7399,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3950,Z7624,(R u68 Z161 68)⟩,⟨(R u22 Z1101 22),Z5201,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2056,(R Z5859 u120 120),Z2056,Z2056⟩,⟨(R u121 Z2932 121),Z6890,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4298 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z5333,Z1335,Z1335⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3209,Z7077,Z3209,Z3209⟩⟩,⟨⟨Z609,Z4620,Z609,Z609⟩,⟨(R u96 Z1643 96),(R Z5481 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,Z6506,Z2459,Z2459⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩,⟨⟨Z888,(R Z4793 u78 78),Z888,Z888⟩,⟨(R u117 Z1905 117),Z5681,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2727 53),Z6761,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3729,Z7428,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R Z7470 u46 46),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R Z4821 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1963,Z5791,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z6795,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4022 u78 78),(R Z7674 u46 46),(R u65 Z207 65)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z6002,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6961,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z436,(R (R Z4354 u91 91) u120 120),Z436,Z436⟩,⟨(R u60 Z1403 60),Z5390,(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2321,(R Z6313 u95 95),Z2321,Z2321⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨Z669,(R Z4658 u120 120),Z669,Z669⟩,⟨(R Z1738 u42 42),(R Z5508 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u128 Z2499 128),(R Z6614 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3575,(R Z7303 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3833,(R Z7522 u95 95),Z35⟩,⟨(R u68 Z1008 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),(R Z5813 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2807 53),Z6826,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4048 u78 78),(R Z7733 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R Z5288 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2186 106),Z6106,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3036 121),(R Z7006 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4405 u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1495 u95 95),Z5411,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2391 106),Z6374,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3388,(R Z7179 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4696 u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u103 Z1802 103),Z5560,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2608 u116 116),Z6718,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,Z7357,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R Z7584 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4892 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z5838,Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6858,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4249,(R (R Z7791 u46 46) u95 95),(R u4 Z339 4)⟩,⟨Z1311,(R Z5313 u91 91),Z1311,Z1311⟩,⟨Z2221,Z6174,Z2221,Z2221⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R Z4499 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),(R Z5448 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6454,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3445,(R Z7223 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4777 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1848 68),Z5580,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 (R u52 Z2675 52) 60),(R Z6739 u95 95),(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩,⟨Z3677,Z7405,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3986 u78 78),Z7635,(R u68 Z165 68)⟩,⟨Z1135,Z5207,Z1135,Z1135⟩,⟨(R u103 Z2065 103),Z5868,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2937 121),Z6902,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4309,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1339,Z5338,Z1339,Z1339⟩,⟨(R u60 Z2250 60),Z6253,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4628,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5486 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6537,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,(R Z7262 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R Z911 u86 86),(R Z4798 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5686,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2732 53),Z6768,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3735,(R Z7435 u95 95),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7483 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4840 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1967,Z5796,Z1967,Z1967⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6801,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4028 u78 78),Z7691,(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R Z5254 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2173 106),(R Z6016 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6968,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z461,(R Z4364 u91 91),Z461,Z461⟩,⟨(R u96 Z1431 96),Z5395,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,Z6326,Z2334,Z2334⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨(R Z677 u46 46),Z4666,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u106 Z1749 106),Z5527,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3586,(R Z7323 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,Z7528,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4877 u78 78),Z1023,Z1023⟩,⟨(R u103 Z2013 103),(R Z5819 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2819 53),Z6833,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4200,(R Z7738 u95 95),(R Z304 u39 39)⟩,⟨(R u121 Z1280 121),(R Z5294 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,Z6118,Z2190,Z2190⟩,⟨(R u60 (R u52 Z3066 52) 60),(R Z7023 u46 46),(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨(R Z1499 u95 95),(R Z5419 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2404,Z6402,Z2404,Z2404⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4714 u120 120),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨(R u52 Z2623 52),(R Z6722 u95 95),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3637,(R Z7365 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,Z7592,(R u4 Z152 4)⟩,⟨(R u22 Z1088 22),(R Z4897 u78 78),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2046,Z5845,Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R Z6865 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4268,(R Z7833 u46 46),(R u4 Z346 4)⟩,⟨Z1317,(R Z5320 u91 91),Z1317,Z1317⟩,⟨Z2225,Z6202,Z2225,Z2225⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7064 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4596,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5453 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u103 Z2441 103),Z6470,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3456,Z7235,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R Z4782 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z5672,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 (R u52 Z2683 52) 60),(R Z6744 u46 46),(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩,⟨Z3691,Z7412,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3990 u78 78) u91 91),Z7644,(R u68 Z169 68)⟩,⟨Z1152,(R Z5216 u91 91),Z1152,Z1152⟩,⟨(R u57 Z2097 57),Z5962,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2942 121),Z6920,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,Z5356,Z1347,Z1347⟩,⟨(R u106 Z2269 106),Z6266,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3263 u95 95),Z7101,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4633 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5490 u91 91) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2483 128),Z6546,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3531,Z7278,Z3531,Z3531⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4805 u78 78) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨(R u117 Z2738 117),Z6774,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3741,(R Z7444 u95 95),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,Z7450,(R u1 Z8 1)⟩,⟨Z940,(R (R Z4811 u78 78) u91 91),Z940,Z940⟩,⟨(R Z1949 u46 46),(R Z5698 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z6783,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4002 u78 78),Z7649,(R u68 Z174 68)⟩,⟨Z1174,Z5223,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5982,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6934,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4343 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5362,Z1363,Z1363⟩,⟨Z2295,Z6282,Z2295,Z2295⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7110,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z655,Z4648,Z655,Z655⟩,⟨(R u65 Z1689 65),(R Z5497 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6558,Z2491,Z2491⟩,⟨Z3545,Z7294,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R Z7508 u46 46),(R u65 Z28 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4845 u78 78) u120 120),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6814 u46 46),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u22 Z242 22),(R (R Z4036 u78 78) u120 120),(R (R Z7701 u46 46) u95 95),(R u22 Z242 22)⟩,⟨(R u57 Z1239 57),Z5280,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2179 106),Z6058,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6986,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u106 Z482 106),Z4388,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1469,Z5402,Z1469,Z1469⟩,⟨(R u106 Z2375 106),Z6338,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3373,(R (R Z7141 u46 46) u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z736 79),Z4676,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,Z7337,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7568,Z88⟩,⟨(R u53 Z1039 53),(R Z4883 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2023 103),Z5827,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6843,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4222,Z7760,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1291,Z5302,Z1291,Z1291⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7047,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4482,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u22 Z1508 22),(R Z5426 u91 91),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6422,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3424,Z7204,Z3424,Z3424⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4732,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5571,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R Z2662 u116 116),Z6732,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3647,(R Z7384 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R (R Z7601 u46 46) u95 95),(R u4 Z157 4)⟩,⟨(R u22 Z1098 22),Z5194,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z2053 u39 39),Z5855,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2928 57),Z6886,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4293,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5328,Z1328,Z1328⟩,⟨Z2237,Z6222,Z2237,Z2237⟩,⟨(R u128 Z3199 128),Z7072,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z599,(R Z4607 u120 120),Z599,Z599⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5477 u91 91) u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2446 79),Z6493,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3472,(R Z7248 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z864,(R Z4790 u78 78),Z864,Z864⟩,⟨(R u53 Z1891 53),Z5678,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z6758,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3722,Z7424,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7462,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z4818 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,(R Z5704 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2748 117),Z6788,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4018 u78 78),Z7661,(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),Z5229,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2125 121),(R Z5993 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z6941,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4350 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5386 u120 120),Z1394,Z1394⟩,⟨(R Z2318 u46 46),Z6305,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,Z7118,Z3323,Z3323⟩⟩,⟨⟨Z663,Z4654,Z663,Z663⟩,⟨Z1712,(R Z5502 u91 91),Z1712,Z1712⟩,⟨(R u128 Z2496 128),Z6602,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3566,(R Z7298 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7514,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4869 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),Z5809,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2787 117),Z6823,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R Z4044 u78 78),(R Z7719 u46 46),Z250⟩,⟨(R u57 Z1250 57),Z5285,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2183 106),Z6082,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3013 57),(R Z6997 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4400,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,Z5407,Z1473,Z1473⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3384,(R Z7159 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z744 79),Z4692,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1790 u39 39),Z5557,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2585,Z6713,Z2585,Z2585⟩,⟨Z3609,Z7350,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,Z7578,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4888 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2027 103),(R Z5833 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2869,(R Z6851 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4239 u120 120),(R (R Z7783 u46 46) u95 95),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1302,(R Z5308 u120 120),Z1302,Z1302⟩,⟨Z2214,(R Z6154 u46 46),Z2214,Z2214⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7055,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4493,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u22 Z1518 22),(R Z5445 u91 91),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u103 Z2432 103),Z6438,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4772 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2670 52),Z6736,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3672,Z7400,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,(R Z7627 u46 46),(R u68 Z162 68)⟩,⟨(R u22 Z1102 22),Z5203,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u103 Z2058 103),Z5862,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2933 121),(R Z6892 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4299 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z5334,Z1336,Z1336⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨Z3211,(R Z7078 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4622,Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z5482 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2461,Z6510,Z2461,Z2461⟩,⟨Z3493,(R Z7259 u95 95),Z3493,Z3493⟩⟩,⟨⟨Z892,(R Z4794 u78 78),Z892,Z892⟩,⟨(R u117 Z1907 117),Z5682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6764,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3730,Z7429,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7474,(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R (R Z4822 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1964,(R Z5792 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2752 117),Z6796,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4023 u78 78),(R Z7678 u46 46),(R u65 Z208 65)⟩,⟨(R u22 Z1183 22),Z5234,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u106 Z2166 106),Z6006,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2979 121),Z6964,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R (R Z4355 u91 91) u120 120),Z440,Z440⟩,⟨(R u60 Z1404 60),Z5391,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2322,(R Z6314 u95 95),Z2322,Z2322⟩,⟨Z3339,(R Z7124 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z674 u46 46),(R Z4659 u120 120),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u106 Z1743 106),Z5523,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2502,Z6618,Z2502,Z2502⟩,⟨Z3579,(R Z7316 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,Z7525,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4874 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),Z5816,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2808 53),Z6829,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4196 u91 91),(R Z7735 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),Z5290,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2187 106),Z6109,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3037 121),(R Z7012 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4406 u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1496 u95 95),(R Z5413 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2398 u78 78),Z6382,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3390,(R Z7184 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z753 79),Z4701,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u103 Z1803 103),Z5561,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2610 u116 116),Z6719,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3632,(R Z7358 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,Z7585,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4893 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2041,(R Z5839 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2916 57),(R Z6859 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4252,(R Z7819 u46 46),(R u4 Z340 4)⟩,⟨Z1312,(R Z5315 u91 91),Z1312,Z1312⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7059 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4512,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1530 96),(R Z5449 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2437 79),Z6456,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4778 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1851 68),(R Z5582 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 (R u52 Z2677 52) 60),Z6740,(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩,⟨Z3679,Z7406,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3987 u78 78),(R Z7639 u46 46),(R u68 Z166 68)⟩,⟨Z1137,(R Z5213 u91 91),Z1137,Z1137⟩,⟨(R Z2082 u120 120),(R Z5871 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),(R Z6913 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1340,Z5339,Z1340,Z1340⟩,⟨(R u60 Z2252 60),Z6254,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3234 u64 64),(R Z7086 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4629,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5487 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6538,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3527,Z7267,Z3527,Z3527⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4799 u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),Z5687,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6769,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,Z7438,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7492 u95 95),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4841 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R u53 Z2758 53),(R Z6802 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4029 u78 78),Z7692,(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),Z5257,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2175 106),Z6018,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,Z6972,Z2999,Z2999⟩⟩,⟨⟨(R Z462 u42 42),(R Z4368 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1432 96),Z5396,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2342,Z6329,Z2342,Z2342⟩,⟨Z3353,(R Z7133 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z678 u46 46),Z4667,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1750,(R Z5528 u120 120),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6642,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3589,(R Z7328 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R Z7533 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z4878 u78 78),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u103 Z2016 103),Z5821,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2821 53),Z6834,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4217,Z7754,(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1282 u91 91),Z5296,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2194,Z6122,Z2194,Z2194⟩,⟨(R u60 (R u52 Z3067 52) 60),(R Z7027 u46 46),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R Z5422 u91 91),Z1500,Z1500⟩,⟨Z2407,Z6406,Z2407,Z2407⟩,⟨Z3417,Z7192,Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4716 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨Z2639,Z6725,Z2639,Z2639⟩,⟨Z3641,(R (R Z7366 u46 46) u95 95),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,(R Z7593 u46 46),(R u4 Z153 4)⟩,⟨(R u22 Z1090 22),(R (R Z4899 u78 78) u120 120),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,⟨(R u57 Z2921 57),Z6869,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4278,(R Z7837 u46 46),(R u4 Z347 4)⟩,⟨Z1319,(R Z5322 u91 91),Z1319,Z1319⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨(R Z3183 u46 46),Z7065,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z587 68),Z4598,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R Z5473 u91 91),Z1564,Z1564⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6474,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3458,Z7238,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),(R Z4783 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z5673,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6745,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩,⟨Z3692,Z7417,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3992 u78 78) u91 91),Z7645,(R u68 Z170 68)⟩,⟨Z1153,(R Z5217 u91 91),Z1153,Z1153⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z6921,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4334 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,Z5357,Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6270,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3293 128),(R Z7103 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4634 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5492 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2485,Z6550,Z2485,Z2485⟩,⟨Z3533,(R Z7279 u46 46),Z3533,Z3533⟩⟩,⟨⟨Z917,(R (R Z4806 u78 78) u91 91),Z917,Z917⟩,⟨Z1937,Z5692,Z1937,Z1937⟩,⟨(R u117 Z2739 117),(R Z6775 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3750,Z7445,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)
