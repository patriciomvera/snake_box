import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 125354929586222) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980291) (lf 1144026463994544204) (lf 13758980291) (lf 13758980291)) (node (lf 13282128667113555558440) (lf 103365905334286) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646761) (lf 3359083) (lf 1646761) (lf 1646761)) (node (lf 3154468875) (lf 1144039660281905252) (lf 3154468875) (lf 3154468875)) (node (lf 6107619411) (lf 124807187365900) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171728) (lf 7969822190140798730272) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161207443) (lf 138549069406332) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 918836583665713198) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 1022431475360464928) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 140752387965022) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550660251) (lf 963882479369502796) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 9372080995515052818484) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 1022435875822960708) (lf 123710025212065) (lf 123710025212065)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 918834390145531958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301381) (lf 1144034160575987796) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 792723704303091732) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3506547) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 100063074762796) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486509076) (lf 1022418280012775438) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 990893084097576996) (lf 2023603) (lf 2023603))) (node (node (lf 10256632912558071889926) (lf 102263641554990) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986675685277862) (lf 119852807913518) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 124806382272550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 14832378011) (lf 1035945571099918422) (lf 14832378011) (lf 14832378011)) (node (lf 97926681115941660810297348) (lf 963870383332311094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 140754334384208) (lf 141302345375905) (lf 141302345375905)) (lf 3326229))) (node (node (node (lf 1613957) (lf 3178841) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 1035930179480633402) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966988999) (lf 9371972927815693402198) (lf 14966988999) (lf 14966988999)) (node (lf 2056395) (lf 1153043560330412052) (lf 2056395) (lf 2056395))) (node (node (lf 10671497359) (lf 3441023) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 1008923970718318636) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 124809334915092) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007221) (lf 103366442483768) (lf 2007221) (lf 2007221))) (node (node (lf 7896026205551489900678) (lf 819754097288069172) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 833265998702641304) (lf 1144039658134208558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145255452758) (lf 118759067770968) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 9445872513900345000124)) (node (node (lf 14832607373) (lf 1144039658604183652) (lf 14832607373) (lf 14832607373)) (node (lf 15503794375) (lf 8412634134196832010298) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 5903624713299868942348) (lf 57731139018789) (lf 57731139018789)) (lf 3424547))) (node (node (node (lf 598041) (lf 3473761) (lf 598041) (lf 598041)) (node (lf 12416524455) (lf 139648580960340) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770662473870) (lf 9371981940512506298464) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906676941) (lf 882802294323183642) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 112160790339660) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 963869282075574318) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 103364428587034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 972885283463430212) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1026920779524898870) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198964) (lf 8265060178308352278580) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967038111) (lf 107764756799556) (lf 14967038111) (lf 14967038111)) (lf 3162371)) (node (node (lf 122606218043535) (lf 117658348077100) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047159881) (lf 8486484160886587736122) (lf 7047159881) (lf 7047159881)) (node (lf 65427989127207) (lf 140749300662284) (lf 65427989127207) (lf 65427989127207)) (lf 3522861)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 3422904355) (lf 139648580960302) (lf 3422904355) (lf 3422904355)) (node (lf 1794251) (lf 9371927886321861476428) (lf 1794251) (lf 1794251)) (node (lf 15638257865) (lf 1044931880103510030) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 24741897609229) (lf 1144052854421438588) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 972880884343177248) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 8925855788) (lf 1220629) (lf 1220629)) (node (lf 7986421815) (lf 1008908577555300398) (lf 7986421815) (lf 7986421815)) (node (lf 52232909840411) (lf 1044959918857977888) (lf 52232909840411) (lf 52232909840411)) (node (lf 15638143161) (lf 1044956072177893432) (lf 15638143161) (lf 15638143161))) (node (node (lf 12550627467) (lf 1144026464598868044) (lf 12550627467) (lf 12550627467)) (node (lf 14161584323) (lf 8264979114614571089974) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 140754334285892) (lf 141302345490641) (lf 141302345490641)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 1008906382693105718) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301325) (lf 1144040757645852756) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 828759098391986196) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42332338626571) (lf 3187075) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 963872580610506796) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 1022435872199081998) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859763) (lf 990906278237306916) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 117656804573230) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986125593821334) (lf 139646433132590) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853197) (lf 1022431475763118118) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 8560226107782356140102) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684845197) (lf 1008926172358901850) (lf 12684845197) (lf 12684845197)) (node (lf 918844288368394372) (lf 9371927874227233570870) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005126304) (lf 140752723837016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277079))) (node (node (node (lf 581639) (lf 3293529) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 112160789921868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966988943) (lf 8412724223781565628506) (lf 14966988943) (lf 14966988943)) (node (lf 1941613) (lf 828759098526203926) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 8925855751) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 119854284357676) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1022408384944848918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 120958628528184) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1008905281637974068) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 139646433361966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321431) (lf 127558583976040) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902529118)) (node (node (lf 990895282853200012) (lf 138547525812336) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15503909063) (lf 963872580610719802) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 792718206208000012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260709))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 15637749925) (lf 117658348290134) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632368042000) (lf 1144039658134306916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584211047) (lf 1153022670011826202) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 117658348478550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 1144013269854748718) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 124809334964250) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1044943977013116998) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458905) (lf 1144014369836744758) (lf 12416458905) (lf 12416458905)) (node (lf 450607) (lf 1144013269855010868) (lf 450607) (lf 450607)) (node (lf 1843297) (lf 124808529936464) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 999887088878043278) (lf 126454441230380) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15638012103) (lf 8486511182484352008250) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 140750105968652) (lf 135805324288167) (lf 135805324288167)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 963869286907691060) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 140752253468686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033385995) (lf 3457393) (lf 5033385995) (lf 5033385995)) (node (lf 11068532857727317475340) (lf 119852807602220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981902380672499858) (lf 140752723214348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 999920074293493792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981044251920580612) (lf 119855693643820) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691307031) (lf 1135009369000722478) (lf 3691307031) (lf 3691307031)) (node (lf 12765696388194831515674) (lf 1022418281489170468) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1108019664322756792) (lf 120960239239248) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 120407194820755) (lf 125353251864660) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 1022439174492110918) (lf 141302345474265) (lf 141302345474265)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1026919682362613892) (lf 1135007172259708982) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854109071898132676) (lf 8412697199984778100822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 140749300727828) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 3416479) (lf 13758505101) (lf 13758505101)) (node (lf 3557187603) (lf 1035930175722176556) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 140752723230734) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566565) (lf 828759099599945766) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782161559) (lf 125353251864622) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 1144031961552699438) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 124806919225400) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 1153049061915164752) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894357) (lf 119855828041818) (lf 12684894357) (lf 12684894357)) (node (lf 1026932878649892996) (lf 9371972910223507357750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 17181925596) (lf 843875) (lf 843875)) (lf 3195163))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 1035940075085283404) (lf 2751782949) (lf 2751782949)) (node (lf 14966907023) (lf 9371972930014716657754) (lf 14966907023) (lf 14966907023)) (node (lf 7584194605) (lf 990893083158052886) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 10604290094) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 125351842578476) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631447) (lf 1022425977131155478) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 108864269058118) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1144013269854748677) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486450842) (lf 8264961099116549947444) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 17181925552) (lf 140202833862815) (lf 140202833862815)) (lf 1153061709118619886)) (node (node (lf 88521357615247) (lf 1144052852273938439) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436416071) (lf 1144016568389894202) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 792723703766220812) (lf 134705812644005) (lf 134705812644005)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3539301) (lf 1253509) (lf 1253509)) (node (lf 8560118009301034123428) (lf 119857371545690) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101206729) (lf 16845865059) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 103365905481760) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 123155906617440) (lf 1812127763) (lf 1812127763)) (node (lf 134702322458773) (lf 963870381587218478) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 1022408385615937568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798361) (lf 999913478297469008) (lf 16577798361) (lf 16577798361))) (node (node (lf 50031738707987) (lf 102263507550266) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523309111) (lf 981883682330198068) (lf 8523309111) (lf 8523309111)) (node (lf 53332287299617) (lf 15235514556) (lf 53332287299617) (lf 53332287299617)) (lf 3514795)) (node (node (lf 6509830169) (lf 98966650126382) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 9371972912422530613306) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394278) (lf 1153049057351761932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 98966650617908) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124496039062568972) (lf 1035945568885194836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892971) (lf 792721505279803412) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3359091) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 837768490630152236) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308436063486623812) (lf 1022405085873045518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007251) (lf 882802294994272292) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 139646432804871) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 981896874993221678) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1022431475628900388) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040507) (lf 122060556173406) (lf 1040507) (lf 1040507))) (node (node (lf 8043618172539877081226) (lf 139647037456468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 981884780365381686) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474209) (lf 124809335406672) (lf 141302345474209) (lf 141302345474209)) (lf 3195157))) (node (node (node (lf 565253) (lf 3408215) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 963872585442574394) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 1008923971792142422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 999902481302142996) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 1144026463994478636) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 103364025933844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 120958091575334) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782210711) (lf 138547391594542) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 1144034160575987758) (lf 12416639145) (lf 12416639145)) (node (lf 53332690034775) (lf 16845865136) (lf 53332690034775) (lf 53332690034775)) (lf 141304224653501)) (node (node (lf 14832607393) (lf 1026943867054456839) (lf 14832607393) (lf 14832607393)) (node (lf 98531217821732469624815622) (lf 918836584202731578) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 5903597691702104670220) (lf 1892579) (lf 1892579)) (lf 3211553))) (node (node (node (lf 204817) (lf 3244383) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 123155906297940) (lf 7046766629) (lf 7046766629)) (node (lf 999913480043151502) (lf 9372081016405773746266) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389501005) (lf 140752253534230) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 102265185673274) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 1144052852273938476) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 1022439171270885398) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023655) (lf 122058408591454) (lf 2023655) (lf 2023655))) (node (node (lf 5973155865) (lf 837769595309211702) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 8264979113515059462196) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 1022435875017654328) (lf 17114587355) (lf 17114587355)) (lf 141304359002337)) (node (node (lf 122606352326799) (lf 100066161770540) (lf 122606352326799) (lf 122606352326799)) (node (lf 5973286981) (lf 963872582355566650) (lf 5973286981) (lf 5973286981)) (node (lf 8707908163813707907236) (lf 882802293383659532) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391789))) (node (node (node (lf 1384593) (lf 3211625) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 123155906429024) (lf 3959791659) (lf 3959791659)) (node (lf 1008921229187940496) (lf 1022408384273760268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089199) (lf 120958091526176) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 126454441500774) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1035927976698888238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 103364831240224) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985305) (lf 140751985311832) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270064576834265106) (lf 1144016568860000314) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 466977) (lf 1026919678603984948) (lf 466977) (lf 466977)) (node (lf 1585320401054597152) (lf 17181409379) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227913)) (node (node (lf 10805829777) (lf 10603888686) (lf 10805829777) (lf 10805829777)) (node (lf 6107537483) (lf 1144016568390123578) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 7674566188674247294990) (lf 62129454243941) (lf 62129454243941)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 126454441230382) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 8486466156383682871372) (lf 14698520779) (lf 14698520779)) (node (lf 13282160193960348811304) (lf 882802293517877262) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1144040759793533030) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 1022424876948422668) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792662138960) (lf 1153022670414479392) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013756563) (lf 139648581017726) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 102260219002926) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272217) (lf 1022435873407041568) (lf 15101272217) (lf 15101272217)) (node (lf 17248887001) (lf 140753059053672) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698143899) (lf 963882479503720524) (lf 14698143899) (lf 14698143899)) (node (lf 97322144410151951708749891) (lf 7527109351664846848054) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179345) (lf 124809335308356) (lf 123710025179345) (lf 123710025179345)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 100066162016310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323589) (lf 123152819290196) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 7231862348601457147924) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3539315) (lf 13624369291) (lf 13624369291)) (node (lf 1450128) (lf 1135007169977434156) (lf 1450128) (lf 1450128)) (node (lf 1761367) (lf 103363623280654) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 882808892064038948) (lf 2056419) (lf 2056419))) (node (node (lf 10256777027746147745798) (lf 112159112134702) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675685277846) (lf 123151745450030) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 103365233893414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 8560181070686570725444) (lf 2056411) (lf 2056411))) (node (node (lf 10403094669) (lf 1144031961552699397) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115943860034904068) (lf 9371909859828724056118) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746397716005191888) (lf 124809335472216) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162391))) (node (node (node (lf 122887) (lf 3211609) (lf 122887) (lf 122887)) (node (lf 127005875298467) (lf 102265185501242) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730823) (lf 9371981935014948159574) (lf 16040730823) (lf 16040730823)) (node (lf 2056363) (lf 6789122477532624715798) (lf 2056363) (lf 2056363))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 12550824099) (lf 117655261069356) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1022439171136667668) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 882806693846089784) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026205551422750854) (lf 98964972666932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 126451354222638) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 124809066709080) (lf 123710025195735) (lf 123710025195735)) (lf 9335178535360133824700)) (node (node (lf 846764701211852940) (lf 1144039658738401380) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14430036163) (lf 8486421110491804434490) (lf 14430036163) (lf 14430036163)) (node (lf 59930162274341) (lf 6051198665889813790732) (lf 59930162274341) (lf 59930162274341)) (lf 3178789))) (node (node (node (lf 598057) (lf 3490145) (lf 598057) (lf 598057)) (node (lf 15637749927) (lf 981902377114878038) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1135030259722092640) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 936845489851727898) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 10604290132) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1008905279020367918) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 124807187480602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 120959433834564) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780629) (lf 1035927978779656246) (lf 10805780629) (lf 10805780629)) (node (lf 483383) (lf 9371864822732938641460) (lf 483383) (lf 483383)) (node (lf 140202699579551) (lf 124807724630084) (lf 140202699579551) (lf 140202699579551)) (lf 3187075)) (node (node (lf 720663361889681550) (lf 119857371365420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490512069) (lf 981886980865081402) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 846777894411108364) (lf 57731273252903) (lf 57731273252903)) (lf 3359023)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 87650737709102135901454371) (lf 819754098831573044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663115) (lf 1008918474234003532) (lf 1663115) (lf 1663115)) (node (lf 15638257833) (lf 140749300678670) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 1351104630041640972) (lf 100059182383148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 124809334849548) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 120958896832544) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 98964972404780) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772698647) (lf 1026922976333217838) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 140752723378208) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153056760913527000) (lf 120959433932868) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14698111115) (lf 117656670355540) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 9371783759039157452854) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1022431477910601798) (lf 123710025113761) (lf 123710025113761)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 1026920781202620470) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629957) (lf 139646433362004) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 103365905383444) (lf 1958125) (lf 1958125))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 981886979388424236) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 124809334865934) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 990910676283883556) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 119855693643822) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 1035945568885194798) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1022435873809694758) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 1153035867104346182) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328845) (lf 1026940570734198874) (lf 14832328845) (lf 14832328845)) (node (lf 8412634141899923931268) (lf 1008906379606097974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 124809469722718) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 1035927981128999046) (lf 963882481047224396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16040730767) (lf 1008926170815397978) (lf 16040730767) (lf 16040730767)) (node (lf 7584194661) (lf 103365905399830) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 10603560965) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 1144034160575987756) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 124806382141462) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 1044936280431722552) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1026919680147488820) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1144052852273938478) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162911) (lf 17181311075) (lf 123710025162911) (lf 123710025162911)) (lf 141304358953183)) (node (node (lf 990895282450497676) (lf 139646903238768) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8486466154191170060422) (lf 1026922976333430842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 792721504742932492) (lf 130307766132933) (lf 130307766132933)) (lf 3309861))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 12416589993) (lf 1144031963700510806) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078722576) (lf 9372081021903331885156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523751535) (lf 1153043560733065242) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 119857371717722) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 837769590141796398) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1022439171539320858) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001705) (lf 140750777352262) (lf 17249001705) (lf 17249001705))) (node (node (lf 14563942553) (lf 1144014369366392839) (lf 14563942553) (lf 14563942553)) (node (lf 1040439) (lf 8412679166894570913844) (lf 1040439) (lf 1040439)) (node (lf 53332690018385) (lf 118759873077336) (lf 53332690018385) (lf 53332690018385)) (lf 3293443)) (node (node (lf 999887088878010510) (lf 10604118060) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027399365) (lf 1008908578629353530) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 990899679556829196) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 981883685417205812) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 1144026463994773580) (lf 59928820162629) (lf 59928820162629)) (node (lf 909421) (lf 5903633724897170210836) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264859242508) (lf 125351036829740) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48933972369429) (lf 140754333827084) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 1153043561135718432) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 123154228576300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 1144016568389681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 103365099675684) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153056760108089528) (lf 999913479102775376) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 102815008776331) (lf 126452897726548) (lf 102815008776331) (lf 102815008776331)) (node (lf 46734412128323) (lf 918834387058524214) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961569) (lf 1044959921408114758) (lf 123709890961569) (lf 123709890961569)) (lf 3293455))) (node (node (node (lf 106501) (lf 3473749) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 1144014371514466358) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 981902374027870294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 7969822183543728963604) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405347) (lf 1144016568389681196) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 1022405086275698708) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 103365905530918) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 126452897726510) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511025036863824265240) (lf 1008926169741606958) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 12617908323) (lf 16980353229) (lf 16980353229)) (node (lf 208915598835820) (lf 999920078051590232) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14832378005) (lf 1144034161046044762) (lf 14832378005) (lf 14832378005)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1044959923018727518) (lf 811075) (lf 811075)) (lf 3244315))) (node (node (node (lf 139271) (lf 3473755) (lf 139271) (lf 139271)) (node (lf 3825541159) (lf 1144026466142371916) (lf 3825541159) (lf 3825541159)) (node (lf 16040648847) (lf 9371981937213971415130) (lf 16040648847) (lf 16040648847)) (node (lf 8389501029) (lf 120958896750614) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 10604306478) (lf 5436088337) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 1144039658134208556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 1022431474689376278) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 114361827197008) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 1144013270325116980) (lf 5972893717) (lf 5972893717)) (node (lf 1126003273486385306) (lf 819754095744565300) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14967070935) (lf 103366441852984) (lf 14967070935) (lf 14967070935)) (lf 1153061709118619870)) (node (node (lf 122606352326811) (lf 1144052852877934716) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286983) (lf 8043744288718243676218) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 846766899294666764) (lf 128108474179749) (lf 128108474179749)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 1144034162723766362) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 1022398488668962828) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 882802294725836832) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422773267) (lf 125354929856612) (lf 3422773267) (lf 3422773267)) (node (lf 6936804533563976614036) (lf 981884780365135918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438565912) (lf 96767761473568) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577798329) (lf 140751448440912) (lf 16577798329) (lf 16577798329))) (node (node (lf 50031738707979) (lf 1008908580172857402) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523309103) (lf 9371927873127721943092) (lf 8523309103) (lf 8523309103)) (node (lf 1585320401457315920) (lf 122058407960670) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3383707)) (node (node (lf 6509830161) (lf 100066161770542) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 1035930176393625658) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 792714907807285262) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 1135006072748081204) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 117655261069396) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3391859) (lf 10403045515) (lf 10403045515)) (node (lf 11142328842320922066958) (lf 98963563118636) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544182333624451366932) (lf 1022407284896333838) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007219) (lf 120958091558948) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 98964972404782) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 1135019264605519918) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 124809335046180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 17181671612) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 1008923973335646294) (lf 10805797013) (lf 10805797013)) (node (lf 55531042086981) (lf 100063075008566) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 1022439175163199568) (lf 141302345441489) (lf 141302345441489)) (lf 3227925))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 981886983952089146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 9371954913417183887446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 990899680093700116) (lf 1958059) (lf 1958059))) (node (node (lf 1215997189231337478) (lf 3359103) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12148170899) (lf 117653516222508) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 124807187431444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 1044931881714122790) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 139646903238702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 123152819290158) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 124807724531780) (lf 69825498701915) (lf 69825498701915)) (lf 141304224522429)) (node (node (lf 12684796045) (lf 1026943869403299936) (lf 12684796045) (lf 12684796045)) (node (lf 12027736550504451858438) (lf 7896125300132025040954) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859779) (lf 792711609138135052) (lf 1859779) (lf 1859779)) (lf 3244321))) (node (node (node (lf 335889) (lf 3318163) (lf 335889) (lf 335889)) (node (lf 7046897705) (lf 125354929586260) (lf 7046897705) (lf 7046897705)) (node (lf 1071971074081079438) (lf 1026943867859796064) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8389500973) (lf 792721505682456602) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 102265185689658) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 819754091852234798) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 127555966730344) (lf 2023639) (lf 2023639))) (node (node (lf 10268893333) (lf 918834388467810358) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 8486340042399976734772) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070879) (lf 124809335210040) (lf 14967070879) (lf 14967070879)) (lf 17249067233)) (node (node (lf 87421577519247) (lf 102265185058860) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 9003056068993060733092) (lf 936845488912203788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440941))) (node (node (node (lf 1646737) (lf 3260777) (lf 1646737) (lf 1646737)) (node (lf 3020251147) (lf 1135030262003892320) (lf 3020251147) (lf 3020251147)) (node (lf 1728595) (lf 124806382059532) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 999895885037682720) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 10604290160) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 100063074762798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 124807187529760) (lf 15101272279) (lf 15101272279)) (node (lf 17248985273) (lf 122060556075102) (lf 17248985273) (lf 17248985273))) (node (node (lf 1270064576834265098) (lf 1144016568389681159) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 21475295264) (lf 9371972909123995729972) (lf 21475295264) (lf 21475295264)) (node (lf 123710025212121) (lf 17181728956) (lf 123710025212121) (lf 123710025212121)) (lf 3260681)) (node (node (lf 15100813471) (lf 117658348077102) (lf 15100813471) (lf 15100813471)) (node (lf 6107521091) (lf 9372080998813587701818) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243881) (lf 990879888481452046) (lf 62129454243881) (lf 62129454243881)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3490115) (lf 90119) (lf 90119)) (node (lf 2617548835) (lf 10604118062) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 963882477960216652) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 891809492772634638) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1138699) (lf 3441003) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 138549069316208) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 1022425976460066828) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792527921232) (lf 882808891795603488) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14161240211) (lf 139648580960263) (lf 14161240211) (lf 14161240211)) (node (lf 3825655847) (lf 963872580610506798) (lf 3825655847) (lf 3825655847)) (node (lf 1008925627905540248) (lf 124809335013408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248886969) (lf 140750106329144) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627475) (lf 1008918475777507404) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 837769591886659638) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 1044959921273897028) (lf 141302345490649) (lf 141302345490649)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 963870386419318838) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 1144037459110920276) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 990882087907393556) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879645328) (lf 1144014369366392876) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721043) (lf 1022425976594284558) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056403) (lf 120958896865316) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 8926167086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 125351037141038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890977997) (lf 1022424878693253158) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056379) (lf 8560226106682844512324) (lf 2056379) (lf 2056379))) (node (node (lf 12684845205) (lf 1144031961552699399) (lf 12684845205) (lf 12684845205)) (node (lf 125907840311491) (lf 8265123229802647207990) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 1022439175700070488) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211543))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 819747502366670982) (lf 1135009371282964538) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14027382927) (lf 1144031961552912470) (lf 14027382927) (lf 14027382927)) (node (lf 1663147) (lf 7305631311597431685142) (lf 1663147) (lf 1663147))) (node (node (lf 711647915559436422) (lf 3506559) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824083) (lf 1144031961552699436) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 140752723279892) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 936849889374634040) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 3959840795) (lf 1144040757645852718) (lf 3959840795) (lf 3959840795)) (node (lf 15101321435) (lf 14765391971) (lf 15101321435) (lf 15101321435)) (lf 2089087)) (node (node (lf 990879889287708812) (lf 1135033558995271782) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503777987) (lf 918836586081779770) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 7231790286609372577804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195173))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1008923974879150166) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 1144037459111051360) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554371768524) (lf 972874286870757402) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14027071633) (lf 10604306516) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 98963563118638) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1022431474957811738) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1044942877501489220) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 1035927978913873974) (lf 12416393365) (lf 12416393365)) (node (lf 483375) (lf 981883680853753908) (lf 483375) (lf 483375)) (node (lf 17114587295) (lf 108864268427334) (lf 17114587295) (lf 17114587295)) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 123155906297900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 9371927876426256826426) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 1153022669072302092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 837768497341087796) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 9371954907919625748556) (lf 14698504387) (lf 14698504387)) (node (lf 15638241481) (lf 882808890587643918) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 1351139264859291684) (lf 102258474074156) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14698569923) (lf 1022439170599796748) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 999902482107449376) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 8926167084) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 1035930175722176558) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844703002650) (lf 1022408385884373028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153056760913526968) (lf 999906882033008708) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14698373275) (lf 117656804573268) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 918834385179476022) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 1022435875957178438) (lf 141302345490593) (lf 141302345490593)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1035927980457377846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 1144052852273938516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 972874286468104212) (lf 1941731) (lf 1941731))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 1008908577555300396) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 1022439170734014478) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056518695862450) (lf 1044956070835716132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 100615985504407) (lf 119852807602183) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 117655261069358) (lf 3825655861) (lf 3825655861)) (node (lf 139103322218701) (lf 1044959919260631078) (lf 139103322218701) (lf 139103322218701)) (node (lf 208915598884980) (lf 140752253927494) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14832607387) (lf 1026940570868416602) (lf 14832607387) (lf 14832607387)) (node (lf 1026930679425286276) (lf 9371954895824997842998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746396616225063072) (lf 127558584336488) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 1008918477321011276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624729743) (lf 9371954915616207143002) (lf 13624729743) (lf 13624729743)) (node (lf 8389533805) (lf 120958091444246) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 10604290092) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 123152819290156) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 103364160151574) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 140749837828152) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1035926879402246196) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 7527091336166825705524) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603743) (lf 17181728944) (lf 17114603743) (lf 17114603743)) (lf 141304358887647)) (node (node (lf 990895282853150860) (lf 139647037456496) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1646665) (lf 1035930175722389562) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 7674566187574735667212) (lf 130307766132901) (lf 130307766132901)) (lf 3162407))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 15637815465) (lf 1008926173902405722) (lf 15637815465) (lf 15637815465)) (node (lf 15101206733) (lf 1144040757645934694) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 792723705108398112) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 119857371734106) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 918834384642424878) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 140752723329050) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001689) (lf 972891880533196880) (lf 17249001689) (lf 17249001689))) (node (node (lf 14564139161) (lf 1144014369970962486) (lf 14564139161) (lf 14564139161)) (node (lf 1040431) (lf 9371909858729212428340) (lf 1040431) (lf 1040431)) (node (lf 53332690018337) (lf 124809066807384) (lf 53332690018337) (lf 53332690018337)) (lf 3326211)) (node (node (lf 999886538786652302) (lf 138549069316140) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 140752253452300) (lf 135805189808295) (lf 135805189808295)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1008905283181477940) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 9372081008709192351820) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 6789077440436839301140) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 138546786975788) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 1022398488803180558) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 828759099465728036) (lf 2056437) (lf 2056437))) (node (node (lf 10182981059645284720644) (lf 139646432804869) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 112155823800366) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 124807187562532) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153055660596461752) (lf 120960776110168) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 120407194820747) (lf 9060614228) (lf 120407194820747) (lf 120407194820747)) (node (lf 55531042021443) (lf 9371864823832450269238) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345474257) (lf 140752723689542) (lf 141302345474257) (lf 141302345474257)) (lf 3326223))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 918836589168787514) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 9371927891819419615318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1153022669609173012) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1008918473160097836) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907479) (lf 1022408384810631188) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389566517) (lf 882802295128490022) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 8926396462) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 119854284357678) (lf 101717107974297) (lf 101717107974297)) (node (lf 1135030266232520908) (lf 15235252400) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719037) (lf 140752254074968) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894349) (lf 1144034161180262490) (lf 12684894349) (lf 12684894349)) (node (lf 12027664485213765386246) (lf 1144014369366868022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 811043) (lf 140752723886174) (lf 811043) (lf 811043)) (lf 3277083))) (node (node (node (lf 204807) (lf 3490139) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 117658348077140) (lf 7046766631) (lf 7046766631)) (node (lf 16040845455) (lf 1135026961187209306) (lf 16040845455) (lf 16040845455)) (node (lf 7315693645) (lf 990900779739562006) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 98966650789940) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 1144040757645852716) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804653068487) (lf 1022435872735952918) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 118759873708120) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 1144013269854748679) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 9371765743541136310324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 124807187726392) (lf 140202699612375) (lf 140202699612375)) (lf 1148555360443678942)) (node (node (lf 88521357582479) (lf 10603577388) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 8412679170193105797178) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 828759097855115276) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326247))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 1026943870946803808) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 1022405085738827788) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 936845490254381088) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 125354929586183) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1008906378532012078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 124806382223392) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577667257) (lf 120960776011864) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270046982567772170) (lf 102263507779642) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523276335) (lf 1008905280094470196) (lf 8523276335) (lf 8523276335)) (node (lf 1585320401457315872) (lf 127555966140515) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178761)) (node (node (lf 1297089471455625232) (lf 102265185058862) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 9298194943326812946490) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 792716007318929422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1144013272002838580) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 1144031961552699476) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007727) (lf 7674566191972782178324) (lf 1007727) (lf 1007727))) (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 11879645328) (lf 1144013269854748716) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486623764) (lf 1022408384407977998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 1044931881579905060) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 100064484048942) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1144026463994478638) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1044959919126413348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 140752388063326) (lf 1007675) (lf 1007675))) (node (node (lf 10805797005) (lf 1026938371710943318) (lf 10805797005) (lf 10805797005)) (node (lf 97926090784102505085681668) (lf 1144014369366638646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1044959922079203408) (lf 123709622460577) (lf 123709622460577)) (lf 3277077))) (node (node (node (lf 1220741) (lf 3473751) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 1008908581716361274) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989003) (lf 8486529212276024311894) (lf 14966989003) (lf 14966989003)) (node (lf 1859787) (lf 990906277163565076) (lf 1859787) (lf 1859787))) (node (node (lf 1215997189164187654) (lf 3383707) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12550856883) (lf 139646433132588) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 1022431474555158548) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 140749300875302) (lf 2072821) (lf 2072821))) (node (node (lf 7895918115861830975622) (lf 139647037456430) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1144037459110920238) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 124807858749510) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228)) (node (node (lf 14832279693) (lf 1144037459110920199) (lf 14832279693) (lf 14832279693)) (node (lf 12027736550504384708614) (lf 8043699252721969889338) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859747) (lf 7674485122781442850828) (lf 1859747) (lf 1859747)) (lf 3277089))) (node (node (node (lf 598033) (lf 3375457) (lf 598033) (lf 598033)) (node (lf 11342766245) (lf 10604118100) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065159822) (lf 9371972933313251541088) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315497005) (lf 828759098794639386) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 112160790323276) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 837768490630152238) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1022405086678351898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023607) (lf 17181409456) (lf 2023607) (lf 2023607))) (node (node (lf 10805780631) (lf 100064484294710) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 837768494254080052) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612319) (lf 1044959920468590648) (lf 140202699612319) (lf 140202699612319)) (lf 17249050849)) (node (node (lf 122606218076311) (lf 112160789856300) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 972874285931233292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457325))) (node (node (node (lf 1384601) (lf 3309929) (lf 1384601) (lf 1384601)) (node (lf 3154468899) (lf 1144037461258649696) (lf 3154468899) (lf 3154468899)) (node (lf 5839167571) (lf 1022418279878557708) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 1044931881311469600) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 10604306544) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1135007169977434158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 1022424878290599968) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 127558114213992) (lf 16443580633) (lf 16443580633))) (node (node (lf 10671579283) (lf 1144016568994218042) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 9371981916323250487348) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1022425980218163268) (lf 123710025212113) (lf 123710025212113)) (lf 3293449)) (node (node (lf 123705863954577) (lf 119857371365422) (lf 123705863954577) (lf 123705863954577)) (node (lf 6107521035) (lf 1026932871938080844) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227529) (lf 792723703900438542) (lf 62129454227529) (lf 62129454227529)) (lf 3277119))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 138549069316142) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 9371909871923351961676) (lf 1663171) (lf 1663171)) (node (lf 15638257893) (lf 936845489046421518) (lf 15638257893) (lf 15638257893))) (node (node (lf 1006739467) (lf 3457387) (lf 1006739467) (lf 1006739467)) (node (lf 102266058326154) (lf 139648580960368) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 936852087324147744) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 139648581034110) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655831) (lf 981886979388424238) (lf 3825655831) (lf 3825655831)) (node (lf 1794139) (lf 1022439171941974048) (lf 1794139) (lf 1794139)) (node (lf 17248755897) (lf 990906279579484216) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698111123) (lf 1144026464464650316) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 7896044233139708969014) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 140752723673156) (lf 123710025179297) (lf 123710025179297)) (lf 3260685))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 981884784928833590) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306960662733) (lf 1144039658134208596) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 792724803814735892) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 11879645328) (lf 102260219002924) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721031) (lf 1022431474152505358) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 140750106165284) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238889312262) (lf 117656670355502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107986675685179542) (lf 7516880942) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 1022425978204897318) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 1153049061109858372) (lf 2072701) (lf 2072701))) (node (node (lf 14832328853) (lf 1144031962157006934) (lf 14832328853) (lf 14832328853)) (node (lf 125907840344261) (lf 981884781841825846) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 1044959922616074328) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227927))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 1144016570537721914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040845521) (lf 9372081014206750490710) (lf 16040845521) (lf 16040845521)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 10604290055) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 1008926169741606956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 1022405086409916438) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 972878686393663544) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 3959775259) (lf 138546787516462) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195679) (lf 15235514544) (lf 123710025195679) (lf 123710025195679)) (lf 8523735135)) (node (node (lf 990895282853200020) (lf 1144040758250029158) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 127008023044291) (lf 9371864826031473524794) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 7674512144379207122956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 12416524453) (lf 1026938373388664918) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 9371981942711529554020) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 140749300776986) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 117658348462166) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 1135006070465789998) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1022435873004388378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 140750643134532) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 1135007170581987382) (lf 14563877013) (lf 14563877013)) (node (lf 1040443) (lf 1026919677798547508) (lf 1040443) (lf 1040443)) (node (lf 9371954918371161194654) (lf 114361826566224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227907)) (node (node (lf 999887088878043286) (lf 125354929586220) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14564270279) (lf 8412724206189379584058) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 882808890453426188) (lf 135805324288199) (lf 135805324288199)) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 98966650388532) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 9371972922318135263308) (lf 14698504331) (lf 14698504331)) (node (lf 15638241449) (lf 140750105985038) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885902347) (lf 3441009) (lf 2885902347) (lf 2885902347)) (node (lf 1351139264859291660) (lf 117653515911212) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14698569875) (lf 1044959917515800588) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 140750106132512) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 117656670355500) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691405335) (lf 102262098051118) (lf 3691405335) (lf 3691405335)) (node (lf 12765696389844702937114) (lf 124806382256164) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153056760913395896) (lf 972891881338503248) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 102815008776339) (lf 123154362794068) (lf 102815008776339) (lf 102815008776339)) (node (lf 8338874188302428700867) (lf 7896125297933001785398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 124809335324742) (lf 123709890961617) (lf 123709890961617)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 100066162245686) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 8265123247394833252438) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 120958091427860) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187619) (lf 1026922976333217836) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1044959917650018318) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 140752253648932) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 123154228576302) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 1135024762163740718) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 140752723427366) (lf 15101305037) (lf 15101305037)) (node (lf 208915598884972) (lf 1153049061244076102) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805747853) (lf 1035947770123173978) (lf 10805747853) (lf 10805747853)) (node (lf 1026932878448541828) (lf 8486529194683838267446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 17181728988) (lf 827491) (lf 827491)) (lf 3162395))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 1026932875830526028) (lf 1384489) (lf 1384489)) (node (lf 16040845511) (lf 1026940569324912730) (lf 16040845511) (lf 16040845511)) (node (lf 7584194637) (lf 140749300744214) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 10603560967) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 1144037459110920236) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 124807187447830) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 107764757430340) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 98963563118599) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450858) (lf 819754093865517108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101321375) (lf 17181311099) (lf 15101321375) (lf 15101321375)) (lf 9445881521099734106334)) (node (node (lf 88521357615255) (lf 1144052852743716988) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528773) (lf 102262098264122) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 990879888347234316) (lf 134705812644037) (lf 134705812644037)) (lf 3211559))) (node (node (node (lf 1187973) (lf 3506533) (lf 1187973) (lf 1187973)) (node (lf 15637881001) (lf 1026940572411920474) (lf 15637881001) (lf 15637881001)) (node (lf 14027432081) (lf 1144052852273938544) (lf 14027432081) (lf 14027432081)) (node (lf 8523735143) (lf 828759099197292576) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 123155906601056) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 100061195714606) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 1022407286104293408) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001657) (lf 120960239140944) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269787) (lf 918836587491065914) (lf 1269787) (lf 1269787)) (node (lf 3959873583) (lf 8265123228703135580212) (lf 3959873583) (lf 3959873583)) (node (lf 53332689952801) (lf 14765490275) (lf 53332689952801) (lf 53332689952801)) (lf 3416479)) (node (node (lf 1318945) (lf 139648580960300) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 1026922977138868282) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 1153043559793541132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1026919681690992692) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1026938369496236116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 792718206744870932) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 139646432821292) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 1022399588314824718) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007267) (lf 103365905514532) (lf 2007267) (lf 2007267))) (node (node (lf 10268876947) (lf 139646903238700) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 963882476215304238) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1022425978070679588) (lf 121510733439131) (lf 121510733439131)) (node (lf 1024123) (lf 999917877149286488) (lf 1024123) (lf 1024123))) (node (node (lf 120409073901723) (lf 139646903238740) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 963870381587464246) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1022435876628267088) (lf 123709890896033) (lf 123709890896033)) (lf 3178773))) (node (node (node (lf 303109) (lf 3539285) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 102265185271866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132620) (lf 8412724221582542372950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 120958896734228) (lf 2056431) (lf 2056431))) (node (node (lf 1215980696489771014) (lf 3506557) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550840499) (lf 112157702848556) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 124806382125076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 936845490657034278) (lf 7852564565) (lf 7852564565))) (node (node (lf 118209782145171) (lf 9060614190) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1135026961187029038) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 12617908347) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 140752388325470) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832377997) (lf 1026943869269082208) (lf 14832377997) (lf 14832377997)) (node (lf 12027736542807803314182) (lf 9372080996614564446262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876195) (lf 140753059471464) (lf 1876195) (lf 1876195)) (lf 3178785))) (node (node (node (lf 204805) (lf 3162463) (lf 204805) (lf 204805)) (node (lf 3825541157) (lf 119857371365460) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159878) (lf 1144034160576168026) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315693613) (lf 990906277297782806) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 100066162434102) (lf 10805715087) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 139646433361964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976533143) (lf 124809334931478) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 14765490352) (lf 2089207) (lf 2089207))) (node (node (lf 5972959257) (lf 837769595174993974) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 7527109350565335220276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099679) (lf 1022431476971077688) (lf 122610245099679) (lf 122610245099679)) (lf 17249067261)) (node (node (lf 122606352326807) (lf 98966650126380) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416069) (lf 8486466146488078221370) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 103365905317900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405))) (node (node (node (lf 1253521) (lf 3178857) (lf 1253521) (lf 1253521)) (node (lf 3020251171) (lf 1035951070201561184) (lf 3020251171) (lf 3020251171)) (node (lf 123709085556881) (lf 1022407284762116108) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958119) (lf 972874287273410592) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 126454441230343) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1026920777309929518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 1022418281220735008) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985321) (lf 999917876343980120) (lf 17248985321) (lf 17248985321))) (node (node (lf 1270064574753816586) (lf 1144016568389681157) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1432213954629124142) (lf 9371954894725486215220) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 1585320401457250336) (lf 127558584074344) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211529)) (node (node (lf 10805829785) (lf 112160789856302) (lf 10805829785) (lf 10805829785)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 792721504877150222) (lf 1908841) (lf 1908841)) (lf 3326265)))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 837769596852715574) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 119854284357716) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 7969714097152671875092) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3473779) (lf 13624270987) (lf 13624270987)) (node (lf 1450152) (lf 100061195714604) (lf 1450152) (lf 1450152)) (node (lf 12544308434414017740820) (lf 124806382075918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 140749300858916) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 102263507337262) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 117653516222510) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 140752723410980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 140753059151976) (lf 2072827) (lf 2072827))) (node (node (lf 12684894363) (lf 1026938371845161046) (lf 12684894363) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 8265105215404137693238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 140752723771472) (lf 141302345441441) (lf 141302345441441)) (lf 3293461))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 1026922980225876026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415695) (lf 1026938370301657174) (lf 14027415695) (lf 14027415695)) (node (lf 1859755) (lf 140752253517844) (lf 1859755) (lf 1859755))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 12282388643) (lf 981902372551442476) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 1022435872601735188) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 1044938478783889446) (lf 2007269) (lf 2007269))) (node (node (lf 7896026202252887867526) (lf 819754097153851444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1135032458745249838) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 124808529838160) (lf 69825364451415) (lf 69825364451415)) (lf 9445872513900345131196)) (node (node (lf 14832607381) (lf 1144037459715145824) (lf 14832607381) (lf 14832607381)) (node (lf 13490512067) (lf 8265060181606887161914) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 7969633027961332547596) (lf 1876069) (lf 1876069)) (lf 3326241))) (node (node (node (lf 335897) (lf 3408225) (lf 335897) (lf 335897)) (node (lf 11879653543) (lf 138549069316180) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065127054) (lf 1035951067114553440) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484325) (lf 103365905432602) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 112160789856263) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 98961684070446) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 124806382174234) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 891820490170613828) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1008906381015384118) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 9371783757939645825076) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 140752723574840) (lf 17114587351) (lf 17114587351)) (lf 141304291885280)) (node (node (lf 122606218076303) (lf 10603888684) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047094345) (lf 8412697184591615311930) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 120958091362316) (lf 1892455) (lf 1892455)) (lf 3506477))) (node (node (node (lf 1646745) (lf 3342697) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 125354929684580) (lf 3959808043) (lf 3959808043)) (node (lf 6107603027) (lf 103363489062924) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171752) (lf 140749300826144) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 138549069389948) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1144014369366392878) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 17181671600) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671579275) (lf 112159112200268) (lf 10671579275) (lf 10671579275)) (node (lf 4765294659) (lf 1144013269855240244) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490653) (lf 1022431477776384068) (lf 141302345490653) (lf 141302345490653)) (lf 3326217)) (node (node (lf 15100813457) (lf 123155906297902) (lf 15100813457) (lf 15100813457)) (node (lf 1679563) (lf 112157702914124) (lf 1679563) (lf 1679563)) (node (lf 62129454227497) (lf 828759097989333006) (lf 62129454227497) (lf 62129454227497)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4a1aac72506a93d4638b8f508bb316dc2ec45dd8b6e17723a1c71f0e851cfe38f873e8e7b1c7c39e505d8e2e41b27e4c03f20b93d1e0278fc88ec301047a3409f8ec2004a04ec0c5013a027c323507d80ca043c3cc8776a0f70f2c2dd838b0d5941e63568107014941de31f828505061ab483ac489091600ba052c63f014940c60a980392061029631e80a51f7d41ce7598ec10616392a838c6970d3a1c2a837c657043e0a327e9c2bd1fa541b638d871918b141ae02884dea0bf0cec82f5069867604c419245d58d7e3d642ea471582624182389c7130d261c52833c40b01860292819c501206541960b0815f0e1d418e0b68340a0c313fc26f505f8672020a82ec06b003e08b282dc04d009e0ca282cc6dd067604b419147f98e2e1fe2398c6b10ca61c5c39850578d62194c395c7170e5541563f587dd91261f726aaccbb1a2a0b3c6aa505386b2414601e803f0d823da2827c7af02e91cb638b872ca09b120429f850ca0970db41b3891e9eeb14fc3a447f99eea1fe2818c4952061412625f86aca08b087c8225047858e1ab281fc6c1207d21b643688930fd5411635c85af0cae09d42e3828d208721ac45387daa08315242d5503f807a00fc15a833705f140f61288d2ca05340a4032484d909a22f442e85729f4f3e9c20b503b857a0c826d0c06f00e60a726c4c89310d9324e6d08d89082a324a3b1c0430ec51de6452877900c91efe41681f50ffe1efa81cc86b114e22ca81bc15f0105407e80f84f6a06b21043d1c8a90f4540ce2818082913722c444d86908ef71dec032501d83ea40743d35031a05a0444817c8430f3322ac3cc502d87b213e2815c065015a40a680c8776a04f03b40914f9982c204ea3c1cf990f0540961b3901aa0471ae444ec8a7113a1a42422c8a5108940863db878b91521e2a80fc845203b22943dd501b86ca2d2a80cc8ab0f05405e09c8324a02b05ac0718082a0270fc4385501181ca020a807c78311561e92618c53b186140361c88498935b26b44d58082936f26dc4dd80828ef71dec08888890f393e7e27c80651f3e211a805c26b05391f1e45287c6938727044e18082a013036c04150078a9e16aa802c16d01051ca67a486b30c2e1ca2801c7210dbe19d43a8500181c608027f4cfe90ea120ee453883a9fff039c0414875912621d27fec85f0ae93fee24085390a153fe6365866f0e913fde2fc867e9feb0ffc2184ff387de020a7f8c7251e7e0d547a082c3058a3f1a7f7c1f502ea1edc3d7c8a90f5d3fb67cf80649e7f1c943228283050a3cfa3fac85b0fe93fae24084b89fd31a841a74fe78cd61d22443c8870c513f96370874e9f8b1c9435582c3058a3f1429148af8e4a22bc28e4fe38e4a149c0c6851f0a3a1914457c6ab06ad1dbe3b788ae9fc30af47d748bb8e360fe432c88ba9fbf06047eb4f5f917a2132431c7251ebd1dc63b888629fbb03f40a14fdb8cd61b3c3a44fd98e4a0af41a74fd78e4a0af41a84fd58e4a1d52151c0c105390a7e1518079053d3f4e3748139065113963eb828e89bf139434f84de9fa3102c203802e8bcb16c42f24fcf8b7219dc1e486e50be93f3632c87338d661cca7a5c26304ba175a440cf4b0e911dce3b988810c513f2e2a585aa9f9316e42de824690ab1dc442a4fb38e4a3eca427c8b1109d3f1e2078fc5881a00ba200c405080200ba7e1c7491edb3db44274fc181460e34082802e9f7f16ec2de802e9047224c4114fbd831e064c0174fbb8cfe3ee645788b111191d8e3b1878b016d3ede7a2888a8fc71f8c45e888a9f6b0fe438c88ba9f670d743a148bb917e1dbc42788bb0ee622b439486890a153ec62db86c30cbe175a7d7c6e902720c8a7d1cfa31175220e44186289f5b118c3404fab81be0a927d4c62910a6224c44347498e321d227d3c84d117a207a7d2c84d1f4722f445647e591261f927d0c0f50239091602782449f3f22243bd42fd807e0974106822c85e70bcc34d82fc9f3b013c12f82449f371e647ccc8ab0f7105ee243851c82f305ec00481789f2f03ec07c86ac9f2b0adc1a74f9382761ba409e4f91856a0c8a262c4bd098a1ab27c7c03d02ca020a26ac5eb07d213527c6c20d045608a47c5c6c705ed3e26106822a9f0f1b0417b4f8582da0fd47bf4f838cee3e061ff864689ab013c26a4f7f809e098404144d5849200b41e544cf89aa133c3564f7d80a20fa40414f7b86823de636082fa8f8b22ac3e24f7782d20802000c00b000a000403283b50eea204e454881288eb11d40414f758ee61cc645687309ee71c7c32f86c30e7d3dc61f98082832b01dc2824191832206540174f6f917a1fe27abcf570ae53db63b788be9e7b3cf42914f6b878600ba7a7c5af0d72195c7a74f69856e0bea7b3c84d08fe0e6c3b9882f09313d9629581830e3e156c204851e9ec713ac2b94f618b6e17527afc35106a61a6c31987429ebb1e9c452878e9eb71ba43564b4398da0db45a14f5987da1c2a7abcf4510b93d5639184870aa6102428d4f538e46121c2a984090a453d4635a865b0e553d3e10f85c89e9b1c64426884f0ee61dbc45688bf0e52184c3a448278f1622a44134f4b8c5222fc441c8b111053d2638d847f0a153d1e1c283e30d7e0eb27a2c8bd11753d0e32d872e9e83148435583549e7f148479ec48d091e00ba79dc6e30ea93ce603b807d054d) (ReplayFast.packedGroup 6 0x31046188c36a29f036414e514d88fa12728a5c15d0281452633b82430be9451e08791458f321e928a1c7e905a94506362835b056e1cfc3198354a27f0aac87a513d857a0c8a89dc2591fd944e63599092a26f195488751358f0e1e72899c3f9083144c681a84f4a25f1af4385512da0ee0d3a88bc6dd222d44ae32c872ea25303f409e5127866e4472892c63b06ad448e15e86aca17f13a485f51178d82445a890c3910bb9447e33b86e5079217ba2e3c21f0d72171a88ec2b51f0d446e37b85eea1cb1acc3964893a1ca224c39f51198d7a1c3a88bc3370e1d445615a833705e9444e36386ac95a3087c1694ab78cb22ada329c6530cb62b42888c47f0a19443e1cd85c8a21b0d647ca510b86b243ca884c2b720ee3e52883c34b0d59441683b8354a19719dc86551038cc244063638f60a17b1afc85e46238c46142a87fc093005d43f636c85f4a1f70aac35a90f4a1f3056c09d50f7856e0d5255bc65b156d43d62d886d3113943ce15b8350a1e3050c7ee80ff06a143be3be88aca1db1de43c750eb890211fc60d50e982c20502348c7ed0d21439e2fb85d6912718ac3198892a1cb1a4c34d87510c760d3a871c3c5005d438603b8478a1bf0adc17b50dd82ba04ea86dc6610759436635990271f4a22827f8c18d1fe1435e23e8498a1ab100c2948520a1a70adc35650d18e4e1d7a867c5330e8543361ae88629e9b11fc7a650bd8db242f2865c3c908ad43261c483a8a18f1b7c33a874ea18b1cac7d18748a1831aec44e4f4d8d661ca47a6850b117e4302861cf450a16430630f8748a17f17dc38550bd8c0e42de2f785f30c563d2c85b8244a177084411450b9906a22da85bc20d0bad42d632a84eb0d6e11f4843c39b0932105c41fc82310651f0641f87c08a5b14b484350b38cea1b7c1f383f50bdd42c6298873ca15f098c12250ad909e142a2d1c5310b4542ae3608340a1530e743ff8064a14f197c361873ca14b027422d45d58c1a17521d3c661074e3d82845c65f2115428e1cd88aaa143026c062509f88e616aa84ec6bd1f69426e13786109ffb13ac3948ffca1330d641aa509784d60d0284ac6110e15229e32a88a6915722ac45050938cb61caa394c84f0ede1ca2848c39b09d611f435b8498a11f1d943c6508d8f461db2845c6c31ec142262988740a10f198c39e50858c621cf2841c6d70e9d42062748712a0ff0fe443d50698b8a413624c883510dd409e32c872a9ff719647c68fe99f4a1caa7f2c6791fc93ed633185330e793e362408f4387f2142a7a0c6790a9a1d3a79ec265046122f635e870c916309b430848ab893220c442848a981fa04ea453c39b0b89229636b875288b318e422c48a3870a0f2a450c3f91e910276025809c8e531c5c394489f8e463cf244cc03f1f1917562db85d491271c847f448918c9a3ed2444c7251e81221e36d9068910b0114813487f8e32413243dc71b1ff521a638b8f428b8b16bc2e2410f806a043a111c0370445088601b8220873f00e41cf439d80720e721d0c039074102b601980ac815f00cc0574125808a0492091c0450245049e0228126824301140904113806a044a05cc043017102de02180b6817b010c05e40bb808602ea11cc047047108ee023823a846f011c11b423f808e08fa08ac03502290e8e01c83a2847b011c11e4111806a04421dbc049076d0ee602483b8876b01241da43bd80920ef21ddc04907751f6645887d890cb22c4434477d917a1df23b4c8890ed12036444880c8f9322243e4478791121e1a415c88910f51e464448790903322244154817911220623b3c8a50ecd202e452880a8fa322943e847a7914a1e9a3cdc8a50f35200e45288168fdb200c3f647e190061f821c1c865070520fe432883e906b219441a482590ca209243ec893110d21ae44988908417229c10547e9914e1fa2418c8a710612046453886a8fff1ffc408485b8ffe21fa425c7ff109520b63ff882c903b1ffc40e485790b621f23e9c85b0fa51f2e42d87ca8ecb22ac3b24809915620223d8c8ab0f61027e454809e900b22a442b47cd91521f32348c8a30d211f0645086908eff227c348477d91321a42314c8850c510e0e402838284171f0410540658efe01923bbc77d00c91dd63bb80648edb1dd403240138eda004a3b4c76900251dae3b580128ecf1d9c00947658eca004a1a4c71d06911cbe38b872e8a1f1c6c287450b8e36142a286c71b0a19144638d85108b8f16bc2e345c98b5e17227ccc04d1f313f963908fe49f2701347c9506d84ba09127a5c5b71e953e8601e8fa09fbb01347ee417b8e4605ea7cac7251f293e2612e8f8889ab098c26a4247809e091a124c04f04910936027824c879701441e547538e421d4a3a8c7210ea11d3e390874e8eab1c843aa4f3b8e423cea125c04f049508ae01f822a8a3f1c8c28f451d8e4614721abc72506ad148e39185228a371c8c28d45218e4614823a0c71f0e810e3e2dd838e8beb16e42fa413d809a04f209fc04d027d050e0268142828301340a040c580960312059c03b0165047601e811c8277013409d45d78b6e175a2edc5b70bb517ce2dc85f28be316e42f845ef8b7217ba114c03f045108c601f8230845b00fc116422f807e08ba1d5c04107550ea602083a8875f01041d743ad80820eb21d8c04107610d3e392834e86a31c941a843538e4a)) (q (ReplayFast.packedGroup 6 0x44a2969c03b01ba020a225c43f0896191a968c6790ea93f962af8fe488a70e241d7444d889a114c32352cf892a1e5c08852cd895e048a149c0ef059e043a145c28b0c320a4a965c5d105f94b260b084c702794b1e01b814d008a0f8489d52c5829203c480e8120a587044481784f0a5831344080813ca57f03f47cc419580f6065295ec247004a031295dc251040a088a7cdc1f51f3604427b8c0e71ee14ae601c83d91fd94ade1f5918ea56b023405c4de386f2378a959cc870ae232226d9cda70ada36ca958c09b1f7d45a60659168a55f339c2b88ce4a55b0cdc92a52ab809a013c8a852a9a54e291c1b18a32a54f0d9c1b58a1ea54b18d431e806d00960144033847908b54a8e02680fd1f7e05fc09d52a19966054c681529f90260eda949c147207b03b40904d8590d6214a6bfcd7f1b0a0f5c6ce4d1da52640f468e529d82ae053c65f529b862a092294cc0d50126031294bc59523894a566b485711ad94a4e12c82551a1935fe1ef83db1afd4a4606780d3190d4a3e21683aea51b1e3c05b528b85d24952944c047008632726a4cd4904aa3482930c3e724c14a1e9438d031a0e15ac6805287a50e365c2b68d9aa50f15c42b78da4a50b32fc2b88cbca50703bc8185281824640d4278527f819e022405687838f0607d292ac5b70b7a495293ecf6f0fcd33f62e08cfca4f705240915279901a1ea293bc049008a334293ac69d0d4e138c22084e0a4e7030422e52719a0a36642b88da2a4df16dc2de8269045941a632a839b20d149b667e84951a0549ae29c926989021432933c5b70b760eb2932c5b70b7222c46a6526390ae1dda930c5b90b76130c1e5525f9b52367c2b88d0aa4bb10841f583aaa4b717e46db525987d603842128478a4af16dc2dc806d00d618428e2c0e12389404e34e869707e6404a92ac2670459364635c85c105a533666c88da5095e3362929c25f048d49462db85b900fe01f4308418b8d861d0a0c3c18b030e00ba927c6790aca3cea898c34105fe44c4092524d84260b1a925c161099604fa924c3850759136e26984db0d59491e3dc8799021d491613082489f43056c7d05243841a08a2920c2c305060d3a857c5f5215e17ba91fc5dd04d23d8288dc6d922361ab291ec6ef0df61ab291dc04d009607b27e2c6ab1f89227e3228283050a227a91cc39b0b8948de201851aa46b099c11852338dba0c8a918c21f0d2148be0ae813c8a271aac2898519245b3cfc1ab4fd58cf215947ea522ba1263ee490c522985561b543be522780520912912c5550ea9488e0af81409f8b148c2078fc4a4430f2437284dc9eeb1b347ba521f8dba448a7c1c5b91f05448e39291228a87150c0bd4321848e0c8290ec5f90cd2486290dc26505394866328867ea13f21f43bf41fd83fa427a348d16d05561a4290bcd8910a517162e28417242b20944374f5987620fbc7ac521384d208c2908c3ef0761483e3038710a41b215445b872ea4171c843719209856a1ab2903c6e70d594816106824490cb2194446520381ca0802448c66b0a7622443a452018576046417b51ff8cc210c421c8f6101c2183c3068082a3fb1b7419b8f909f6f3edc3a451fb831a121c86a51098e4a44228fcc47901b611828fbc0ff02021bc28cdd19b07511bc637e86f10d5947d614b8236a3e7057c38487010dea17c418a91f1827e47be08080ff0d5947b61da8795903a1e528f5c02523d3035c8f3c1d5018947968ed876ca3c70584265813c887712540768112885f10ec3188432883f10bc20f86468f7f034c3df8468a3c30b0c1418354a3bf0f3c1bf811123720e728eec7bb03e93e061d683a90cc23e028edc7a30241476601980d10ed9172e2e58423075513262f384c90795475e3198645086d47560b480d71fe5474e1f98478a3a30ba408e51cf8d8e177222fc81d0f59116622c845ea39b19d43aa51cb86da0d941b48b8aa34f469c3e151c9873a1ffc3c451c781ce11e28e2c42908f1470e15291c1810201f428251bfa37204428dec2a504d609b438951bb8c5618e421b51b98ffe1e828dbc08d0ec545c63269170a36b0f543bc51b38c9a1ad439551b1856a45aa8d7c6c50e850c9e12b8037008a052c7f6431f864e1a8418f51ad82a603b42578124a357016402d8332a35309b415051a78f9a08e28b3c0d522cd469608186aca34703b408851a1842208b28cfc58f0a090bc613480291f2e0bc48cec5d10459466e2368504a33319848cbc6bf0bad46562518504a3270c6418986ac8f8f1f1c3c280aca323174c1d6518f88420ea28c6c0ef0221462e30383aaa3131e948c3c79902214616088879723071e8c442518184761f343e1517f8f961e7a8bec30b040a08ea8bac08722e945ee80c878ca28b043c8a28122a2f3021c05c5175816e45d43c651778b9e0eb28bad019015d45ce3d78780a2a31aa434e83249ed741d48a884dd026a3daa8b8cfbb0e5545be133822aa2db0aac19682d2a2d71b74190516982924584078878f0f4e048a7f9c0411fe5459e04980b29e1f12443564e899e2e3c3c2b78e88989314f429f8c48a2cb03c40905163819639d28b0c08d016d457e06980cd1bed3b861ee83d71dc145761ee8d9ca2b7037c8055159890211f4610515780ee03128aac2ad15d1454e73c8ef50ae23bba8a8d07509c130de35086ab09c1228e1f188a29863) (ReplayFast.packedGroup 6 0x4a48c384110ba203ac16d877b079a04443cb87a300563b5498f83cd005634d469c83cf07ae3b4476984c91f1647bc7388e4b0e1213521ccc411079a16fc1cc83ab1d9d461e2e880eb02221e743c38d351a7202bc04480871cbe380407e81050206392c8c391d58de23b528c3c0eb05b6044496c93331da6444e2228ed0825317440948e971c5600d416d80eb003a00ac97d8ed502a612547678ed707de0ea420884211da603441ee8fed0eea1de43ce90191052043c05782cf010e3b0470091d51ce215c423445d1808a444c725439787ea461a116c495264210b476741299c5608b47258129005634d469c91910ba23b3a094ce2b045a392c93c9113025239c40ae839705b603ac00e80170ef6031c04183f31da64cde06893299bae4c9e0db8ed6a4f3054c0a88ed50e123b02889c0290056012402393291da23acc09b83e90bd60f2a095c0490ef504a601593271c5608b4725814f072e0b6c0758023003a005c014911324f23b4c1f9808302c204a40958ed5092a4ca43bd80cb018a3802994c049008e3b442f48eb2a4f338ac99292791da94c96069814f01d64c92889ce2b045a392c0a7839701d6031c8898ed324f23b54992c495264949e611691319c9634d469c91f6a227031c0a782db01d634d469c80db1c02010c3bd85d1892a47dc76a4397845a392c1e692791da244c476783d907ae3b54769816109964bb4178c4730a0908b671582f11da244c4767822d07ae3b4c1d1814707b23b5400b80eb00560fa41cb8f7d0ba21ea43c884c900ba00a469a8d3922c2397c08281030452444c115439787ae3b4c02e814701b603847008dd7010e0e5c3c680b6872f017480c8799015e0e5c0884f8b82d60394976422d805208b4384822904560aec7c545d182d639c40b684d581d6047c93d812109460bfc26a9072845b00a476a822d04510e8e2228e00845b08b42e885bf1c560bc476891311d9e12540a38045006a0b6c011801705920aec21d82f70f3a20347f683a3018e10447be80b302d2375c0678e70845b0bc476891311d9e38ac0a38045006a0b6c014822d05920aec21d879d1fda3e1c00b80c71efa00a419f822c85e338ac015927905e23b549949326a66b03447695329828e03ac014837f092a4ccc21d82c9045a16fc1d09329100d4cce075879726531e8c96642f1a4f20bc417f811f00521c24994533185fe047c00e80170052031c041816d265309148395279879e44c476742f19c560bc4923d2fb1da9481e22f83b8a26300ac8c842f1805200ac99391ad0f4a1e640a39207087616fc164822c85b70b6c760825b1db6095c74b82531d66093c69a8d39226203ec17886930dfd44c616d8ec104a63acc12780292262091a903c49506fe46b493c83a0a2630b6c76082571d2e096c76d8029049e44c4303822ca30f05ac969513185b60aec7c346ff8052091412382c1240d13d627a918710850b6e16d87051db917a62f5824885b70b6c12780291db6095499445cfa48e07d218bc5710ada3b4c2208ed885b7008c00e8017005200ac69a8d3905820b6c74b825104b23acc76d83170b9e17ac37990750dfe1ab22e7c2db1d2e0944759831704b23b6c16082ff0bd2392c031805f049e03ac69a8d391da20cec19b86ff0e123e5c76a8e2b095e44c48d684950f4a3b3c80c805b005634d469c83ef075a0ea42e784110d5a041472f8ed7265f10b49898dd6a6570fbc1d642db8dba0b6a993d1911d9d1bce1f483ca85b734e469a82c10de61ab4014824f05b61afc11646f385fe03ec3798e2aa33b3b543838edc8de7017c2f48e4b01d604843d287990de60b2408746f3849e00a411445e9849e34d469c85e90de63b0418a83191d6609541288edb233a3a5a379c5e90de634d469c825304ae096c7598e971db60c7499345e9849e4cac760815f0bd20d02996c01d002e0fac808532b849e00a41299329848a3aca993d2cb23dd4a6e38091ee8de703d42f480ff1f0d17a69938edb0de6093c69a8d390bd20c543738eb3233a094474b45e98de6040469a8d390bd23acc128929b1d2d17a60af93271db61bcc07a80ff049e34d469c85e9233a3dea993c6f3020234d469c825904b63a5c760929b8db20b6a379c24f00521bcc76d825504b63acc94d8ec08de734d469c86f30d8247ba992c5711f351bce07a80ff0d261bcc17b519d820200a48f782db23394c8e1248eb2a643125498fc3a91d9d4c761c283e307514c6e1f68504a63306cc76b531781a2105405753158b1a3b72989c089015d4c46370855f25a14c3e1e883b4a61b052480e8122a61709bc041530982d6462606b8200a07b051c8c4903ca60f0c541308340a60b18c42305303839e44a2980c3ed01054bfe04380c9016d4bf68f7813ca5f71c0c76e52f983b64b5297bc4451da24bd61bf84b307694bce1348f7ca5e31b8c3a952ef920e240c04151b5809246d2976c017003a020a175c211058d005600a801b01050b6e17582db0d594b860ee92e0a59347bc9644873913621cc2f252eb885a0ea2974c6db0db20f2a176c11d05ba0bb435652e788e640ca972c6770be14b8e0a7918c8133025c04c8646a5c3131c96a52df87e205842638504a3230fbc8c840b9852e02e296ec25d24854b6e03c80810166009c1d4477b806a1dea96cc03502a60f743bd52d786fe178c1db52d582c2))) (q (q (ReplayFast.packedGroup 6 0xd43b6878b036e375c04480b7230b479c7004f8b824a0e8c0ae830d02523b6c0ff8ed507c2462c71582db01d6007400b877b0222012402180050f3a3b44700878701ae020c1f18ecf262e4ca21d1c30d024a04a476d81ff1daa462c7158e7107463b4c7c593251d9d3e2e2b880eb1f3615c401a82db1f160f8c76891b523b93e2e76b857101fa397c0159321045a10446eb80890f071e0c05743a3824a03f40e18e2b061a04a476d81ff1daa0f848c582db01d64c8c76784950ef6012402183a31da10c3609281ff1daa38ac015830d092a3b3c76b8f8b1ce2034c0678ed31bae0fac1164f8b82ba4cb40db8f8a8b17034c0658ed308923802186c30d1da2031c09281291db607fc76a83e1231638ac075801d002e162c041815d1ce2034c06584f51da6380425384491db1162e2c59184a30f1634100458b80fe0c3476881291db607fc76a83e1231638ac07583eb1d9e0dfc9678813076a07fc76a8125061a3b4406384a71db2112470080cb1ce2162c0eb8200a30b3b4c06980d1265239c2186c1ff1daa38ac015830d205b12547678ed707c64c7411684211f174cd46eb430da31638ac0758111018e04940948edb03fe3b541f0918b003a005c3d0884b061a3b3c1f1808302ba39c418b84f8861b07fc76a8e2b061a39c499280cb07463b4a186c7a1109604941788ed9018e07fc76a918b02ba4bb41f28ed30ad640b2092c1291db607fc76a83e1231638ac16d80eb1c9601140928ecf092a1dec8c284ab095e3b641788ed0824b392c0948edb03fe3b541f0918b1c5603ac18681251ce246141f08f8b061a01148c34f8b861a011401a82db07d63b4c0698f8aa30f3b5c1f0803505b600ac990822d0842375c76980cf1f1715c4439cfed0c0b211c27b430d808a00d416d80eb005612ac2578ed91da20f8c17884410ef21dec769882909d64c842088468824b4ca48c38ed107c6392c02281291db607fc76a83e1231638ac01a82db01d600ac0928ec102d24bb406380d70eea1dec70090191f15049676883e307c200d416d80eb005634dc69984f5092e124c99083ad0b7e0494769830388423b5a092c04501a247643bb87a310ae0494300860506060c2c186866910e5461e725804502523b6c0ff8ed507c2462c71582db01d600ac8c391ad0f4a1e8c3cc81111dae06dc6eb91d91da60fac2109320a6632074032532380564c7e1f59227884a0ea28c3c02902523b6c17f90ed03fe3b541f0918b1c5603ac9139073230e0d04164810f0f2e4bee40983baa44f0bfc91352d9860e3b028c1d1830ed943b62ef85e326453e2e9908087096f104405742f18882114476980cd1c0107fe0948edb05e23b4c1ef81ff1ce2034c7c58ed107ce13a48c58e2b006a0b6c25b8e4b01fa058472f92ed25f6380402187c1a1da458225bc0d3006a0b6c0758d371a6601143b68fed0ef61e8c3ce810f0d764b64091812108fa1b5425b82ab0f814b66069856f25b14bee06a8e7101a638ac01a82db08a23b642b792d91c9603f40e152d9808a4b4e7f692478f7a07d2178cf8b1da2111471581ff1ce23e2c768802b07ce462c0948edb006a0b6c075801d002e380402180cb05e2020c0b0816d1c963b048318ecf07b61db47f687a30f3a0484196810ea0c70ea4208842522ea375a178c2f10b1e3b5a178c2f11c9603846eb8087019602dc3c787a7032a128c44242f180ee0f9c26582f09f17462c0948edb1c5600d416d90631da60fc47c58e4b01fa058472f92ed018e036c8da92471c013e2e71590631da60fc48c580eb003a005c0148f8b018e4cc4041812102da1e947608799021e0b2416782291d2d3e2e71581291db60f54024918b006a0b6c7c550639a6a34e48318e4b25373b7493cc6f90dda47ba831c04902523b6c1ea8e2b006a462c16d81ff1ce2034c7c5c76d0f4603ac09082ff00920b6c0948edb07aa462c71580351fda1e74075810f05920cb48318ec083ff462c0948edb1c560b6c00e801702d63e2c76983df03fe392c022929b1da249e41f68ecf266e00d416d91b50f0a3b5c0db81a11bae397c0449316a53707fc725804502523b6c7c58ed307be05ac8c582db003a005c1f39279a5a6020c6eb80c701ae4764700878b010e02da0ffc16b003a005c93c8ed107ce132c04181ff0a0949e607e8e5f02523b6c7c58ed302d6462c715803505b6007400b802b24f23b3c1f692d30106375c0638089236a1e140578411075149e602480fd1cbe0f7c01a82db264e375c814c08901a240a498b52478f1e45828c5ce2b028e054c0a88e4b1daa13547604f8b87e23e2a26acd351a720e5e37a929a825338ac00e812909aa053c0a98e71072e3b528c3c15d02d241ca2e8c4ab095e3b642288ed089ab04a4715802b09aa4bec76a84f3892a3b3c76b83ef25d5135692380eb1c5604443d0884b025200ac8c38ecf07de135427c84f307a60f742518ed11da61bcc212918a89ab461c76781290ba238ac16d80eb0ad2135496c92591da5135626a8128a30f38ac07581110f42212c3ce81290ba20b6c95c902d09ab3b5c0f981b71ce104a609486f71db904a671592791bae04a471580eb003a005c08884d5018e033c06880c91ce23b4c70083f31f16020c76a815d22264ccc72544d59bae04a40758e2b0ba20b6c015877b079a461c20884d507b24c7a26ace2b1bae) (ReplayFast.packedGroup 6 0x34e40a981511daa0e5c76040179a6a34e400b8147029605347158ec103fe3b5200bc1031daa005c3768edc802f17b4760800302063b5408f82db01d634d469c801704c609a437e90731d2e3e5c71582cf0666476c3f74017802e128c001808100563b6c3e085e904ba3a5c88980170946040c76a85ed1db61f04001802b010217a412e918300ba418c72f8e970796177c76082db1a6a34e430088790f3243b47cb82931c55418e69a8d3920c604a28c5d2630c01460e01580030102005c2518edb02063b5403e918307be0f6c769919b1d9d460e001802b0102005c25187c10bd2097474b80370796177c76d804505b61ddc42b8601222716fc2e083ad1d9d1f062f680170946000c040807d02063b5476884b31db21f04876c1031daa418e37c8edc8f831c342c285048bdb040c8ce45e9a5ca0f2a094c1052349040e00b84a30006020401584af09563b4476c844f0796040c130826f25d217c2092c0870bd1040e760801709563b642578ed10056000c04084a308823b4c1ee82db008a0bc40928e5f01ee38ac01a8fed0f521e7408181050796047c0758d351a720484839825d0bda3a5c35682cf08761d847674125802e12ac76c84af1da2000c2208ed307ba114470082f1008a047c16d80eb22c21e3c3d38779024200dc74b826704ba41ca00bc1251ce2005c98c8e2a802f005c76a814d025203ac18181110f2e1e8c3e0430380060204015849526420c0c76747c1802e3b540a680eb0245005e0928e710252167408f800300fa01e40408023003a005c014820102fa141483a87c103b23b5c0d981070d42111427347c18ac207b22f4c0c9015d04a67698129028e052c0a68e2b1d823b5469c8d3503fd0c5e33085d6825304a47158125263239c2094c035008a000c16d802b062e1f2409481171fda3b3c1ef8edb04c609a41378eb31d2e3b0410282cf044616fc995412981a2375c09293271ce1049602282db005605240928e5f020a040c07b8e2b006a04a476980d3061a460a18bc7a9110904a60928e5f01ee38ac081810501d649ec0a487a9102e00d4022800301020b6c0158d351a7204a470080cb20c63fb476783d907b604ae76a86f11db504a62228ed102523b3c1e78316824b03ac93d87a9102e45a470081251da604ac02e831702523b3a2e8c205046d0c5e22492f71db104ae0928ed3008a0524075927b0f5245a470082db02523b3c01c8fed079e444a094ced700060204015918e824b01140a480eb24f61ea43d290190006020416d802b01a63b5c08b8ecf25d6375c8ee83a8822f00e41eb8fec800704ac738812501ee397c0018ed3062e3b540b38129022e380407a8e4b003a005c8b484a325ce141218bc12b1ce2045c70080cb00063b4c09280f51c96052407b8e5f008a0b6c0158ed7256e3b3c01c83d90f8104a60958e71022e380406580031da6049407a8e4b0292011416d80eb07ca0fc41f58ed11daa3b3c96692b90f51045e0018ed3024a036c08b8dd7037a3b5a08bc12500063b4c2e88ed5022e3b3c07a8e4b025639c40a4804505b603ac067812903ea4ae43d492cd062e3b422e8c01d002e059c1f880828253045c7678039024a03d4725812b1ce2052402282db0f761ef43bc92b9079a3b540b392ec822f000c769812507d6045c9764003825639c409280f51c9603dc72f80fb01f20b6c075802b01a60c347c58dd721da00e4767800301aa04a476a85710ba24c32094c01d002e059c9804003a1da000c2f48edb0056049407c80fb061a04ac73880d301ea392c0a480f71cbe03ac0148e0123163b448b0878f10061e9c1db81290241462e87680391d9e00ac1f183a921da00e476780eb05b6049407b8e5f01ea392c0958e71005603e407d830d1f16375c2168ed6a1db00ac09280f901f60c340958e7101a603d4725814901ee397c02282db0eda1e2c87691611c0143b609280f51c9604ac7388149008a00ac07c80fb061a034c16d876d21da3b4407580f71cbe3e2c6eb801d002e03548c58ed502ce46b61f38082a3170b6c09280f51c9604ac738802b01f203ec1868149008a034c7f687bd22ef15c40fa50ed824a03d472580eb025639c40a480f71cbe1e8c09082ff0f16204c2f48edb05b600ac07c80fb061a3e2c6eb80d3003a005c01492cd21da3b540b391611c02035404183ed1d9e0dfc1db45e98056049407c80fb061a04ac73880d301ea392c0a4804505b603ac69a8d3922ee1db43d185e91da24b348ea5177805600e401b8ecf23223a5a2f4c3e901d60b6c09280f71cbe03d4725812b1ce200ac07c80fb061a3e2c6eb80d302920074014878b0f46048417f85e920e63e3c8b080d51c010c361e683df07a23b6c1868ed09f17022401980d3029201143b687a309931ebc09083a386c605d2186cd351a720f5c1ee8ecf1daa45dc26486ac83ff1bd43808f9682574c64092412985fe43b2092c2db01d6007400b8e2b02523b6c8c581ff1daa0f84092830d074605747c58ed301ca4cb40418ecf07ca12540958ed09f1704941d1815d03fe3b547158f8b092a3b3c8d6804900863b4470083e301ae4bb28d6ce2b024a03f472f83a303fe3b547c5830d02523b6c1f0918b006a0b6c0158775203246b403d80dd2642375c8eec411262546b67158023024a03f472f83a303fe3b5476b918b02523b6c1f082db061a)) (q (ReplayFast.packedGroup 6 0x11fc45550a38d6e428a44cc25d113141ce33a90729e970f4c7a544d5809a1352149c151052546960669160a347033405b519d87b64b5a8cdc14d2599463e0a78110a2eb03248ba443b829a10ea0fec54f03f9082e2da820a870716cc1c1518581be486a808c1612021172e1f985ca87330d7c1cc429586b60a528c1c58325bd45e61f692eaa2c705948e85149866e46c2898c6e72291444e0649178a203099411550ed819a458a55bc64d156d194e3268652910b051c44242f18eba0bc286dc3e32491434e1f69266a15f1b7c8e6506d841a41b27c4c03f1f1141ce36f90ae814704a405181988bcf0aec2f3506382a64b0a81ec1f903ee020a817c4030a52147a05fc6e70be900563738677079217d41209149223e0af439285b90e0a446c30483230916134483a81311fa2118405f8014a00b09ac802502d84ca08a2808c4cd027d0c5e1d4831707593dc60ed90a09e97129c1da4ed1808a05343bc4d37845244041154b6b8db217ba413c03910161de4003839c8feb0324043856f016e209c23447ef842a0a1a2f6c0e10bd91f261368f708f83028c05086468f3f104498e478981ce46a23b0c0e508f117a67a582468bcf0ae401745c381ce0a822c5c02d045514b61c292b689e719641fc841689ab057480844338e4a434a1ccc533235d0e060c481851f7d0c3606c809c8607424c180cfb90d010bc635e852c85b71a6434f870e8177032c3c7836d01750a662d886690ee5062e32f818a852b3e5436286330e8508b686d8436825710cc21b86612491044e24385550a35040e10f8e96817b03b481e405387ae4bd200bc147234500461c28f80800734d469c80171c96000c94d8ed48007004400b8e4b01ea38ac07e8e5f0006020401580bd00a60c0c99084eb1da6104476b822d1bae034498981018f1220b423440bd87a6040476840538022040c00b8e4b01ea38ac001807d00f20b6c07580531da201242538ed90ef6162c73881d70402005c725801100a63b442538ed90206012407a8e2b01d60b6c3bd858b262a39c2029c103002e392c07a8e2b05b603ac02980bd1c02010c3bd40bd8206005c72580f51c5603ac22284511da63b642b581110f42212c27c40538006005c72580790046014c76980d3019a461473840538056000c04080110946005c72582f11db2129425483cb0bbe040c07a8e2b01fe0b6c0758029088a38040298edb017a099c12e85e902221a4c3ce82f7105608bc2df8600817b004400b8e4b05e23b6425484a500a603f472f808d0006040c07a8e2b01d63a5c09582611d820b3c08987970f3e1e2c3fa80bd06d246aa095c003010200ac00884a325d217a2029c02b002e392c07e8e5f011a014c00180810022128c1e585df020603d4715803505b603ac69b8d331a6a34e4131826904de179c7598e971d8247bc10282cf0d5e044c3e087970f3a3b3c3c587cd013e1f2405e823b07024aec14c82950602170c84f40118206005c72580f51c5600d4001808105b603ac0088ed102020c3476d826304d209bc0958eb31d2e3b0476a8047059e0e64089879d0f423fb442582f109e23b642b58edd1da63b5c94b8dd7088a0324700439980060c3476d82631d66011c0088ed102563b540808103002e392c07a8e2b006a03f472f808105b600ac81684f326421dd46eb8411072f4064989430d80223b440808103002e392c07a8e2b006a03f472f800301020b6c075802b061a3b541cc8ecf072e0974759804709ea40b4990877508223b5c80c932e872f0e64767830d1daa004476881010206005c72580f51c5600d407e8e5f0006020416d802b1d2e0e5c816932108223b5c2168dd726261e143cd87790526011c76082611d650e5e1868ed500223b440808103002e392c07a83971c550e6600b8e4b061a3b5407a8e2b092a0044768810102060e5e07584f4861b17dc0088ed1002e392c07a8e2b000602040158d351a7213542658ec107964ba433b91ef0be21d8435f86c104ba3b3c74b85c1059e2daa080c0171c9603fc080800300fa0204015830d1da60e5c76d83e107b63b5476784cb23350e5e01580171c96040407f830d1da6017408180f51c5603f472f800300f203ac011826304d209bc7598e971d820b3c0958ed50606044c3ce87870f924aec1cc931307b2375c2f68ece8257005c8984011802e392c07f81011a6a34e400883d307aa04aa008c0171c9603d47158003072e3acc1308ec104ba3a5c167810301fa397c04082db00560a4c3cb879d10261f241da801106fe40bc11143978092000c03c8023072e38043f780c4a05f3b3c2df83ac8fdf040c00b8e4b01ea38ac01a800300fa020416d81e1026a075476c8e710fde40bc7f687bd03ea15a42b685051da940be7388103002e392c07a8e2b01fa397c001807d0102034c76990630a0a3b54181856d09e240bc97150639ce2034c76985951db91fbe00b8e4b01fa03d40e34397802e392c07e8e5f011a0a5c1cb80bd002247b21cbc0490206005c72580f51c5600d407e8e5f00060b6c1cb83bb076a178c1bf8edb1d9e09a41378e971d821f047f6879d05251f060018079004603340648ed31bae17b621280b2872f005c72580fd1cbe0234024810301ea38ac01a800301020b6c075802b102a204c3b2876d06fe03340648ecf1da6489c6eb4103802e392c07a8e2b1a6a) (ReplayFast.packedGroup 6 0x1d6c52381fb0fba22b47af83f702de4c9458990730bee25f44bc872703d2079c06090331f422acc1b082750386029c147522d89522272819d149264248b412f903282030f7c08043f788fe193488893470a2214dc5e3862707ee2acc297846d051e029c9aa91bb085e19849b7532580221d6c8e58b12a6431b7436083370e2148b62cf87070b22438e9b28ec8936717041cf40118eb600447f1818d0a4e16342a389b326421b7415e905b245926ce01d803d038900465db875b002215fc2c685850b12153c29b85690d660a7c4f79093115a3d7c53988a11cf23bd4777815707ba1efa008cbb70c9a1d6c359801103f6060499481e722163e8439588b5115a1f7499292bb1fae09cc4d990e3051e029c0e2852f130e2d8c891906f181d438e14f875b27322ae24d9c18125760a1414186450c7618cc13981fb03ce04cc7eb910b2652193438b841126ba16549ce90e313662ce45b9912323b63142871c41107f24db414c8457263a4e6c4e090e318cd4e7648b8acb22464db4569532580220604885932527394e7e28184fb027d4e763ad829f272e4e662979386a72f2e541b48b1ca70f07ec9ae93651d9211b438385a4a64b2edc359864d0eb600440c0910b0e5622cc45a88ad03f607a4994841126ba164448180c3264a4c9e5d4836916714c9632686b30e2e11fc99382730c4a09d41ab8aff12760aa435082c31ed6227436a9324a64f0fe43ee936d051a0a6410b9327259a2d041b48bb092072a941b48a9680231d6c5db864d0d664e5c99082bd00220d5c4f78273212622d43ee828f014e294c504852f23ae19b49c34011976e1d6c9cb93210dba0af482d86b313de424c4568f5f031206140b78725053e29cc529890308fe14442978fbf07ee3b5c236834d035210bc8dd801108ad04060688101015d4e5e3ad8bb70c9a1acc38b84110e5622d43ee9321057a4e5c8858357053e287413986330c76191414193990b2a115c98e89ef20de2a049cdc6bf259d4e666a28a7314120fe4336887ca72f2edc3ad86b30c9a1cac4568f5f02de4d1c53953958d7e1c4284cc2b721314e4e1ef8778a723102428f538f84ea0a329c6c19725754e2e1ec8872a71314bc9bb538788c60c0a9c2c04f00a217d2451c8a308ad4e0e1068246a703149c0c68542a6ff02dc810d02103e94df63db81f48f0702240678782a28f451c090537b81de043a2e7c0ef029e173a9bcc0350072127a414c82910160e7a2ecc6610bb14dde14f8ed6a6eb0aa41ab5125857a449479d53738d8e44129b8c5b10da21df29b7d0db08ad4d6e2d8935a8ed71f4c3b553698812151428f5047805600b4823536788c6105a9a2c6b70c9e4d144534bb7976e1d6c9b3836526d14db61cd86b70b5e0fe43278d89104621f4453867b082d44563609114a6d71bbc17653698eba2d2a9b3c75d17f54d961bc8e78a42b48548994805900a15029b1c54b0272079a9b0c02d074a4b3a160c2c1005d0e663318398a6bf1f74147535d83ce07a47d0916703894d6e368889ca6b319d436f85f0a6af03dc08e51cf87da0ea27d4c3f91f51175e8e785d707de0ea29aac46d26a70ffc21b5351825206629a7c0df01653ea67d49346a69b12547394fc5913e3f141aa534b86ae18ec322875526931a7c29153418d6e0e6c9a0934788fe0fe4288534590ca19fa9a1c77d10cd4d0690b85c8a67f18ac31c8430a67b0fb41d6533b8cda19fa99cc607266f1b642f85335844a00ba997c21705194c66967931907510e1e1c383a8a61b085c966c6bf0c0e42f42eb85db07c60e1433083a8a3170f7c8c54bb78eb62edc3ae930d25994b7e0b3811c878f01441e3802ea5af09841234bb78eb62eda887c6390a452ede1ae8c6f25ae0d6456c8c6b17024b7c5db8b4b043e192c35b9227265e1f6c2978811221e3052999c64b0bf2487443285c6a65f087c32586b70cda489c3ed87e11512204444b81810b921a0495d83910736118c319864508623052852c63b0c7e1914852532382c204f2763cec706f239da96bd32325ad4cb623f8510a653013402581eaa64f2ecc1b48b44871b0e3424848af915e191428f532596620da45d1532386ba14c40c5532194120da45195319a59e02041f793158452175a96bd2d7259a1d6c986cfdf25cd4c067ec863b1e754bde5188369140d4bd6328828ea5db060495d52eb913e3f141ab52d7a59a1d6c96b92e7976e4b7e1b48b4aa5af1d6c4e989cf224716dc36e86bf22461c941ac818103f64aec3198283050a4b3c1c4802f23de153c0f352cf8bba48fc11452cd8eb62a22961cef51c5e125477152bb857a0d5a856cf75090214fc85688bea56f1dcc445529b81821162924c0f502793f1e201851e85771aac15d8fc70a4547362a38527030d41ce33691cc830f12340c3848f8a3a147c247840f005d1236246840d0a3511de016838b20e511d623b8474a44f09d4837521b843e09e414651ff8ce217e48e651f38a4e3fc28eec66d0ce630aa8edc2751ea241bc45cc7e11171475635f91fe9ed715847b551058e4a4412896c7252259028e32080a280230f8c00844f582a613d2176c16505d9446e2dc911a9f37053c7cd51d18b7247ca83bc72520ed41ee028907aa1af1acc86b43038c9a0c0a8e6c64d0cfd46c6078930c8dff3d1c37f4f8b81e23e2a8d5c14903e93ff629c8ffc9157)))) (q (q (q (ReplayFast.packedGroup 6 0x2c32a23cb0d288e0db45fb544980222f32a23c6e10ac64b42a22c75711492ac64348ab0a88719cc58654418dae1d52a1fc0471fd950f60a0813b0db647baa1dc6bd0e7950e61f680410096036480254378e02130435654359df238c424a8ee6a847229c1cd9214a78713a424a94229113222429593c2a86704740e147698ed21ed40ba540b9ea2087ca0588b2a8630f641ee84f2a85f03b43bd542987f221f29e2cfb125ba17c28d3c251234d26ce1ed89b2a6c319849b051378d6e44da2f2c6cb0bc9479637093c4914f1adc45345c78cae171a444c52b06ba06341aa869b2852222287ac04723c918a687a86288a3b14c40c185470a391b7e315873e8c2b11fc311872b0c2a185c44e88511e9117be36f85ee907f20fc20c542d8092011425d542b88fe11f461a436f86de28129d1c65f274550a63188742a84f19a433e5425872217dc8455423882e505623185aaa7c7051c8a2c0ed2289308e3729414983f307c29d8c2298c714ac9f14c5598c614ec62a43ab870a0eaa074c0c101d11a363468f42a84311943278680a83f118c2b95281829a4a02a0ec65716f1506e1f08778a83314ec7a151a7840a469c11154178d1a1442a0ac3c909cd504e0a79085882a1e0a28ec51d0a3e1a648425411a23e280aa07d11f14810ace2da82b30ef91b1e0ad813e8baf1b1c2eb540d8dca42da9b9c2b726e54d262ac840926924f1aa05c7e905a55026326872aa19f09ac7c74fa98cc6433a1e1c65d1f510e3e1e1838ea80f013402581e2a287450c45950b79ec24c7485b4c2f88fe11f46174623916622b444e8f5f0c4550160c193dca807060ca01486386ba218a449c35d1125500e37283c924424afc273487f90fe3db47ba46c58d8a0d6c88454018cd63dd29e9c71b0e9223049e988bea7ff3e2419253fd8c96171c9fdd04320dd4dbe373936ea4fb0ab413c821f069249f416b53f9805600a498c51af86be46ba55ac6510c9e2ad29fbc89d10a2142a9fac6c506be1cfa9f9c6e327e319e43a853ef9eaa06847a953ed8a5248da9f5c8b3106212722f2c66f0bc94fa629f8a64a7cf490412342258d8e089417c41138806044a9f2cfa522210b0615f82c0a7c7060c0bd53e1819607d29efc6e10d594f76204855b0a3d05ee2ab817a8baf4e8c2eb42df85be1ab29edc51b035a148a431c18d0a56218a2aac4870aaa148a9ecc18d1ea50bee01f803d05f54f5e2ac92d0a44b1b84912524982b649229eac6e522093f0e7e188a0844b089c112824695eb0dac1b68af4846b08d42f253d3913a213c31153d186ba3f7a9e7c6510d013d3629f8f4ca05f063481753cba7962fb41b68b08a79b0fbc93353cb86ce4f261b28b3ca78f15643a953c58ac61d4a9e1c18d1e7d4d2e2ae819726954f061a68646a77f0d944ff53bd8aba4eee0c1902ea7730ffc21a53b787d60ec29dac5631e754ece33c8f3aa28f03b40a39146a11b423409153b18aca4b4219ac16b04010bde15a811b066a0bda2f7c6750bdd4ebe1f683b0a75b1b0c32f85dca757158c3aa53a98aca42ba9d3c66d0d014e8e020803f0bb94cd62db93a28baf4cd42eb53a5853e3b529d1c433056e122488285d70312089483a53a18bee447a851c47f21454e76033802ea733100c21b538982ca04729afc65b212609d49af88b4a70f04dc2458106a6cb0d9458e50178dd2405a9adc6e920ed47ce0c08a52a24703bc04480cf1fdd150e0c0910a802300443ad854326492ede31e86ac8a87448c3ad8011176e272c4e686b30e2e47cc0c6852706b23cfc2a18ad716fe3114849847d11664aec9b2512380221d6c9928bb70d661d6c0088c57270e2dfc39688b50fba22cc9ad8c1308fe1c5c297938915ae2d2414f92271dae448c6345389a6ca2b5a9c3c0110eb64c943ad801126b64e1c6095123939627348918a86a70f0d649c4535b8eb600449928bb700221d6c9ad8b7f18ae2a1c35986590e5622b47af934702de228429b88b3116a1f74208847f1396273438b81fb03ce07a456b91671f42070c9b28b492246489c63453658fd22ed4155916d21ea085c10f8c6d259a31a29adc0110eb62edc62b86b30cb21cac4568f5f268e05bc885932597f245561b28b488d1f1b6c36082b720ee426215dc2b905750046008897d26490d1e293936880231d6c0088bb70d66193439588ad1ede4c949b28365068e189c347915502de2c74297854f270d45568aa83488d1f00441b2935b26ca4c940fd875b066e4e721a3c01106ca2edc359864d0e5622b47af875b0d1e0d1c9968b388d1f4c949ad8bb70eb60044359864d0e5622b47af8f6f26ca0d949d0868f02de2c7459c852f1e9214dc9c3c29f270d1a3e1a4868f055a4e629d0c33703f64e7658e852f26b94e662888b72a6cb00445db875b0e4e4c949b2836503f61acc326872b115a3dbc45a87dd06864e6454b8ae9051e0ab41b080a7069205bc0e181c91f4215fc0f353999ebe0d1c9a38b38a6df19dc2f75365a6b64c945db80110eb60ad419b83650d8207ec359864d0e5622d43ee8a9704f20a3410b911505f206fc9aec29f21c54d6e008875b06c64d561b28afea6531acc38b847d26b54c963ad801120670d9450443f7813e1e02008c3f7002225f62a3852703064e42008c0110eb6291a1fbc0110eb62f94008875b148e153c5db86b30c9a1cac45a886b0022) (ReplayFast.packedGroup 6 0x13e434e86a70d521a8c2db85b90d2e348492b925121361c24a46807507e6499492f8da91b3e08042b58db51b5e06840eb81d9036e06cc83c526589f216e42db833722aa31746308b7726662b3a92dc2a7043e343a690d1550b6e16e46908c5d24b63182690c4f922aa0ce46a6915b054e036464880e71962367c23291748b0b4ab468f85c121a6361a27cc69d0d2e16149328585290216e42db8703291e52442b485950b32350c6988cf51a7e056400880d307ba13e442394950c22093c13482631a1e348401b943ea92b15fc2ca86350c7a0fa422b549384c63d1aa48c75f291e1ceca408d34a91f52046a3548d8b6e16e4a44c07b00f21842a43c465159d52160088c28a907004461654818b7216dc2c2826d116201ec15345858d3a1a5c386858528fb0a7c69a873b1a8d51de29c8c508b0b1a7431a863d0d521a8c2dc86970e1a1c44a3b875f0a02166c2c2907b08ad51de34e86970e1a1c4427d875ea20316dc2de9100a2ab45545fc948516fe51f4a4394770c7e1aa4316869729020d6c1aa90df034e1d0aa3bc69d0b6e16e434b948304d251daa43d47d290a2dfc8aa8bf90d521a5c1ac82f4a8fb51f4a42c2c9290e4954a429488a917087c56b54898b6e31a456b821f1a3d521e8aa8bf9290e520416485b718d216f456b822f043e0d7468a54878b6e31a4a4185f71692411456b52658e1e0fd49325485a9020b242db8c690b7a2b5c117821f1a2a1cec68d54838d3a1a5c38654818ebe51fe0088c2aa8c316dc2de9460a8fb0cdc5bf547b855a1ae413c821f20de41541694d839a3617046c154798c7a16dc31685bb07d610dc1d752b181fa4ac2a3bc70f27fb0fd430853e780221d7a9c3c677079202fa897c27527f9442627d912ea0131b0417d91089fc30a140c992ba9fa7038c80543c787e240221a6d175053509861a680191fc204e415e8fd304c21ba482d818128be0d5c9f3935b050a1a6437d870109c60f1c14f93871fb306fc77f434d80321ba415e905b1fc204e47eb8fd9225a0d3434c870109c551d65b48c29157a30ac9998c26a7cf517c123434d831e064c00c8fd31fc209841a68283078e4f9a912c0c1253603940f54019830200ec00c804100ea3f4c7f08261057a04e41a88357048e4894319863b0c8a51d40dc84390ac20f248fc90caa8eb48942a583c92196167426f5143a2861caa7adc2c11eb551ce349869928054c163159304a46f121c91b474f88121d3aa38c67907fe1182a37c06700da11e2247c06d00d21412246c3e707e2115a0c8c48d0322123a979c03f25e551b61308244a8d751ac29e853f189551ae61c853b1865065e0cb852727b9500e026805109cd1496292846d085d423e84780b6a69706341a34fe38a6e3f8a887c69f25a11a860cb934b0d421aac887537f810e4dfa912c56103cd46b6185823aa1f303d487c463980a246b22aac5550c72489271bc48728052ede7858e37092a3c523a7c67908c10f961f283ca8a471c8c5db85228a331a7c28c874ea8d3090c05f50c188fe4302926c5b90dca0f2433b8c230d5a17d409c91ef2499519e20580c308c11fe63fc8348a8cb22d46c485c6a8c71b04836824504c20bd2a30c2690455517e161828306ad439e39c90e70cfd517604a802ea4e711bc939545b83024262a2cca3b0a7228e2887d10f0ea9515e0c08a60a8ab10c40e08434a89f513c45354538c8a10c2a28cee70b823a7a86bc39b1f9a42e486b544fa0723f3252aca570a7e2952a23d4470aee033c147544781a20a3a861cf5f2185510e1b689fca84f19ac3398b26a82350444fd514d89d64532144c627051144c661183c9219644c409b8fd0a7cb11f49f2541f88fe0e6c24f53e589d61262301c3f908fe19541cd87190b5e2fdc45090a310a621446c4882310fa20c44538419082e19bc24f825907be03440a98602a42b0e6c90a91369f4f192c1cd83f9114211947d34f4d8d9a3d325e1cbc3204d1cce9f28732a77b17e4a135351853e3b72985c5590812148a931c64d0e653e969a38fa51f99179602480470bc91d4e82787968aa315443a94fe98aa24bc27dcc8b510d641ca144c2890831180e93186029d5f3bfc79e8eae97ef228490b913697e714a47aa4a418cf2115a28ec51d14812fa622b8be187ce0f2a28dc4090ab2146a5ebc6db0e211a1e32c868b0d0e3fa47a147c18f824d425e6c0e3054d2f0e7dc93a6961b026c0cc4ab187e64c2a28ecab1161a2fa428e82f1178514765868be91562511c5eb875d0a3a2f841fc8bf3277a2f345fb53bda88a2ac25f9cb0d0a9e2fa228ecb0d17d214745584bcda88642b2586cb0d1562511c5eb8bf3179a217c42e884f1e8a41fc5fa8be117ee156ca224bcd961a2fcc2328ab1288e2f5c9de8be10ab62f3427585730a7a51145fb53bd961a2ac4a238bd720fe21544628bf51fea2fda586d44f16193fd63ab856511492fd629e8b5b8d9a3f9a586cbc3288e2f5c5e684eb08fa21744178ab10cc62c3424c83910a662d6c5f085390ae6118c7fa4b5b956214cc331944717ae4ef42018bf7086214f4a0f4b0d95621aec1cc8b5a95632fd458688ad15612c365868be9289f51245fb944717ae1b3429e8f4528861d22a24c56527db1b5c9684b0d961a51245868bf70aa222922abc4870aae4fb2a26c1831ea51fbe3f786aca897085c7d84b0d86da)) (q (ReplayFast.packedGroup 6 0x18b421c85970b2a342a601c56909f2016402e80010b6e16e460c8cf519fe321c6ca837f095e45741dc8c03187a204c1cd884109e130662d085971b5d16065338d3b01a213e431a863d1a0236642c0845694cf15a469d80c901a213e402e8001072218f431685b90b760f9437984351a02334c6538d971b3a11446cd84ab03f6299c672948b197a125460c4a67895600042db80f12502299c1cd8a4a9a77322c27c8c750372320268bd2071109343e25581229a1b017402d88570c0133c600083911a2e178c68644f9853e13e2643c3f3116131ee1bf83b489f3034c27c8c7b1a7e351c2149166875f093c12c83ae9837033c9719135262520b61e88fec800334ec8698d3b279a00040bf8001049e3d1a1d7c5b70b7a08ac687417f849e16dc2de822b1a39000669d800124ce01ec04082a71a8500060bf800103e605fc00094a51a7633c492e8da71b5635f40ab85b70b7620b401a877500ca40643cc881d075e34ec678925d1b5605fc2b88d8b082210b464380af0012002c8c784eb076920b60bf80010ae2529469d8cf124ba369c6d58d7d02ae0cac2db85bb251e0ebc8b78c1b190e10441cbc3970ee9000669d85b70b7649946788d3b24ba369ca528dab1afa05fc0ab832b1a76497402085b70b76499c1d7806d085a4a4460d877500ca406441684691b16321c9898ce5015e04940008ca7095e4ac46694c1b806a00dc0198c1b18e535f66938d7d24ed1dee077877aa2df32f40d38ce49b5736ac69d46118b6e16e43084c7d84de3fca60dcc77251631f260cc5b70b72306460b85f9183531ee0678c7aa1eb055c0a48cd49a4f01240238d269b0f008c09980c49ab3528c6c74cf19a76499c03d8cf1054e351a678c08124cd33be0aa8d58896f07d48db87b682ff34eca5784b702fe33bc9338cf1035e51e2678c0d7008218d431e85b724b6499c86d83eb28f252d48c3845699df12dca5785991a7605fc0d081b70366499c03f80d70096010431f85bd0b7652c41009067005d05fe0bf8d3b0c6a18f4655925d295112de0bf8d3b0b6e16ec64c932b1b0e12dc67a48a385923e8225bc5bb1a0212dc0688c750b6e4a3c68244b7a2de33bc6ca8cf101b2228c8698d032916342468083df04b200dc02580410b7a16ec25b8c75012600bc07580f5198e053487a830b201633da25bccf1008e33746848d0107be33bc12c80370b6e16ec04494390eea406425b83aea873434c6818159029a33dc6638fa105ce33ea451cd091a020f7c65988a318ea034467a94a702a2054c67b94391a05529e8b78cef1b2a33c40238d0904b200dc02085b70b761dd480c94a719ba499498954a79b2a33c402585bd0b76026c958802f198e03ac18890f49147012c2dd85bd0082024c01780d50d4e1aa406288a302fa041a451c6350c7a16e40f08135114545be8b794a6a97309bc7c754b785de49baa5ac5bd0b76012c04994b4a95f34ec86994aea96b00bca59c6a70d5207540e88106a963012c35386a9040252ac0ea8106a95f34ec9e69070a95b161c19a54ab82fa08020bfcd3b1b0e52aa0bec17d02fd52ae69d80b50c6a18f4a54cdab08b5529e86994a58d3a1a5c388542f828e50ba3c9c7d30f2522c62db85b9116135f618a8d7ca947368c2578cd69b5716dc86d4cd99b56363c2598cd699a33364a5184a709563342a51cd8d09663352981c15d2605528602680fd28b9527e8bd80ac9097048c3d6884b09ed527606791b0a9371a743539499809a014427150ff809643faa4bc3f10a09522e025948a87cb16e42dd83e4a8bb16f42dd803b28b9479e04991e68b8b19542e2496d81de25b2a4ac4a311092bee1b58afaa9230754100507d83ae05027dec0ed20f934ee14f8d3a92db053c087417f82fe3efa4b4c36b15d513e60658c9e8327064c1b48fbd1411064e27c8aff09f225a44b6863f0d52472c1ab8193146509262dc85bd04be0922a47c8270f095196a329056a91700f42de85bb013603dc017548186c62c4aa3ed48d23514e762dc85bd04c6092266dccc919b6178c66852958a9643e2877c4810daa43ba936c07f01020d028aed26d19fd369e6d383e107be365a6d3d15d1b4d49762db85bb24b949b667885e31a11499620883aea4b701fc933525585ca49526c0c3db07c236026bec5b90b7a491268bcd7d0b82345a8b7c5b70b7a45ba641cc8319121254639525784d6170a929d26d1965064e0c781931f7d47fe92b8d42a2ab4a0c66f50b198d2522c5bf4fbd89f218fc35485bd0b7624ec57f893d06c62c4c7de83569ac732046b184151ad136de2de85bb00de4e72692c2571a1d343668685c11a4936562dc85bd24a5361e1f592669a4316e42de925322a133f667e8cee8b0b4a5467d44f9a2aa13e469085850bee1c1419b8d871b2a16dc2dc9475289e36bc29792649b2b13e4690858504de523438283371b0e4ab46ca8b8124b62b626c3c58509f216dc2dc909b07de1c1438485b7184e36a46c38d7b092a36bc0df8cc49b2b18b434b90b08b0b13e419b8d2122aa1a7434b8d950b0a1c2c3ae80110b7230b45b48c29236622d443591ff1651161638385851b6d365619c869d0d521a8c2db85b90d2e319c61380111b6e41c428084fb20f636542f18f471a5d50fe156877c9a433484a3e875ea4cb2ae42db85b91822303c9998b62a4af32dc24a8d3a9a43) (ReplayFast.packedGroup 6 0x9dc8d988b70ee222b47af88b510d61f7435a88d111ce23ac33684811f1a21ec286862701220fec46344038dae24d41b289751faa23ea150c6d70eb63d0213bc91b11aa00644a9924f06d224fa03ac6e3207501ce0378073054a01d476e8757054101d61ae82a10dae1d5c35e8277135a01c403980750a4a400c8f284028a4b23641b288d08807141484a42fb8d722b42150c019135a270449d891705f60a8410f895312ca41448e542fb803224ec1ae836512f10a866d0803f1d2d09de29882fb08060bc413b806f008201cc1508ee285f71d7417d44038eba26b400c807100de01cc03a89c305f71b5c7a042778032261c1cd8996807b1af43ae908880330db400c403ba03e07d2018c2cf1c6100660188019127200ec1ad892a807700c4360803d007e0bec7b4891d06e2247a018c91b003224e44d6893100de00fc03982a51212087c74f8e970e763a6a00cccd30cd6224435788dd0032249481f891b12123d4445a886b0fba3624464806f00e60a84326803d007600c401f922b0606249c2fb827b04ee1764498821f1e9e37447108395262e042c1fb401991ba412c00c835905f5006682588dd11221abc669866b0a4a45c42fb801923b6100c2ec8923135623cc7a6899c8bb300fc02085d888071494669801923b6193433588910d5e23748259409116a21ac34084630076010420184350c6619849c688f28033334c326866b11221abc46e904b281222d4435868108c600ec0208019128e100c21a8633271a235200cc943209623747a6894500322352292ccd31216149447188be8a4b334c4488745121a2444466890f16b6149448948cda096233446e490da096243446e8f4d121e233600c88cc924f00fc020867f20de17dc2ec89308d5f1abc35986b11996264246ec36d11b9248e4a191db132122461b6889091c71dbc8d94891912224bc491904b11ba339466989251f9a22b47a28cfd124e3f8c5ad48dd86d62472448ccd30cd6237444888e312460dcc4b748e399a619ac46e889111c6193423283011f9924ae48f8371207e2472471c92506e625c246ec64d007e010446188bf10d61dbc931897f08ca409c653867d0d5e2eba448ccd317ea2374491892711a2006448e86cf1122513449548dd99a62fd432688dd131625744c048dd99a615a41ba895b0c9a098447188dd12bb1acc2328bc292b719344ad895d12be1acc5e14cfd99a619ac4938c9f1255255e81f895699cb00644684cd386da24d24afc95f08ca256a656c39b1959176e35f85da999700fc02086610bb932f639d85910ebd32be3359218995b3d4481c8f4e8c071adc3014cab808a50ba653c6b1204d3296335864d2189267600c899c994314fc7fd4c9f87f242b2345c68b1fcd32761ff8438993716bc8114c998c9a1cba64bc415024932561b081cc936706b47a948c7918e19340378031008201cc46682a7051a4864a23830325ea09641ef80af0f0a202c3bc89b303e239ca60cc1551c65300e8a384b8975f17dc2ed8990970f1adc8344a679f521d7a489c9170a7a244a2e3d3fb0b8d149601d80410a4926de1cd8f4e935b1b0c9d1496586be0bee36082b505f5258e3ae91088d3f013c02686ab0d3e0ca21dac37f00ca20748ca83b487570f8c1d54961a2fe0a4a151c6552471058e0b184f9054625840e08cfa92c313e468242a382c606dc0da8d70849300ec2de85bb21fd058e27c805900020e4469d824902c649d41f282a31a7a33d46658d43095e351c0d98cb723fe03b48ef80ab1575160624a80bc85470a8c063900a8547058c643824929490746696830b1ab9058e12485811a76032406884f9018e000435486971a02334c6538d3f1b2e365469489611aae348418581d102c632f488082f9092a34641678b4e83a3365c669869d0c6a1a9c31f86a9040207640e882a292c336546948d9719a61a7431a86a70c7e1aa40b48201065207640e883110547366c270875506ae12ac5c38367032509262c08d3b0192034427c80c7049234046538d3f02d6258413582a30401258634e86a90d2e258435185b907ce41ec2518d3b01a2092469f8d951a52334c2c08d570616034427c8d0102d603246538059018e1a7410081d1024e4ec467287a5032603c404487b106ce05d24b0cd3b019203441248ca709f234040b58d3f0b0218d431e845703b24002124c5811a76032406383f114ce092464f844502d61a74353820103b22592124cd3b0192031c2c08a6712c611146438caf07e201441f29261195a325c4d68d211942092464e830b12c205ac34e86a70d521a8c34b94ab20f206cc6554961800216dc01f8c0312c126b6251816b00b2031c00086350b6e09ac8028f8f040200fc64a93ef193645142e082c9136e26b41a0853b276a064a4b1d00b12c6321c6908249175e32bc65285e31939258e64383f11b2a402c4b18baf82d60fc434e86a708922596273850492c7348400085b70b72325c6578c9d19420c2c4b28baf12c6170480a82651935300e2e08c9a94cf34ec06484f9193233d4224844509f2321c6ca915d1a1233fc663800107221a7435385b70b72341c27384b3187a440467e45819a7613e42c08a670b3a163c6824a6781a213e4680859f1b3d160634e86a70b021524270458189f2299c2c08c191b16300c663859719ad362e68185971b45306600083910c7a))) (q (q (ReplayFast.packedGroup 6 0x147221fc2b5066e0d7c19282f504bb09749c141059e0a14ec29c8537020a1c546228c070c9e11941fc866d0e364e9c446888b0ede10fc13a8869053e1dcc6998c471a961cec6a2443f8e2a2b12120d2ff010e527a082cf050a6e14ec38a853914d604141e086e70cee4e144b8824101060a9419d8ac50a7214ec535812d0dce15a4283843f186217ac7c88b6c8bd70b2418f86610bd64b748cb443f8a7214ec535812d0dce16fc21f85f11f12182c5b691db0206087c6238e9b0e763a7a305c2b502360be221fc6e70bee17ac8228325056a2db2120c6e70482182c2f8438d9eba4bfa04cc09901650a6e77e873b1db504169b78677017e08cc2fb8715188a04141ff897108c2115c05a846305360e3413f872517b50e3623185f70ad23674139829a820b15a438a8c45180e1194082936f0cee02fc13194690dce4e141c680c123a6115c3208ab10dfe10fc3048082887f3ce437b8ef2871b118422c8ab107e604cc9128478820b19dca34936f0ad21c5437393850a0e0414230845918f60e341ff83f302661d840f241058e2a19dc352936f017e08cc2fb80b5087e267422b81050c8a0ffc95d8c0717b609fc6228465053510fe06080b526de19dc05f82330bee15a438a8463087e36741398c45053719b414d87e30d05367623181930c8e474c3318661188e31046228ac50d6219b418147158dce19dc9c293870792447c1218263026e334c20590cb08c20fcc06d8715010504de88f938704c6090c1e486e70cee4e146ce84dd184604dc0b08ab1078e1182782c53b0a7214dc5a286e70cee4e145988a09270e0f2409c824328ce334c2734e8f86f251ea739c71b285138963768e369c4719843928647050a4d840174dc3806600dc01c80351c4a370c2168e229c4f1acc71390b9281138ee3598e269bd700e46f58f0a907f00cc01c83f90c9e20fc71345d58baa432271bcf9725bd37ae0198039006a37ac0dd8e3a9c6700dc01c86b90b91389e23f93789c430b5c82a82909be71acc23f93791066208c01980390cb244ca6efc705211505f60788174803300640be43c780320f1a1c0c0190701374600c903c8c73006431c4dab80323d6a6d3c01925d5064600c81909b4300647f84d9d803244c2444c0191111366e00c93729b1700647e242c180320b026aec01927a91b1600c86c49aaf00649ad4d3d80324cd2347c0190d1d11d600c8474830f00640c342bb80320aea69dc0192399135600c84d4802b006400a45e78032179a696c0192009227e00c889e8f9300643e44d2180324a8a289c0190a25346600c91d49a0f00647b54cfd80324412672c0192259334e00c90749997006483b4ca7803241e2052c019014931ee00c8fc09787006482f4baf80324052568c0191e7d2ac600c8fd08803006420049cf80323efa4e5c0191efd270e00c8f84938300647be402f803200ba041c019010526b66ef8eef082a3b8a4d5c72127bd26761c6899789220e2c22b499180320fc47ff498b829604824c3c6591785260636d94368c2b1c5c30a482d809220b22a8c3dd0aa125fe38d90c08c330adc80442898c320a224a3c6b52815190e3218946928b192c4a249798cae486a477c04911dd237686988dc8c230fcc30849758aa638da4b8c3ff24e525be35b941e92cf1954a1149658caa48524afc6552681002e0a3800a92bb0f3c63d44a18d821282286c3e70a19174612885d084ef1b5c13b448981964ad21c7c489071d1d3e2ac874e85ef1b0417b495b8d82437a219c6c10865255e360920092a71b0490542f58d820bd234ac6950d2e1a6434982ec8c471c6c31149478c6642924a2c6691fed250e9338f80927f1ae493e493b8ca20a3249cc71b26d9028e31e80a2904f00641fa826d202901c68d1856f2041002e076810e800b10544138785015e00140058070926b0e2499549318bd641ea497c6c1259520b6069882c9257105446a45518ad61542493ce8f06f23c12492c6631f05248e4888906923f245c0e2491d8d7a3eca3a1c6bd0e85246e1ae818a922f019c00d80b2922718ac318845a89c71a4c34c84e292230db4469490f86b6062a486c8a1242e229a485d2631f462fd217cc6c105f1242606591b70f2d23fe26390e88277057c96091930276050426c91ee88ab115418648fb80322ac2479c4b3236123be1ea86ae8ed7011c3b58238872f00cc1cb48eb86fe0f3c1d048e7806603443bb48e387ae00e406981550ee923760b383ed0a0a1c0437a870903fe0bb48b18489062d23661f891c691ab033c98948d187ae0f7c79148cd806a00cc6e048c98ca24e3a463c3651651171e13c85c69123057c855943c8d5f00dc89d45db829a048a250c35b1ed1126e25086890935176600c8083200a09b4386455182a612ac27b90351109149600c804d206d1436265924b00560f2a201c307252501c601c841507ae42a200cc4030032247c038836312390066201801906ca0da44ab4403a0a6006213bc75b0aa101ce6f982971c4d01c681f801880df3ee48d940418c561d4201fc645086900660378019139601cc4e7893b04ee46cc45a886b20e617dc01f804100e2176c4e04091835a3bfa038c019127601cc4e791b3116a1f74913891680df01cc037893900e2493c1b4896680e301cc47f806f88060a8436b806f0cf201c4a20931127624f5c29b820111de) (ReplayFast.packedGroup 6 0xde4761517387e2166c282516f8b221414246840907fe14d24a1c42f23ae0ffc1f68943070a115a8afc3ff0cc610da8aec5650dda4b428a3c2e10d59451604a80b2807f18cc01f4405a1a610c2116c42f004e1014116513b86c2430289ac5150a6944c60168490a09710c40de904aa20710b40e0910305e53ee67dc8360a25b1ad41814e55808a3952218c62d0c7a10c2549c62d0c7a10e2179cf8715260bca083c6a90d4e041a363c0f50d8d44268448e7c9f7b01147de4f21905a3c849694e45809201147224e479d62391c3bc4dd9807200cc6ec510587da0e2418b4ee987a20f7c77450ff82c2414a86fd0df1d2a09647654e1d84da3872811d2612045385651685f9145537f670a8dfca1db09b48a750e1841e08ba860ce971d820b3c7154fe59fca0bac6ce4f25a5b2392a790c3db07aa3c82762cec51ce93c1e1678f069d5b197c9674dc5806a00e40198dc49c3708a48d090c09c273ca41e78f249bfb37f4709814b1c3539260a481551c913a86750825704b63ab2823c63328a5041e08389ce91a316ec823411781a601140a48117248d20b606981f50f761ef43bc882d11a1391e0228e469c2b053c70a4ee5a2e605d276fcedf1dca0f3c7744edf87b60f5476f50dfa17e42e27f2cfe5045e43062de86aca17f093c9218eb0a173095c12d8e9c949f293c2328a749e131e2c8894e478092011c7234ea19d42096478450ab8f8a088a854c04f04be020a77bc0d702ba5242721c56f0ae23bda704c67927621f0260cd027183137f60a8814f028e390a6fac7970f3a1e2c97f8df51c1237fc6fe8e0307b60c9a70ec04b1c3942967338de112563b9a84ad4490ebd3cae84a8f3107aa3caa84ac3df07a23cba6fcce0b22ea37826e6cdcd019e034c6ed4dcd9b96034473a4dbd9bee45d46e546838d0637dc0648dca9b7336f46e680d1019a36e26e6cdcd019237e26dec0cf01a6032c6de4e2986f238a2762c3791d893ece36e8fb2a1130de4765507b86f2392270ac1550292385283ccefb0ade3bba83bc36306ca27ca477c04b01aa020a342d0ed22be381a08ac11511de1e72341c0cf019636ea112c3251f12181c11246138d0a184c34150759d9a0de473f4c9d993a11e2839c62f0c8210da6c2cd8520fd41a602883e30105417e0af905e961b077c5865055809e415282fc315027d41562f3802f041a3de2829c0fd027d3d8693c813c91c7038423c480d8f32238a3bdc4d702850e7635f8f60800f053c971877b0f3a001c406839ca0a31e8ca4a8504a09b1c8438f875ea0530f5c814504b8c5a18f421a4ebb81a21db43c592fe85c71b0417186ac9d633aec75882551d953aee129825b1d753e761068f9c91d746e44754f0584b64e4a1ddc4af2336117c1dd4d57857a355a007c02d259d002681884950012003c782504383723b72002c3d7000909fe38e827f0cda4adc9d34f7f84fe3dfa820c61b27a51b7e36f8750a07f0fac23c4fcb89f63f2a81ec4fb208123ee327886b1046105ca12867c910705a407288fa85bf1b0416f468d8e3611941fc8681111a213c3468882878f012c1e34215842a1ab281dc3e104b621ca81cc20f045140de07883dd109540d612d803502a246d2813c15302ae056470d50238c7a18d422d4829a34a1e541db446987ae20a423450218ba63e2280fc0ed24f540568f7922e89eb12bc07684f4a01705ac28250098b6e17749cd802904223c3a802c21f20de410c89b500189d62fd429e8f569fc714fc4504fd18c5a1cf2563c7451c723f8c5634e399c7214ec29e8abe9c732b2c29c8ac49c3b03640414dc79fa238e453e4dc19c3a371c0698dc09c3b03440678e1c9fff174c909431f809a013c18f4ffb8cee2d5a7fbc04f04c6020a7f8c4c106493d9e35b8f67268d3f96108822e9fc714fc560447388e611c40414f178c6218ac025805108c13c3635b86bb16f538e69f48a6c96a70764489437196ba0dc45a9486d9e1a38e424a8f1685f70bec4368f4e918f231c5e84fd19fa229cc29c8a6a9fa314f429d8a629f8b076c0e14b578db2181c9e2468997060aac5ab403d86ba00f230bc6170d12142a7e0c6630a6624727dfc52b27b93ee68a48f891f1d2b4e35e8fa895270ae411549e793ce2b4c1b68a929f671b0419b870c955f0d748f049e78dae3ecc4f38aae9f670d9454949e79faa279a7d1c029092101de03b83409f1f0ad419b82f89ebb05bc7ae418f858a063c1a842358ce208d27c6c1a712b53e165da8b9508ca2eb27c1cad7290e2ae27c0c64f08ca1a127bfc66d0ee53df623f83f9073644dc5fb8f6b10de15ac41284169ed70e6c82691369ed314c45674f5d8ca21c6c13a866d0d0222344279417110501fe03f90e09eb709a413782f89ea719743404f478cb2483483f4c9b855a326a7a0c3890759091668782f5057209124bac14d07a612bc27b484b829a212a2a9c0d1262504de2438f530aa604dc4ba4f3f8eae3f92791c6db1b35186e30f861b27ed3c1698b84152391369e0c68da69b3b16dc35f86ac96571b343658d9d04c20db45954d9d8d960db45014d45921a42fc8514d0f856a0bd2623c167263526760788d0e92e3032481091128fc71b6430386ff8d7e1c32305c35d0a690eae1d58453275e13722f8c0a726bd041629b93b3020917ae1b28a02820b3c1408285390a76310c541826106ca)) (q (ReplayFast.packedGroup 6 0x351c3a54031806206d487140319dfe05ec06186f90062024c1af81131dd213fc381911f209a1b6c2518e5b038a116475f820109964c7403c90bb0145044e1af80c30df200c40498ee9098e12f43ab892309fe1c0c88f904d0db6128c72d81c5194e080403c90bb1f624ebc051cfb10426293c4d6829b0bf22942018c0c30db6128c2029073085e028c9cc92370226198c263875f23f60d8416f80308147030c8dd84fd0126028c98483ff0256116a0ccc36906ca287a051c0c320e613f411691bb080a024c05181c51dfe1b6c37c875f025206641a584c52881028e06186db01261af4331843706ba028c0e240319d3e334c0188ecc842b0d9c46d417ba6221d7a061c4ff0126480c87140939dfe1c1c77f86db27621d7c2b08ee9018606d404987350e0605ec8b3835f042a3ba426581e6842b39b436d84fd0e3e0d740f38139098204d44688dbc82f7030c0da8ee91c21024e06181b5018649641f888e3083a0e3c39a87390e3e3ba40bd804d099a130409a8e11012609240178215089505ee2b08ee903cd030e1388ee902f6113450580c30362030c3818271089a0b1c73c8dcd1a8e41343af86f909fa1b6c2b18e25119a0bbc1708deb1d4226ac26084bf0bde012472a45ef9ca241e4416444d8db617bc061862f089917be39a80c30db6351c38f85ee8c5f1a5c7e8444d8e3e1d2a163c0c31dd20fc413887610856019c06d856103ca03d405282c6871718dc3208460858f13347d086c106be0b1c7d084c10d820b846d886ac84e33bfc061827121290bae39786b327d50b1e3af872103c6013407a8fa1098202948a342718e3e1b6c3a590d31525083e37093aa8187030c77f41eda01e2352061cee91c7e1be42b0820f0c5e4134988909524761ce427e86ed03da07540618e57020e24744d68271097e1fbc226427189ce1aac7d78b831ddd07b62b08459099607b2109c38b1c79083e2b08e3f0e061be477480e50dda084c02581d50186111484a810709ce1c7c39c820f1bd9084e37693b11c7e0fc437680e50ac21c0c37c8ee90ebe1c7c6f69267247607b409c84c1026a1ab43af8e6f0e72247427e82eb058e374410982709caf432498e84e69c7f3ba40e24e3d9c7a4f8c72b4e1183c6131c0f44ded87e211e43318c9c871b37b471f8e111cb20e344424cd39c9e4f8c7184225856a08947c7420fa20a334c107844a9dd3067c8714ebf88b2412431e863508b93aa62b084589cfb1c94883494383523272317d353237618bc4a14e6f86be1d7a736c3ff267e115a6fdcee90f7d373e6fd91751b9d2b1e5638e39159d397673682571cdd31261b68367160130c66188c4928ee317272dc1c502d6167c8c44be98b7616e431e863517d139460aa81491ca12e0e72d836706d62e0a72dcf8506c62f1a722c2651c8939267db86809c8f192c32889e69c8b0bcc1184e1381b64282704c6bd0e7d37fe0668e0a9be33c9c20a8df08dff0a6428e42df85be0e2499e91910dfd37f61f690c9275e473c35f88d09b771edc6dd83609beb05b42824de388ee12426ecc079068120b641692d31e42384a6eac389092136f67f283169b770d0c8274b0d91aa36ea50dc32d0f3625b22f1c5e31e0518563598614942f0de47664a138d2e1aa43538ca68bc73af42f18eea9423094c75f4a0b8a6a3bfa3a0c6bd0e8123360b391cf076243240158d9d05c204723a5c6bd0bdf0d7c71b424b8496176636b93f08a9b5144781442b87e211e21c5cea91e0e38f2154c0d90bb1092e154816722e645741548167049603dc0d2811d08561d6c0b386790a0a1234204838a88571b048bf86790ab215343a5850507ce10ac58680a308b510ae3218f9484971d5c15481670cf2092c8b793910717059c33c87210eb61bb437c8505091e123431e840708163e5c71b85e71e1d092e8bf875722ba0aa492481670cf21c842ac854d0e96311c38182010a0a470438383cd21660f9c15386f9071614d40de81bf08220ffc8258dcd1bb2116c71b91fd049603140428e711c92391c3c280af1bc50e2e8e082a702ce080487142a9a7da45742a685ef22fe47043838335054e0aa422483f108f210448c381ab035a36f46f191751c010aa68bf915d0bde42842a687570bde461c89a83ff035a06ac37c917f23820a9c8ae83350e0e1c0c24792d50e96156433c87212046116c09482a9033238240128661085608ac1798dcd1ce244ec6f1907b1c5237d400542a98e4204a40c4913d12b649041148e23005e0e2c35682a92182285c5098a1b1422282c2d786b120ae1c6c87745ef8a9a45748bf91c10e0e0cd415385ef08920fc423c841121c64a5c6ff45ef8a9a1be48bf91c1054e45743ab874b0ab21c848c3853507fe17bc964862d21a6515469a45ef8e4219e48ae85590a9a1d5c381870722fe0cd48e082a7230e3ef476292990a9a45748bf833523820a9c6e687570e061c8433c85590e0e461c7de84510bde37f429a8411119a38a484483df20f6375495e8eb09bab011401a87750eda1e643d1800b25260cb46ea8f8b1cb923366e68dfd119a39147378e7d1cb6372c782878526253ef629a91c1204646540e1841f220640e46e190df1ce21a147698dfd221238a483d83df21823ef28cac535082207046ffcdbd06f237548ba8dfea30f15348ae917f066a4704153870721c545fe3ad81949d87) (ReplayFast.packedGroup 6 0x28bc1b78a42994f329c7664d9394520da44ff43239b260c8a6c6c3cf07b23632190c0310495050609e8141005203fc1904e5982a6055c70c4e55973a0da45944dfb8db613ec88c4a118db61af470482250e1d1a4e12d8a1089c3138434986ab19f937b67448dfb1bd9394639293c08d271a4c34c84e09c7f00046608ce92506368a60cd15b18323eaa70fc56b1ced0d2e1a590271d0205440aa8e1e9c7b181c1ce4e1180222da24b4c36712d137f62b890369bf715b42b58e8680ef01e403b44a5894a48b26fcc565212a229256dc36d06d62b6a6f8cff9168537b678985711d1922062e086008c47120429c86228ce71c64339827511010e9e35f860d074d2bee1b68afa9b93372473084151cc537ae0088c208ce316c43388e729bb3065c579c36d06d62bca373c0111651090e373936f25ca0f14121400f8d7e003a6e9c011180126ee366853f13750a3e3288275051d182636c8607216d0f0633b83c10c122daa6dfc1eb20a607a26dec15f23e125a61b689689b6319dc99b4d93a5ae0ca25d2c36b174934f635b82a299a71b6435f920e8c6b374c20a8ea288c318d41f28460863f0af491940b7a17202dc76542c1863e0b02653c2531d79326e64c90e514b906660cc89f506c627ca62ac0bd002e0da478487968a43144c2904c1fa4da01fc6ec84788b87170c92b8c1984da1c42007c00f20110e1e1f5838697e71b7450c4b8387de3fda4c5d34f004a40b207cd36b01f248f2183c30713152d9e04680891b7d0aee15d8f869527129c1e984f68ff31ad415687f894a33cd472c84af1e59293e078919a94833bec77a856d1cf11bde37b86eb0d592866360920889eb125427a46b18d661ac435a8b6694170a2449c49bb8cd63f0a4d9c5af0e3a0ab49a18f4e935b1af490f49ab8e3a326a4cec4eb214521fe335887e931f11948004981a912474a4b1c2b5066e445436e93fe920b28dc51f839b146923de2fb922a89ff0cfc27f48e39e2a3a2c2b88f1091b73ce484b48d98a7611fc82048d197d60d9c63248cda17e3a82416c00107b60f3c6c947ef931e26ec1cd89848e97000401c816319ae01140a580f121191166025805108b1090e121802e8e5b03bc7724225853e089231bc3651409089698882248c2f0d9c1b689f48ac71cbc30b872c8aaf0db458344ff867a020a20ec13923f90dd6861885c844b00c42ab822506ba1d7c20e8374844b0894381875f1cde1cec7aa874a844b155c01884e9044a13fc2958f5489ff00c42fd8031264a15843b086370fdd089620e85fb0a6a158c2b082251e6e0d9c27f42259856315c23f82248aaf155c381875f1cde1cec1ae8bf30e9700c4416874b14f229c4543853b223e2d0c2d886cb1ff223045218a19055a25fa416cc2b10530d9c5e7474b80624c943a587ef86ce2faa3a5c0310e961d861b38be28e9714ec39cc5611df5155e018855723f60dd61ba8735950e1bb61b68a048dc330ac350c36b17350dd6130862f06ea0dac5d5437584c2158431b8ba706ea2cd231bc53b1e0118be5da85e586d22d222abc0310bca155c2fd45e5806217942fdca870bdf0d9c52145e5a13a00c42b185610bca30ac60f8f008bcb00c42f28be306ce315a2f2c03109d211fc2f282258d6643944598831093a04245fc86db06c62ed409c82248bcb0d9c1b68b0e844b0d8419b82251f6513fe5f584ff17f1158e6378c550ac23c0227fc53b17c5139e10b9196883b10747aa4125824a45ec88942a980960aa2262c3ff28a9112e0a78782886f19347dd8c98812719341808c9880630a7c01881ad006210dc39d875f0126434c34e86a7098a157ca01844a898b024c01884370c6a1cec3af869d098e1d52226d4550a69112e34e86a70d521a5c29185350d3a18f435386a30c5a139c0df81c128aa111450944379a9a024e01881b901250ed61e88d16872f0f44414438f86fe0f3c1dc41238ade07d2049c0930e061c2483a4093806206e41cb80931cfd02de12c825b1d620bf474a409389fa00c41c791c50246132c1cb84a3076a10ac06380db012602da20ec9b30a6902de6f08eeb1dce382c4ae80870f2a02da049c4cb098e0e2c26086db275e1afc6ce870d05b2024c8c98e111cfa37f21dac4fd00620e3c8e28397037e10846e284110246132c27f8e311bc23bac7738edf029e033c0248df9078e093c1da438f872e048c2638f01099600c40df84fd094610740e08f2b1c62053c01a8dcd071e10dc7798eeb0ade01240fa92d30f6e17ec97d44379e623cbc6f8856f075207d41be87b710264c3a20ecf0108220e3e718814f083a3bca091c031035a048a0f6c42d2639048e1cb8e7f072e00c427e8123238a07b2091c031024607046f041ed9bc2128c7278e6701e249ec3d2901911aa104421580db071d048e73f84a31cce3bcc7278149293a03c4091846503d910762b78dfa880f03c493d440587fe29021cbd311072d0f0e48285e511ed0e5e018873b0ebd0e3e8b48e0a85830b04191400581a20012038c0d300e1028e0a780a28697053c60c42ef82ae2672170c25122f90b7e371913c858f166c46c429b8db6258a138c55d0d410926203838e845b0d6469e42138d86439a0bdc561249904ae067839682271c6c1e140c38d6a450a051c0cf26fd024e38084ff13020c4ca1e403180621c1c77f40319dfe1b6c018817b0e3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45429985b90b6e002434e86970e76260438541158012025408a81c3085214d435486970d4e1a742918095130635ea08ac0090d3a1a5c2e181c10fde00246a4809500020294382817f131a104408a8d0319ba356c6848c7507b24c4c1d7948e822b10443828001072204546d98d81075e21cc2b68ce7191204ac0218d7d088a32a2439c0011986369467588731919045620887050c7e1aa42dc85bd06ae0d84164833705ca491468e84411afa03dc08a812b19bd0456000839118ee320c6398c85022a323a4c6c69d0d4e1aa434b85350a46260e2ac875e90e7125460d47ef8012495c342cc790001029665a8009812a00041c88d97001210c493880a507033a2400085b70fde51740758cab1b45029671f8009814a0254004925f250e14542c28001072218f43168d30801302941c081ab00110e060d680a4864f4acc63a40a5870202942c29287012a00041c8863d0c7e1aa4316873b0ebe0c9c2264381870232ca2aec001072218b42de82671a6d0e06052809500020e4431e86a70c7e1aa431694550e7614d43af93db064f15741ab8361066e06620bfc4f919e9029692f8cb324be36a204ac6a9012a02940bf94a50c2201f4134832726ae069417a432782fe529404a861100d61a5c34e870f0b2a1d7405286a91eb60e0419394a119290c9e0bf94a5012a184434b869d0e1e1654131824f0ad2058c93a8cc907ca03dc193417f812a1a7434b85c3012a05fc0b280a526ae0cdc0d38d2124ea0f9407b814d291616e42de924525124a2c2b481a30d06331c3828d1d0d0920b66ac813c82ff025492b817e864f3524342417f864e025466387050eba352405285690b7216f40bf81cd09ba0d8419f833705ca491467a8d1d1a42000401c816324ea0f946be882d25a505fe6638705012a16241938d49014a15a400080390d3a1a9c35185b70b7216f434b94a102c649d41f28d7d105a33444c182671c364ab4164924502fe1dd44398799197e002c66a4983814a528404a927507ca20b40d48bb689bb3a047464327812a1a742db85b90d2e32da09ec0010b6e260c4c6839b133d029604a869d0d4e1aa434b813d19de1c3ca5286110b121654035826304d235c40dd8cfb0232029422284dd22d61b1c1934cfb8c2209a47d0832699df02546638595027a33bc0e482e70eba33de1b0863f0d520d5a677ccc7012a165409e8ce3837635c2663c095196b1a742db85b90d2e32d2379c1e511d104f604a85690d3a1a5c09e86f30e1d04f604a869d0b6e16e434b813d038a32de2ca8cb58e16404c84d46f38b2a38fa0c9c0e1016504f62b48e3f038232ca07bcd8d0001025604a94a5027a51f469a40959b2e15a42dc85bd012a05949458d11032603dca4581a71b7216942d6811d0e0a0cdc9228cf71a3a4a246774193827a025468885690c7e1aa41aa86f30eb6320419b819292eb02948a78d348de704f46888095251615a42dc85bd0b56320419b924519ee05346648cb702c61a7434b870b1b2e000401c85b90b763fb465a884709461bcc9698d03198e25d467f4c819f420534000839119f6358c640878319c5344609e8095037a35c267bd2950d8d33be0a68684996f347c1288d2e812b04f42b480950013365c0008d6d1ad232040048cba812b33bc0008391027a15a40d58431012932ae8188cc0976f058c00083911aee32ec68a8ccf176e09646554095812a45146db80eb196d33be09e8569196532de0008d6d206232ea659c0011ada32ec9418ce298f3350c8aa8cb6827b04f40d28c79294a524c6594cb59b2e000401c8dc0996704f463c94a5037e1694a5b925119660c9c07a9295027d32ce354916a98f304f473b8d970ad216e42de870525160b9c0df8fa125ae05340b18d1d19921a120a6d0f502991a16000803925a6341217cccf719de340a09ecd970ad235fc09e81ad1d1104f62b48d7f0d0a32d4a5294611b2e34ac73b8d490eba04f49ce8c79008e0be46cb800100724b4a342cd970002340c6808d29196504f6a52948d24a246a409e42f984a60944688413d8d525294a3082f906c2365c69594a51a92000401c863f06b24bb493794931a4a454463c80470d0a361c09e84a31b834e2c74a8d028d0b1a146cbc00107ae0f646cb4d7f838235fa65ace770eb61d7465a8dc1038a3a1c746819392d2064a746c359070201ac03483409d0f0cdc1b08e818d3a1aa482d83809b8332d46bfc1a90ad238fa65ace770e0a1d742b4829f1969352694e92a09a57000427c8dc11a063404694c00918e924160c980010b6e0d9c4824cb5838200041c88d7f007216e42de8dcd1d1a49146a48c79008e32d46818cb31ab63a1a65ac5b90b7a491463c8047000200e47404c79800231e46958d29001232d274ac00100721dd49c590191b2e339c4958c889d1b06b431f86a9066e0d5c1b04e898002368c6cc8cc10012322a743c1531f3d1a1600080390d0a33d49448e81a53a4b4a73bc5ad037e16b42b48da9838200046d483d9000236a46cf8cc5001232426adc0010722494a698c73b08991d2e13493fc864f058c00085b90b76368c6748d1b1ab6335c1ec8257064e03c43d4874b2336128c3798d8e99ef05640ab8cf69a4b3494698414d9a0605346634cc9808e01146644e6f87c23b42736cc491cc72c741b28bc69cb71ba450c84d11f21136626c86c686df) (ReplayFast.packedGroup 6 0x203686c816914b91fd62978a5314c214c43fa85370b56118c54486591f9a22d44358a87274e28223faca610a624364544470d8e1a261a3f7d49d1bc11f0610f80188eb31c7c32f800e8e97193c32e8ad68e1b14dca0a470b9b1226da000c0011cb51bde0008e508de300046de42e380020b8a356c00117e51aa600086f68d4f000450c46a3800248f207cc00101f11a7600089ac8d2f000473e468d80024bf2343c00123e11a160008f608c8f000480a40998002026231fc0011c6d18f60008e248c5b0004711461d8002224209dc0010275115600084548c3700048c94611800236aa302c0012879170e00087c0861b00041864433800210ca094c001025116f6000927885db000417641ff800207fa26dc00109b516ee00091ee8b7300044a945b78002487a2c2c00123ed107e000841e8b030004378409d800202722aec0011f2d133e00084ce8a470004323452180021ab227cc66b086d13d61bf83b889bb17dc273446188c222b47a28b5b14c51186a0491b30d662d9221fc36b151510ee1b689d4886320ac302441b94a60f964fb837314690eee1b38a3a875f000415b923d12b50e1e0088e5487030044530432784b2220217cc521115d0a4e35c89b283a3074450842418eb251fa116c0e7207d0896064824083a31d746fd417f88360e1a0b4c8bb0d0e3f9a0b2c0431d75058e360822c829b2d4c2b3413d8c9e1a32095c1570075046630e861a820f1adc7be40f78dba10fa04ac3d30775006635b8f6a800b039c1f88d2c8003025407b8019000a0024000859d091d000607b8009020e0064028804d00da001400083910862402c09e858719b1041e07b801900a2013c02680050d5216dc2dc81b3020e1c1c38192ab03723e1c7e48d55129625344a08cf103a2336a083c12b1af503de00c8051009a001400080f7020e04640d78da31b1e335c27a8cc08233041c0008391003218f431684390231041e00281b9003201b408394a5116234d208cc04d00a2526c4164107800a06e40d986a9003201ac2de85b7045601a402680011ef60bfc6b68cbb0b02333a00cc019012b0a7c69a4019800a00640b58009012a1674a4b409580320024002816b0d3a1a5c08380950e1a167c0da819f036206541008be90d3a1a8c0a64095803200147e98094820f0064002882702310066002869d0d2e058c0b2871120e205a42d09203036a00640d8869d0c7a18fc2de9067139e041c68394b303ae11820b2c00502c6039400083910d3a18b434b83f311061c3c0dc85a1036a32720b1c005036204640b18005037200041c88431220216dc0da8da31b5a36646458cc11b06105424a8bfc82c751f408c414d83b2075c509412b8372001208cc0050372351a002c29f000a34d2052c1952385001614f8d47037e0012004c4fb0449001600280090b1e089405280e72385029600280090b1e08941258d4d0e760014004858f0ebd0026002869d0d2e0024052870d0b22089408c824b0009046605280050d3a1a5c0048cbd0e1902960028119035a029208cc5b70b721d2a052c009000a1c0c08c85b90b7604ac1128be1014a00046858d9f1a3e33146768d5f04ae2034149412b8232001438183f50d3a1a5c281857b055207040008d0b1b3e36d46588c9107ae10543fa4119800a1c0c6a64009835a0014004858f07e204561128df48013001438492550e0e16e42dd8009044a2f846be81c1022a365468e80010072342c6cf8cc519da32440a79028822b001404ac7071a99002600284fb0af62fa2002c115001206940024009822a04640028009294a025400083910c5a06b409592708233001400494a5012a1aa408c8f8724de35544a48019142904660028009012a06b4a528001072218b408c812b8c220fcc03c8942823300041c88d9708620e02002c009294a046464380051a8d046600494a528fa34d4095800524e2002417c81188257001493881bb1c7d02966ca8d26800b029469a81bf000a045669a80a5801251f4a52400580121a5c34e870f0e760014a5286110d523d6c67b4005801252940e0946128fa002417c800102fe34943428327014a34046ad8004814b000405284151a7d02966928d9700020e4494292af23fe001a004c009014a069408a8d70814b04541d781c9022a0294004928b02ca0b9c7d0811d24ea03ac1f28d7d02561c1407b814d02c6368c68d8dad19ae363c35787a923350ebe08a8ce3001104ae6d78115801202940df83ae814b002405281a51ae200240d380a58012029408a927103920b9c7d0814d023300046828d9919d242146454115801204540df8584822b00041c8863d0c5a029421a8009012a06fc9528c81067a04644ba40a5814a045468240a59b2e00249458095000200e42db84f9014a1c1408a92711b46346c6d6815704b217044dc92d2822b06f400440a5801206f46d7400982563414052812b022a00246a480950876073405287050aba02540048115025602946a4843b294249d41f280f70e0a2eda21dc001072218f431681a9087210ec3ab946f123a0064482443ba4aa13e426e870506c2000401c85b90b7a0b2419f8337248a348468e927519920f9407b87750f3200046d18cc10876335a1d7d2571a6904ae0049257022a06b469a4115822a04ac34e869718320712095cd47022b1a5c08a80090d3a170c69a4115812a)) (q (ReplayFast.packedGroup 6 0x79a24ecb9d172a1acca158fcd116620c424c8aff130e10549af8aa483fb06041258725068613a46048ba9186a30848ac86b32812435c4598c5110621afc24e81091b7e150c0f3916716e61a1c196810d0dea07f21dfc36b0cd625043599409115a3d14579940106da2bc21c9c52701e613ec13b824b04d213a438b83930a5e0dac5398a5314d629847d290d71f9a11fc359816f150222cc88587e9143a0cb4155913f05a64c3454143938a5e28cc335889d128109de0798527072609dc37080f30a4e0e4c27d8277077e2bec62243bf81e6149c1c982770dfe17947a683be8dff2ed47a68ba6872713ec1508a5d14e222ec543426985422414293852f01e615ec496826906d6231c27d836b0e1e193427487170d6650ac1b1897b178e2f6c4bb83f90daa50247d290d7116622b40b78bf103ce20c441d82b3023e4e7c24c84bb01d60e4c1d98769217a023c37f426992d209a24a0cb8d1732327c5cb492d89f624b44a0836317f125061b5892d976a2e6c5d08b93174e1acc650490585424aa245dcf4d14d122765138f4d144921ce36e86c10d1a258a416c1bf1f7120ae8648d9c8c532c745b18c0f244e2ae22ead0f924463e1a2abd48115fd13e61b58a2681e70a8404940c38b6218a2049c5310126030c079902506da2c42079c0c3012614c480d8bfa8187024c2938531018631641b68b368187024c29880c318de0db45a340c381e61c9404985310a5e030c97682bd0a8609841398633050613e42ab836d1635155e33583f9215a0db459744f9985a3054a418b8115b24014635845d8dba4e6c2ea8d9c818714c404992e70a620db41b58afc8127149c061809318ae0efe293838786da2cd2049c0c30a4e024c0bc838186ce155a0bccbe501d30d9459c4093870e030c07985270a5e060497685431fae18cc31d864505060e040df81c101260db458c409389f219ac04983df08c617dc14f8dcd1fc2098439283430a9e03a422e845703ce361c98e802f1b8a372436e800f077e05e41178bc306da1ecc05b834b125a1de2389c36d16410e1e061838701e51c3e5f2836317510e1e293852f15e60e066048c211bd63f3445a886b167219349d38463200d030e079852f01860e1c1c093250e1e0d9c5e2470f90521c3c7d2816f26c51c3e7a6867d97b20dcc5964381870e14bc1c0867d18911c3658b8365177519f607980c3070e0e0433e8fa502de4d8c1b3866b193e0db4582467d86ce1c321e2cbc906ca2c7a1c0c3870a5e398c0618387118e0e040088fcd0dba22d443588230c9a16ac23184f3073622ec389870f0bee1afc33e866d16810e1e06180f30a5e06041308fd7037e2adc1c390eb078a1cbc4568f5f10562ffc7a68c0490573d0c29f87f586da2cb21e2c29f1856304ca3f8fcd21b222d429b88230b56118c279839128690e1e06180f325da0a7c2978ab703023f5c0e081bf04e609842b483870cd6326445a88ad1e8a500427c809308c60f7c6e683c51ce61bb61b68b16878b35046798e5900750e1e06180f325da0a7c2978ab703023f5c0e081bf0506191431d82731fc2149c298905d0ad2153c0f381e9026604b4017838708c616542228473049e0f14359872b116a22cc43588311c76378477c8e7f0c263bac06783e11cb2012496943c591222ca21c3c5ab1ba644ac1fc88ad0532115c1e29484818714c4297852701e6030c1c389690dd91c361b68b028ddb14c4297852701e6030c1c38011118d0e1e1c38afb28fd0e1e1c385ef20ba0dac376836d15d91bb63599409115a22cc45a886b1e9a11fc326818107f225041b5836d15e22be488f85f7195e2a2a2f7c36b06da2bba27fcbf906c62ed2061c0c315f618ba238c35926a107f671a8e691bca448c74140c38a5e030c4b488c71cc607f4134d355171507f6a4086b303f9030e32680f30a5e17bc35980c31e9a502445a886b04d20dac5768b8f274e118c7e542698d66502445a886b0cd619340b485371f5a16aa061c52f01864e5a0fec70d21b1030e29780f30bde1acc2a781fd0b56118c13480c3130e2bfa061c54f0b56118c0fe91bd0d66261c1fc864d15d246cc19682ab116a030c41193c31df109a623882b706b213fc7c382f50e26046c13484728bdf17bc2a781fd0b5646f423186ed06d62e32376c6ed06d62bbc5a786b5130d1bb61ac8edc8bdf2ca48ee854f0b5617ae231809287cb4c040d6912481e70a8407943c397720d9458a43818a6e4362079c38101e6149ca21438181e6149c53940f38a4e14c429787f50afe16541c086ed120a0f94415905d0ad217bc95380f309163d34104ca3906ca27ea079cfcd116a21d441188ad11663e947a683c301e617ac28e40f3906237cc32c83f90d6611fc2d886cb053222741b3808f041203cc0ba87690f660e4c4228499093e50c40a984f690570d9c51b46ed8a620e0441683810a4e14c482e852f105621cc3768fcd115a22cc7d2816f0cb20fe47a686b308fe19ac4a091710bee0db4a0849418b621b2c14c889d04e64dd2245c677219648841e4946909162ac21c0c3810fe924165228373140d22ee19d833908e522c61b289f8915f40cc52348918cda024a440c6d91a892036303940c8feb14bc3fa880d10e70db44fb480d8a622034416c36d140d203632c880d0a6e16ac231882b1f9a22d443586ed0cd61a02415c36d13f1) (ReplayFast.packedGroup 6 0x272c75e80470a3639fc2ef8ef301a6093c2f1809b25a615bc2b88f011df2130c6fa45e380f201ac040814902ae053c7278ef91c6203d45e1924a8bbf0454040809b238a3bfa2ddc1a31ccd08e604d9258840b3c0c04d83df07b63bcc92c8ee6822b3b3428d8e7f1bc2099c74f803700f2020403e89cb1d7a08141378f03049e16ec7058239022a393c0f08f010bf6177c2f145fb87be0f5477985e5888a3baa2f1c5bb1c16033c75e80470eda4b4c3e6856f06d208ec77984450bc5106e0ab83e10ada4b4a08ac24f00f2020403e89cb04de099c74f8ebd040a00dc28d8e7f1bc216ec70580cf1e06052418881151df24b1c3d48127083612ac73381df1e010456040809b022a3b7211cc51b1cfe378406782671d3e00dc03c808100fa272c75e8205008e09bc781824f0136354411c8e4f02920c4411b87cd0fa61db43d583e107b64a4c77c8ee711ba38c211cc51b1cfe378411c85df829e1756718850d9fb23b7211cc24f00f2020403e89cb04de099c74f8ebd040a00dc28d8e7f0b76382c0ed8e6703c23c040678f03013608e43dd878503ea23542b6856f08223be42158ef28473011c3e88779236a08dc11c83e11dd60bfc2ef850d1df116ee0678ebd008e3c0c043829701721e3c3e891f504720bfc18885df0bc6393c2868ef902ae506a2d5caf3264d12de26082ec89630fcc7fb409b9dfe026c08bd0431cfd026e2b484b71cce06ac0d38de11c62026c0518e0a813712c425b8e6703de045c727809b22ae44a4709903c896f12dc25a8e30896f14bc2d584b1062614c42b484b70b9d16ae06780cb1bc215ee8b38e0a896f12dc6f0855783823b7225bc1f50f6e1ebc07782c9021205bc0f780a7011212dc0e144b18a62045c72785690962076c73384b51c62053c0778edd0382378406780890b9e07d41648dba896f05d41a18360896312c425ac1bf1db912c6705832f1cce032c2b48e31029e12da197c1ad1db9045e28d8eff022e3bcc2c78ef90afa3c042558e7f029215a41978e3101da407c3d187b703ea0174425432f834e06f43f78e66822f045c77f81bd1bc2045c28d8e7f01a6052477f856903ea1edc3dc87a3203212c498b80af1dce104498e8eeb096a3c04479832e896b3bfc0d3857b1cce293c77c44b19dfe0224197c1a71ccd045e28d8e7f01a63bfc0a485691a9e352c71880ed022e37840fa8f9b0f6e1ee43c587a30f3249ec949800b08fa1b5415586bb0efa20bc97f8e0b009603cc274849907ae10543df41179c6203b428d8e7f01a63bfc2b48d4f1a9616ac77c857b1e02155c8d585cf0f6e46c447992c51f361e2c25884b51dd60aac35d83e70efa20bc24c8117049e0cbc766816d11de14622abc5571dfd16ae28d8e7f08c63bfc2b484e90b5611842abc1ab1ccd118606991ab0f6e46c43c584af08c23baa28dd0431dfd14668b08e0a88c311442308e0a8a0706ec76e4501a0a21eda25fd2051d3d12f606980cb1de60f1c70544bb87a212762288eea862735440ab81550292053c77c8ecd1c9e38c487c80f524920c64189869509821482243c1ab1dfd11866ff916088bb00245eb444b897e121c25e800909f6115c31883ff0e7e14d40048f1a883703c4188812082cb00cc0b243cb8d4e0ad47f843c58cf24d2428c851a878716ec7cc43bf89f6092a0fec25f03f90e4e832868c870303cc2d242c18cb6424c45c828c842b085448342b3809a41aa154d31d1cae13f426f42839fea09a413bd3bf147909a63ab8892849b093461286d727622962126c36d164505a632887dd10d605a2122cf7313cd049676e914f1f56383c0928de884874dbc028824282871d141b5836d1cda0d744fb8fdf15d9024e04985a481ff050c07f85d484131bb460386d70e1a3f5452541ff86ce3022060d1cb018107f6836824482d324ec0a0c2170425047e9d49311079503064b48556811f15a407985910af6163c047811f0a5e149c0608725057a06042a192ed1fbe18cc14181bf03820a7c22e93af1c623bcc7338e7f1dce504c6f040c19fd2140c28084fb09d205040b488c70d6650aca0488b3106212640bc8e630d660e6c0608987082a4d7c1b28ab281833e940b786dd16821afc0f480c105522f0c83a41698cd60e040b4836d1e9a0d9c58241698786327c1e241419fd24c943b0867d1e9a20a208fc0f30b1e16442b4811f26a20d0c0df81ad03820a7c6e68e311bc2399c73f814f011203bc7f7411f8a5e023c079850309f6163c2bd85910282047c0de88a525be00ac8e780231f421b7416081ff1926106a08fc5690b2215ec27d85030a4e050445285fb115e05a408f8f1c82d306b40e0811f08c23a4c7208e6b1bde05a4225411f94aa047c10441418e4e050492491fc82833ecc19b82b50dba449c7ad91fd105a1f8c0a0411f9e9a0eea047c0f309f609dc12585270a5e0efc72a80f309d213ec13482770496149c1c985910af61404281852f077e1c94359942b011e301c7e688b3106212641cd8c410d7e17949cf8687005600a42c286d925d2310c126829f0bc5023e07984fb04ee092c274857b0a0609a429383930b2214bc1df942b0d6615a42c781fd093a0604326872506861c5c36a8e27281222d445988ad106220ec1598499285a179408f939f09763fac075858506fe0a7c7818e671de6352c33d85090ed2023c43e45e58302))) (q (q (ReplayFast.packedGroup 6 0x1c77c809b022a01fc28241198f0a04643d3854c825738c4090816f000e3be40f7800d013635440b0816d1d9a04ac0bbc05d02de001c77c83f107ea0f9c7798f031dd6429481a878482db058437a870107261814260861a8257141400481c28243001c77c83ed013604546fa8a168233286c3c24115800e06ac77c405d801a033c0658de12532382a003cedd03c6378406780911cce001c77f81bf1c6201742b88ef3022a4b8c3cb878b0892146208ac4e9286a13ac2778421263a11241f58eeb1c160ea41be80b5a3da458202ece3101de022406780070a6e13a400683131a9e352c7cd85cf03ea1e0c93f80b5092e124c3db87bb0cba3bac3d7884507a605d40bb84f704f20ab41fc84ad0232427a003c00d000e128c78084ab1c9e49242538eeb0ada13a402e8de1016a099a02ecf010ada003418980070946129c775805d03ea1ee43cc84ab1c9e492471884e9090e399c971943503da3bfa02ec0d301963bcc2228e0a800f3c042b6800d0626001c77583d3025613dc06980cf10823bcc6f088130472257477340079e0215b477f8007065e399a003c4b51c6213a407780b51bc2001c02e80d320c63bcc11c9434800f13a425a80b51bc238c4077812b1f36018ca1a8007263902d671880ef001a0c4c06787831f36104498e9434801b003470581211de6111405a8ef90616393c0068e0b02da399c0ef8f010956146c73f856d022a378406782371dd505b60068e0b02423bcc28d8e7f022a378405a8ef90616393c2228eeb095e52742b684491e01048605a8ef90616393c0068e0b0a3639fc0b68e671bfa0dfc090416d816a3be41ee851b1cfe15c408a8de1019e0c2c727800d1c16077c78084ab0255045605a8ef90a3639fc08a8ef30ae205b208ac00d1c16045405a8ef90616393c25785e482db04540068e0b016a3be41858e4f09563c040ef8e670a36118473f4115816a3be428d8e7f0616393c0a4816d0f461edc08a800d1c1605b43d4881704721114773895d1dd505b61858e4f0a3639fc44284070b7638c2090c4af093a3c0208acef301a645da05ac51b1cfe0c2c7278149001a382c0d281151de615bc77f8f0103be399c078816d0f4a04841028de101123b741b181bf02fa02d43d9416d9dfe05b40de816d2032003470581a50a3639fc08a8ef30ade3c040ef809b1aa242941bc84c282db1ec43cc90190616393c0068e0b034a146c73f81151de615bc78081df1cce03c42748e3125c625b435d82051bc202242a9892b115605da08ac51b001a382c08a83c702da41d20d2c30b1c9e00347058115034a3bcc1e3816702da38c476684030a3639fc3d187b71dba09bc06781e31bc109be1858e4f0a3646ac73f41a58a3639fc1858e4f0292034c0d28e3104de0c2c72781a51c62146c73f80d306f23b340b683411e02052404d84b31dd607d41f3850086830c2c727851b1cfe034c0a48045001a382c08a81df0976399c8d58379258a1ef476682ff06221c2475e8f030d5e12fa0d2c51b1cfe034c1858e4f02920034705809b1aa2069478081df06f23b3446e81f50f72406428190a4834b0d040d28e668683059c28d8e7f0616393c0a4809b06823784a4e8783094610546238ee686830c2c727800d1c16146c73f811501aa23bc31c83ed1dd63b9c259805308be101a185c5d5001a382c0f08f010a3639fc04d81090616034c0678ef31bc208e41a08ef9286a15b412643418a3639fc08a816109790c2e185800d1c16146c73f814f03c23c0408a81f520ea15b42b7815f1df20f1c779430b8a3639fc0a78109001a382c0f08f0103b6399c3dc87bb0f322114971830b1df250d42b68eff15263bac98e8411085a1e0c6f0430b801a382c0ed851b1cfe406408a809b02c20f1c7798edd001214141f690a503c7070477f400d801a099a0d2c1a51db902ee05d8540801b143428d8e7f1212078c7278e310a3639fc0a7800d26f60b2428d811520ea0a5c0af8ebd062a0d020f1c51b1cfe023406581e30ec61eda0f1ce310a3639fc0a7808d019607d494680b58a3639fc718814f01361e6c3d392e326f6101c2a684eb05920cb425182ff1df23b340b6926d0a0900360b7851b016a078c286800d0a3639fc244878f0f3638c40a7937b059241d4172c15f260d08de1e9812a83d30c2c2a6400d8a3639fc0468489001a14343c687b11c6203bc1d1400d9d7a146c73f84890f1e1f443d385d11d3e1534727834503d2003407782371c620b9465343458a3639fc244878f0f4e153472787d10ba23a7c0a781551c623b34172c2e91f4107a628d8e7f09121e343d8808d0f1e1f4475e85d11d3e05dc0ba87a70a9a393c80c879b02de02d40f4853720ea0de476e834505ca3e8471892e326f611fc35d8eff05a607043f38de11ebe3d0c46a454d82924592261c8dd1d990dfe255856b206d09be80e901e84cf399c0488edc800f1044214842d037a3bcc77394351c62034c7708006840b155c77f4115822a0cac28d90748357002476e411580fa01e40408ecd1396099c1378ebd1e06146c73f8115040a177c2618eeb0356104477f842d1dce15341bf839f100e204c8ce41ab9de609bc10282671d3e01e4040807d13963af477f824f0356399c2bd814f037a38c22bdc0d3006e011c3b6878b234a15ea261cecd04de045410282671d3e00dc03c808100fa) (ReplayFast.packedGroup 6 0x13ac84e8a2100a341fc232884c809f13b40f88574809b27cc33682a1022e013c510804d13b209d44348437116a17dc3ee87e526b20a3c119834c809f11944c386b314450136516866913b221a421b88b50bee38543ee81370d7e0e9c46483a5042e0c5a025ce7b04de39d2010c66b1c91007e29e874517ea37c200ec64b2779006e1ba8572801b007400d81eb001a007c01081fb11d10086025804d0de5007e00d801d001a153c474400d8352006c006859b0b120aca00ec04f003e006c0f5806d035200742cb853100a1007600d81a908da013c0f58069003a019c010811d123e006c0d485a104cd019e00d81a9009e007c03681eb00a216742d0824880a3012c02681e5120223947a688ec809f006c0d485890b0615f4124401f803607ac1a3401b80ce006c299946f0351006e0f58067003601b41b58367219a256200dc01b022e07ac033801b00d206a4901804f00da01ac365866f08c6007c47288ed0a76014427484eb056623a200fc1eb00ce006c03481a92406013c036806b0e3e1d1423185370ace3fe446287710ae613a400f406b80d2007429581ed023a071448b869f21a9013e00d804f11f101467ab87488037019c9e881eb0352006c91d404f80a2013c33b80be80cf01ac033829d00da1d143af800683db06a41cc946e80433c5c8d7401f80a20134271836b0042235a00dc447087a51bc38f801b003e198c143852283d701b448881810e8a0db410a406d801a08d40d4946f03d60bd4006806d056651cc0048a6680db07ac4cc806d136a0b0c17a89bf134e123c29c84eb1e6607b429989d280db0bd40f581a900d2019c035806d08f24eec97742f5835207ac16180670036007c036847907fe111c0f689d30e3e14cc3318523123a0a1a0f6c1eb139a193433481eb0352118c4cc830124c507ae00681eb035207b42b284630eae2404469889111f907ae026804b001a06a42d0858903d6004447242679e2e50ea0bbc65502ed0926028804d14a106a60d4800c842b24f41b38920836b09d433841a9842a06a4393875f00a2012c3a784590e9a06a40da853700a2012c47688e508b643641ff88e0836b06a43938266825746cc35a82ab0c45008600d80210d3e04aa0d4c2f50eae06a44e6836d126d06a622c82150eae06a435e89bf0cd609244d481b51f5226141fc90ad1336158408b41b5937e0d741b3897283531d5c0da81a8854b222ca1041a98d7a0a940d482f6854b116410a824900960144033806b136a0c2c75489a70626262429982a51ddd0c4e6c283128617092418585668627193c9d3893c861701a4033806b00da158497742f788b214dc033804f0036012c035866b054e02cc7038eb71bb645d4a10888b1e8a2fd47fc829712663f3c49441b58eae119435e81a9028626220d4c04b00a2244c2998fa912464d4c0da81a9280d0bd617a826712010bd610a875e8493156c491421588b2092411a85370eba08544e482f51362151c47e42f59ff222fc3948994842b08542a78900842b193429b8ff9118621ac337867f0a6e3fe445f876f23661d14028804b0bee17e42a7891305ea01440338643221a085217ac01f00d6252c35f9314846b1d6c11a424988b21d6c3ae82c3049227142a28549135e26847a689928493014402782488587014402789c7049319dc87e4235802226620e8c6d3046906ae3ab817b077e0c849a8417b8dae1d5c88c41378cc20e7208cc4fb0dca19dc9c2911f07ea3f3c13181371846058404187150dfa1c0c0d581d108de0f1c7ac91f90716092420585850232160411c802f058605ea0e8c457253619043024137a23e0fd47e782630dca19dc9c28715026e0c2c041870303561c2400484c10d561a9434c84a305ee11bc1e380e1260a07447c4853505ea18fc1c6430b8982418217bc699089509de88f8fcf04c60acc0988473091509be2b78e1e84cf0a846fc42398d82179c29042379db23b542b68e70840b17e469e41ed8096014422c947128dd078e23283f904fd077e2328f5283570f2485e41a58dae447c125871082fb24bc290417788fe0fe4843416d8a76214c461868b0a1503ee36090991aae0d6417b85430e4a21cc19b8359224e1c9435680fb222a1b7417b86c1057a42646cd8633050a1a342eb8325071238f412e412b8dd25264308404180821cf2090c27502d104661e184cd21d1045e13b811704d204640908a78822f09344788a7d14f2045c1ae88890d7a29b47d48a4d1376299436d836b14520af467241198232045c53e41198dae27941ac8a1514f609343598717227222cc3f4811914520aac196916d128e085c53a92cd0d7e29dc2d886d3227e4ca44bf847b14ca29b434b8554823329ec4f2824d227222b47af88b50fba1b5c1ac8a1514f204ac08c853725a104ae15e835713fe18cc03791db119217dc2738a748243045c53e8a7b049a1acca0488ad1ebe364c9808fd70a6e04660b7818d222229b208bc745022b1d7c088c29f000d026e07e90dc8123174c49a82e280ff03d409f9011096d01764758110801b019c03582a5000f3bfc08b8edd000e024473340079dba078c28681211bc202240b780071df200341898e3101de04ac727805d00fe0fc477990a50f0a1e043d384c880ff001c77c809b022a37d202ececd1c62378402e812b1c9e048408c9313082205bc8528ef302ee)) (q (ReplayFast.packedGroup 6 0x21bc438816f014e209441a87e10fda105c4b7922722da04245a5835d23c2072c11785310c6a2eb4229869c807b00f41038b1d208a2ae201ec21b040e1ae42d7871b07f2107423f883f0736259c48688a705462e1c433886f08ca3d7c41a934712de0224085944f086e129c25483830efa0ab41578769137a274401e897a886f1074103821b08fe24345c386b907f20a8c23283dd114e21bc41a843d09ee2014420441d8436081c28383af185a01bc594421b840e086c20e8c2d28ca2af220ec21b0a0e0ebe04988c68437304c23f82070d7216bc38d83f912ce24344538b870546219c43783dd0ad63d7c41a934712de10f4044810b0436211c3da84f7095250fc0ba42418482168a110c27902e9086e068881908d5081e2df8b6312aa25445b483f907363c3423f841d086e14dc1038967114e2e1c15180d110ce21bc27483dd08c63d7c41a934712de10f4044937b0f3a1e1c7f680ad049e086c118824f07022f3474e92111d31081e5b1841d16d2081c2df8f0d116a195450e8fcd075e2e02103cb690caa0e6c1fc8d89104644dc20b913304b20344110808b05121f1c103422184422da221ec47f073625bc0a98498886f19545b4839b07f225444aa88a1121a428c5fb885310a209641f088231062105c899896f01a2054c3ba87c5040e088649c8b7e840f081c1448220883b2da420e8b630b7e3c340bb826984d22dfa20ecb6316d22ddc2df8f0d07360fe42758b6d083a15ac2e285f7223e2df42fc8b7e883b2ddc5b48b631f4e2dfa1d7cb6907360fe42988e1103f60df429b88a12146214c274882326ce16b21bec5a70b5213a4231817686ab09e4802434f88fe09e415683490ff62154288426996ee11945b1413d86da2c9a049c09304d230ac52e93d10d41024e205841d0792024c613866b13ce1af4592811104ea1d74126853b027a0d3a049c6bd0792024c01e824d06160d3e23c8458861719ac1fc843702d9024ea2b8487157a024c328865f0d7a0f241ae8fa923c2300498c92cf07f211941c883850712105c2db8825217a225461486692841024e1e4835b056e1224049824d069e0c2c1be8355183a09cc29c8b290cda10f2185c35b03163dcc32f871f073206140c481a70616256c1d783891bbd10f609e839918010d3e1ad8093049a0adc335853b069e17bc139813d073210f2244c3c9083a0adc1ad8c270cd600f4126853b091205bc1aa8273027a0e6422c4489856e0d6c360887f182e1b6c0f8441d883a121e01e824c883b102c1e4841d157a0a7c0888b290cda09d42418c0107322af433685bf0e3e51d45b492270fb61f8440888971e9e4f3c492839108c64384823873b0205120e32585af0e360fe495b942088f30d747d4441d86da27e49e885ee85a329bc29d81168517436451b41bb961e06ec58289f505165134583428b851606ec58289f509062c4c20e8968851711e45848483162614ec3358add05a22c44145853316022c0c7d383f908ca2c2c47d816c85a311e45848483162614ec0dd8b0513ea1ad465285610d9e1b2c28e871515d50a2e23c8b0909062c4c29d81bb160a27d414f87388377120c58986cd08f22c245878bf5118622fc3ee886b109e1dbc2438b07090241fc58081bb1622498c58141bb89062c4c587866b0e321af47d483990a662a3414f8add279e118c8af80a703764bd41458e2f0c4a0b44166889a890f27d40c184871f7e2c42243c48308f24344088447988f22c44242c75d022111e64fa81fb090e2c145878483162619ac27d89f50a9e0e042318485116a21ac23c448789062c4c4fa81fb011e121c5838f4d1605121e0c19368890b2c0c35990931519120ea2489f488f34f3c5464475a74e2ce2239c14318190a061268c5d12be303213ec64f08ca4e9c446884f0cda0fe409e8f430a1e09f41408483090a1da218cc2b50d82492434683191f0d11be37486a688c315a4a358c570a72311222fc1431825116e2ae811c88b32c5422c836d18011166a248a4888af0d7410a444b86b20c5a223c6c1056e07b4a2d443da7a2292221bc3f908ca23ea113c60f044e465a216c7570e810f261e487131841102e3ab81108793512452b427787921524205827709bd102e2a48118824f052480e812682330f2408c440387ba0f84794440182c20d1a1e3c21712750f0e00483a982c21a121cec57f0b2a16642c8838081270d6c4878f730afe16542cc8591012508e62ae9388801b003411c40fb801a03ea1c0c00d0701024e006809281e70034079408f801a023a15dc00d05750016006800487270034441438d801a138217cc00d05f10e2e00690ce86ff00346d3437d801a3c8a1bac00d18f90d36006862c868f00344c84345801a209a1a0c00d29710cbe0068dd0832300340c84317801a3682189c00d1b150c2e00685d6860300346ae42f7801a1b120b1c00d02c50bd6006868e8587003423a4187801a061a159c00d1a7500560068014853b0034696428f801a227a137c00d0f91099e00685128493003430c4235801a3462119c00d1fe508560068cfc83e3003467241ed801a332a0f5c00d18f507960068bc2835300345d74137801a2b42095c00d156102fe0068400805f00340174083801a020a036ce431dd901ae7218ef080d31b540954067809a28c415081170dae1d5c79f9445278e289429b8a271446) (ReplayFast.packedGroup 6 0x132c6b28049004601841ea9330816b0c5402f40ad81a6359c699825f068d026e638825304b6095c6918d751a260c6c18e817c80ff463467040618b6616c425184cb1aca0f541dc405780ae03f467c405780ae017e1bc8d5280b3034c0914057862a45247d040238b6a16c402f802319f2053c0aa81491972354c666805705fe0c547d08d232302042a02bc02319f20524666814f197205546a981571ad60514638807e804703140118055199a051c0cd8cb880ab073c04d4023818a016403085b319c2008c6a9815902a2052c6b58cb9199a43e436381d50946132c65180b51ac9008e67080fd1972051c66681531ad603bc02b805500be16d42d9810d18fe037410388770f9a027c0468ca303aa02b40118d22840f1c246ba806100be16c42d78600821b338407e8cb902a635ac3848d7501de015c02a806100be16d42d985b10b5e02243b288790c01042e2da85af021903160628d6b02a6042a086c2c905d20432062c0c5199a051c0854177811205d60d78c7e82e70234092c19b19c104361118d12818b0bfc02c805f0b6a16c406281cf03aa3384651808d021a348c11d87930171043618a8d5302a2042e65c80fd836635ba062c2ff00ae015402f85b50b6616c40858ca3018a03ac07e80f519c232e404681510eca354c3e783150476348a062c2ff00c2017c0a28c710b6a16cc2d8922f23c63e4c25184c11aca1a9c1dc881b0fa608ec062410b80c2017c0a28c710b6616c406b8d87245e478c7c984a30982359435383b910361f4c01180c59a460c546a98fa102a232e2011c5b50b6208ec17f80c500463e62056c31523d651b2000c337000100f63138168806313ec1c04029806200640148115021a00a408a829f015a049410f8031003216fc7e08533162644bc99985f70a3a3a6c17e8db08053006429780ad024a00f423f871b053e0bc410f85bf1e1a3a6c17e822f246a08c49098eb9005a00a410188cd1d92020403e8efd075a04747718e2f00720e5408582cb02e6520c77f41738b5e3d4439888b50efa1f742f0906f04ea09ec3b5412580622acc00c8fc115b21c9c01e93e7022104362998663123a2fe2056ca1d00622d7c00c80ad16ee14bc0fd846d0a9e38442d440ad8ad20a7c0038fc10ebd02ae0088110806300c41b28ae8806300c4045c365152d00c61568019007a022c325834308fe16fc7868411043e25e474783650b8e51ec1b187db0fbe17f42fc85ff0662204441887e90ee238cc7a782d7092a02b401880c7015626f44b581050ae902b629780111d5d00c620885bf006202b4569875e80630d84299810d024a00c48e041259dea3cf4755410d84620a9c74d408b811616fc786850716fe2b5c8588c6f055a195c13c8e8f0b8e198c29985f7051a51ec3ed87df065620443f4877105e21af43a18f4f05ae319422e849508c215d2056c5bf000e049479e826d04d63a9c78f85c121021262045c3430e4e0d8414f8ed70a5e045201ec8c716d2141c0564019807a081c04588c700322ae45e3827920de0ab410f865708fe17dc35c87db0fbe1f7440887e913561dc445a85c905ae0b4c364849506560c247a88b95182a22f40088e8f182630342ba85f9020902ae13c82ad043e195c23f86b90ef21db43c287cd021a042c05582910fb61f5c40887e913563dbc169834902e60c241b281750b92082c1ca809e82eb178411e40ab815602ba086c279055a087c32b86b9127e38840b980ae815702241fe834e8033022c463847f007a081c35c85af0e360fe432a839b021a15a40ba821f195a26dc4b28bf70032219c4378033015614dc2748825106a105c21e846302ee087410d846312f6090413c867b0ee508762ff8240843726dc437883512de042c35c843d0caa0fe41cd8825082e11fc10f801907c225944af808923b21ebc110900482ef2fec4e882ad05260bec254903a82eb022c463839b0caa0fe401e82070d72245448c817505462b620bac08b040e00f4463810d0d721af43ae853113de2b5c0fd85f906fa2b5429b8880821b043456781750a0e2b1471c899c82eb17dc88f8ad50bf22b5a086c655043e041c1aa8bec8117022c1038ab9180211fc01e85f70d7216bc38d810d182a0d7460985f9182205d45ca92310daa447c60341759fbe294a086cab9040e16fc7a888b50fba18a2045c2070a0e022c056cabd012630b47a888b50fba489c594408b807a081c10d810d123224541cd865507f21ae42df934712be3d9c4298851043a0f8441188310832105c21e80d10eea4064056808b127242c2086c21b040e00f448a8919055e2b641ae86550b7e05bc8f0822f021a041c7b48ea4821b245448c82af15b20d741cd847f0caa0fe42fb86b90b7e16bc38d810d0832208440f88311ebe25bc24c88a1059a14dc4bf84a50d922b141d5829b1e16379c56781b70ada3a12086c16f122a24641578ad906ba0e6c32a83f90d7216fc2d7871b014e04340bb841709d2208440f88311ebe25bc4508109059a14dc0e181cb12fe129429886c9158a0e341d58ef7044a3832086c089043a0d0c35c83df01a202b43c287810ef21ebc198810d087a20dc3f682d5056205d2157c39b0caa0fe435c82a38e563e9445a88b31b12208c4189137083213cc21e821d01120f7c068902a84370e6c32a83f9040e1ae42df8cad043e26dc083895f12ca)))) (q (q (q (ReplayFast.packedGroup 6 0x463c67080eb1fba1dec25184f51ac9024602b8c7101223e62038c0711a6501fe046809e80e316d42d8807107d6039c0518d5300fe33e40ae84d504de42a41278d751a4603146b5810d10ee1f34182823a818b057402b8c7100c204fc048c5bd1af101fe03880a31aa6015c03f86c7197203146b5840121fe093c1328ce10122344a062c07103de35bc274842101e608b203fc0710146354c0308d6b00fe15a46b78421045901860b0840104de093c1328d7500c2344a051c26b018d01fe03883eb00fe128c051810b07c235d4137812f0189042e01184f6818b0cac65c8071004631c403183d31aca0e1422185cb018a344c09887c50f724f841868ca2818b174c72240a380e2212442b810d0f1235d203fc4a301ce008c0ad838b04de020c6a98d75049e099468980611ad60f84218810c80e301fc67c807100bd026e2da85b3027e03ac04f937c81232584098407f80e2354c02b85b10b5e01fc6b583ed068a06a40858d750d2609946918d1300c243a436381d51972328c1678297234d018601b85b10b5e01840628d0d103501fe071815d00e2354c6b3802307ba01fc85480831a46093c1368265008e35d4689810d006e216c42b806511ce033463f91e7194501fe1ee815d00ae16cc2d883ef07c635d46b2810d10ee204c1dc8f4b094641f46b940719ace015c63885b30b62057c135807106ea14948348d7507da359403f8cf900aa338430e839703aa328a03fc26b0a4a0f3402b85b50b6616c42d7807f19721b1c2518fa107720b2417488151a261f1412c822280ff359c069804904d614941e680230b6616c401a807f18fe0edc409876d04b202168c28d1280ff04246b58d670ae207bc05380a319463f140f7815f00ae22a40e140719ace008c07180d901be33e46518c7f00e235ac1ee807f02c901c6043815f00ae008c63885b30b6201c46b992e1098e338409f8397005635945f0844f23a101fe03180df18fe0364651808701c633e46b3857100fe028c65c407f80ae31c42d985b10d8e128c7d086c105ba136c6b283b90f2a468a02bc023010a35ac04d8d230122057c03f8d6100ae093c12a8d751a6608cc13780e301b2037c6b38cf9194631fc2b8829712e105161db8d64818f0fac073852480af02440af80851ad6015c1ee83e11ace35d41378d3280af0bfc2da85b10136348c11d85af0122015c3ea885b0fa632e401a807f1ac2057c02380230eee031c1ba812d8c0235d203fc0910136348c03f8cb901ea04b412891631a2501fe0428d6b07b2026c69182ff004616d42d8849501aa203c3ff87d30f4208fc14b8d33194603647b8807e8123026c69180851ad60bfc2da85b11aa6094c11d87cf1012024465c81451ac2051e1ec80d4828b354c04d8d2304a60bfc2da85b104761f3c3e28091197204c4689911d010a35ac3ea885b021a3ffc6ba41318b6a16bc1678222812302146b58d5305fe16d42d8809b1a46094c11d87d510b604346ba8c71025a35847d08d0f0dba0242096c2ff0b6a16c404d8d2304761f3402380851ad6008c01c83d90eda35bc0d981bd19f2033c63f410d8b6216bc12d83e10c01026e18a8d53063602146b582ff004616c42d7809b1aea096c1f0860110b61fdc19982c91f4232e416788991a2503562d985af092a0e8204dcd33025a04e4098826f1ace026c2698d6501aa0334068810c813702146b5812d026209bc6b383dd0946026c13183151aa60c7418d8c710b6a16cc2d885af08de14847d0892f1972344c16782230f86204c1dc8d6506f227040718cf8825b026c18a8d53063a0c6c17f802318e216d42d7812d0a421a9c4978fa11a2632e416782230f8a1fc4199412d863a0c6c6388699025a03546b283e9126104b618e8c71025a359c06980cd19f2328c0ea8646825b031c13183f309aa12c467c812d019e032c086cc7f2532328a06ac0851ad60f4c024809b062a354c01185b50b5e03546b090211a1e344c7d0803719721dd416790aa81ab02146b583d300920bfc01185b30b5e00e495c80650fe61ffc1d084950666228c65c409b862a354c12b8d131a6640846b0805b063602146b5820d04c62264115815b0c1a16cc2d7826f0106359c07180df19f231fc2b8841508d1021602b808501aa348c18a8d53223a026c12d82570d3235d468982fd041a40842e68e3d0bd10356042825304aa354c05ac7091ae9021602b8cb9006a058417f80230b6a16c405a8d23008e08ec3e687b7010a33e408680d51946032c3b683cd0a0a15a401193e081ab04340428cf905fe16d42d880b51a4608ec3e687b70f9e011c02b8cb9006a058401185b325f233840778765011231fc06a814503c235cc02c8d6707e214140f2859b124d051697c8cf9197200d40b08023264600ac0e391791ac2048c6b380d307ae1db2091c3f1233d043617f85b50b6202d4691823b0faa20742d9810c810b0bfc2da85b1016a348c11d87d5103a16cc042810d8946132c1de8d64810b0bfc2da85b1016a348c11d87cf008e015c65c80350b664c0c67080ef0eca021404691e9194502d605a8cf9021a4c0c67081610b6616c46998d7901c6097c2cf8639068e3bdc6b28d67072e328a086c0b519f2015c65c8035004616cc2d884a30272132c6b28049021a35841e783b910261db40638d6f0b260cd2086c3ed1a66042e12f81a8818b) (ReplayFast.packedGroup 6 0x204c01c8d65263a10443df40398b6616c425783b8801716cc2d7800b007235ac1ec8147073e32e402a800b007235ac0a38cb91ade06cc67c8013199a069c67080f10b6202546b284450882328c6b984ab22d100e601c8d67001616cc2d7805b08220e7c1ed8d750f1234ca02dc0391ace016c6994039801600e40098ccd008a008c2d985b10b5e0f5c1cf84151ade31fc02e8d53036e33e40698d790e0635d412d918a80bb16cc2d7800b07ae0e7c20a8c7f1ade01740db8cf880bb02d406985b30b5e002c1eb839f082a31fc01c8013199a011401185b1231609640428d3280b70b1c6bc4059834e338202acd67082a014e63f81bd1add005e3818d788017203c40387ff0fa61e2c3d08017079a018c1ec83d707b635ac6b38d75001632e402a80db01c2014a005c7a3001501560098ccd0b6a16c40b383411fee354c8d68d228017004c666929300160cb43848d5280a731fc97f8ca2802f005c67c88070f46004c66680531ad6016465c816700b6034c05680551a66359c6918ce1000a07a46a9405b9a66004c666804500461ffc01c8065049e014c6b580591972059c40388130b6616c41a38d6700b6328c06c86390289016e0298d6b00b232e40b3880b0f0a201c409803900b6359403080df192e31fa02dc5b30b620eda02cc0390ffe014c6b588070f46204c0098ccd008a008c2da85b30b6203b404f805b00ca01646518d33010e31fc06f805d1aa60a741f3814480bb004c666929305fe095c1298d131f3a348a02dc01719f21ffc3d0880f0f96004c666805b019e034c6998c7f1ace00140058d53059235bc09884291316344a02cc013199a011401180651a6603640098ccd25260bfc07683070622354c69189c320da35d412c8d1280a7005c67c87ff0f42004c6668053197203b424a918e80ab033c0d18c7e80a700e4403801719f2014c67081a71add014e3d18013199a01142da85b3080e03c417784af013e35cc6b2808d005711446514017900e00e400b802b1ad6125402a8cb8805700ac0718d32805701646b3816b101e1f4c02e8807102600e40098ccd00c235940298d73005652b2030c7ff101e004c6668045004616c42d783e70c72093c03280cd194634cc70e8d0d1ae901660b5880f0fa60174403881310ae004c66685b10b5e03941f8859d0106402c12784a30c020e3c6ba8d6507263fdc02c405d802633342d883d907ae0f6c1e78d6b1ace35d46b2816b01ca12c41c98059a5e6015e6918d5305c2344a00bc7ff0f42004c6668057002e32e202bc807007201560098ccd008a16d42d981af033631fc670808901e2027a015c013199a01142da85b303a607646708ca301e201fa009c013197203f4015401380ae00ac02a8ce102ba01c46b080390b6a16cc077805903aa328c021808d013e1d94403878d028e35ac6b78013024646946b3401380e235842d9803900ae00ac02a8ce101de01640ea8ca3008616d4046809f100e051c6b58013103a16c425184cb071e359202cc0570056015467080ef00e2358401185b12296128c02c8815071e35942658d6b092a46fc0a3405980ae00ac02a8ce101de01c46b080390b6a16cc40481471ad6132c6b280491ade1d9404481b718fd00ae0388d61007216d42d98cf90122016465c802b1ae607840ee8ca319c2010c065808d01de1da43b2878d06ca4ad2015c05d005633e402b8c710ada35ac6bc81610b7a04fa02ec02b012233e40388d6100ae16cc2d885af094604d402e8d730ade15b46b38d6b1af2492c6b283cf09ea2054404839f08220b1c699405d80b232e404880711ac2008c2d784c703ba135c6b58ce11aca1254077805c80b3024467c80711ac2015c63885b101ea1b1c25180591ae6131c0f081dd09b2134426b8d6b194633846b283d90196023427a88030f1e02e46998d231f420bb40fe405980ae1b1c25180f5005633e40388d610072008c63885b10ade15b46b38d6b1af235bc9259011098235941768fa10e0606f402483cf09ea354c1718c7f1026018485c80cf0ed900ae048805700b233840ee8d73005632e4363809b094602a46b2402b8122016467081db194601c46b0802b1ad60f6467c802301aa20243dc93e080b301c46b0802b1ad60f6467c80591972125406a91b925c501660388d61005635ac1ec8057004616c436384a300b2026e02b86c719f231c47d086c109b60b7402f405989ee3594420881309e900ae0488cf900e2358401c805700460584051905319c200ac6b981e11946010c065808d013500ae0b08057014633e409f802b012201c46b080591aca0f9c0c7811f0181016601185b30b620f3c6b781231ace016494f87b6814733e40388d61007231c42d985b10b5e128c26384c1099a132c6b98d6500920f3c27a88151036204c40488570f6e0e7c0548ce11af2028c3818cb91aea3e8419382e31a2502a60388d61079e16c427a880310b2024467c81db0176328a051c411004616d42d980ef0eca4f840fa80a91946459c63f409199f201c46b08057004616c487c8091014635ac95f90e911fe132c2518d731aca0f3c27a81171026071c3db858f00b2359a051c09100ae43e465c80711ac2008c1ec849501aa20243ff88430f4213c497184a31fba3382048c05721f232e40388d610b6202446b583d90ada125406a8d73100e1ffc40987a125c6)) (q (ReplayFast.packedGroup 6 0x3f049b0812f026b4f245f6412f890a128c07f871f06ce2f745568beb026a5004328866b0dba01f4461886b042642ec1148fa30a4102062428b77027e050c7e08080820f1214126865f0d7a128c07f847327f2046c6ea8107028e05145f685b7025d051607f84851376051434e8bdc828f03fc2428c6518962fac62f946b019904be242812f028b03fc24289bb174904fe07f848516ea2dbc4dd8b76820f1aec251848501fe30bc38e82ad06ce2b3c63082790b621b443bf8c650ca2041a09ac48517da04c61b58b88824b03fc3ac86eb2115048e242828280ab121414181250246128c2428acf01fe31341cc847302622fb41af800504f20fe455a8363175a445410b893b0fae015459e4107890a2b3c3ee886b1276041ca254131890a2b3c1cc847301fe313455a824d02622284429886b026a3174083908b263a04fc630867716d504fe0da8b3c820f17dc30381070cfd04d6450885310460e6c5058bf68263121407f8dc727a204be59e8369175904b61b68b32824b12141cc8473049a048c4dd80ff06ce2f748858485010d048e24281170a862342052c4850149047e73883791d8104761b98a8e82371b6406c408186ce2d6203ec6dd010201f430783390e221174282410d8eae1b5c36f41078cd2318207fc0ff1eca041c085c3672065041e2958757078903fe4318f65017e218c14f80070eae291a041d45f01060d5a07ec25d202d03b607a80ed0e8a0a7c088805f1dad03d61b3809501da03d44318fdf053e1af436e848505a20af407687451db207c42b340f581ea12143358be7284228fc445886b1e8a2fd45ea8c6317be0fe40b640f581da1af47d4814281db03b41b68b3f01d70db41b380ea81db024439380ed0e8a03d41b0872503020dac04d82bd02221d7c02f81fb0dba41643589409116a1f7497a80a7038a3e8408e831f0df6157207ac0f501e202561b5809481eb0d641b38bd517963d344858bdf12fa2f9a078c261018103b613a8279037609d4139836b01364bb450040eb86ba06ea072c0e51f822fc2072c0e11eca2a02070c1110816032c20580d586ca2d02065c365074e0d8c13c82ad0e3a1cec35e82c9053e2ca459c8aff01961aec23f85b10cd228240b4877f07fe1b4406a8b3100af158402b40cb96722bfc5a286dd020a2d5c065844f1df5037e33482990549036ea248a5c81b3197c065931d1c79035e1ff83a70d7a3ea429980d500af1b7409c8009053e30dc52081f703f2015c0f2845c81ab1b7432f86bd0e3e3ab49d68235001e0afc96e888681a3087c3ee88c90375033633786cb1f86024a065c6070be64b747d8401d8bf2229c432801c8193024c5e840c783022aba062c4810e363d149148b9528022e4a060c367017f0db40dd401180221d6c53040bb8a4e3d5205cc617115d02d636082d90a4102b63828b6a80d701ac73d40a993ce00a456540a3843e00aa04dca2b012a51245d8409586da2bda048c36d140102360d390f2810f060408b40859a6e3de2041c285005d01fe19f811b12b501c63ab909c80cf10d42cb843880cb315c0148c6880c720ac1d840619c2e399424a8e6080bf0e743af40198032303a02ec2670865016618c80fe80af2e0c1ba832480ab1c747bf404da8920132029c6db055100e637483ca806b5124033402b8caa041a013c3d30805008e38d88d8802f02fc1a640138df218f2005c1c505ce0722002c02b002e328c0058d65002633340028cb90b6616c42248d7309660ef440e87ad1109005e0098ccd000a32e40768035008a005c0138c7e8017002c6b080230055009e064808700c1005e0058d6100564c7c013802b001617b46b040058016358401583eb0072059c0028c7f084a038496d8082800b00140058d610056005c6ba83d51aca008e2968d6e802f005c01c400580461f34699803902ce002c6b0802b07d6004c66685b1000a039c1a390a904ca015a011c053007200d40098ccd008a008c2d885af10ee1db40678cf91a660d1409640538072059c015824f068e34ca01cc02b001635840098ccd1ad6014c6b7852d1aca0f4c01c81b3103a33e43d6840700b1014e0158013199a12ac2578d730882359201ac0350066014c65c402b80aa33e40158d6b1af21c1c02f405b81e20e8a02ac00b1ac200ac6b583ed1ace004c6668045004616d42d9816b00aa3384078805b18fe00cc06880890eca027c3c0805d1946035c041824f0eea0f44989879f1ac901760098ccd01e2018a02dc1b71add01560058d61005635ac1f68013199a0154251900b0b26161c6b984b300b501560098ccd001635840cd8cb91ace068402a805b9aca436c98e8661033a4d4a02ac5b30b620ed2015c05519f2359c0158cb90026333402d80f10249016e6b3805519f200ac65c805d1946016c032819b02ee338202dc013199a12ac02d8d7280cb004c66680450b6a16cc2ed87a500ca1d9202ecd6700aa33e40158cb900ba018c032c03302e9018e0668013199a0114030405d805605cc65c402b80263334022803501da01746b9802b00b6328c0668061010e023463f819d19c101862da85b3211d00ae02e8d7300263334076803507ba01142da85b30b62221468b87a51aca1d946b781b718fe021c015405d80261544666405b8026333425784511ac901566b3857101a60f740058d610026333401181f50f6e) (ReplayFast.packedGroup 6 0x1c1908f39212e05ea01ec021003600f45aa836915d100f6361865f0cba0fe423f871b0236036c3f588011066214c7a1803d1766037c13a8afe807b1aec196916d06f6085c2b6900d0bb9008600d865d090a0fe423f871b00321af40108123007a1b6c02886bb00aa04bc5d6865f01b20aac6328c610b6219a489f86d301861a44410821722420a2202ac48515e901462428b5106d22b8a01ec48500a230ea010c48506be006c00c8123004200f402886db049101461b58b9e807b12141b381308043121461d8bad00420d8c5f64021890a1b6c63282f502de4d1c429882300423174140893907360a22010c65f02c5006e242801b004200f45b08bbf181601441b18b9080a3121419b81ab06ce303201ec40b007a0084060404b8ac204e438a80f6807b008400d801904122f1c5b1804b14a600f41af8561053e13a411b81b306c6449c5ca404b8032082400d8b6318260d7c9a88a530ac200f439b829f1daa13f4383870302323b6c60885f9181e089c197811e807b0d7c9bb4023809601ac2b6806c80430d7400c82090036102c0108b6323e60bd2010c6db0d7a0bdc0f882bd06d62d3200fc261022d006e00d801904121b6c35e835d0816007c1b5836d03e20af4576401f94a609849cb401b8036102c1b3936480370b2400c82090036147408d8bc1081602fc014401b890a2efc35d82c908fe006c2058bc1178e1b2c29d80230cde2f1486186890ca2222c33f8a350bee158409c80532115006e9998bc48033008402a801b003e03fc205808b003200f46348051075d00f602a801b003e006483f885310d6102c3a584110042121401e8ad71f064e9c54b403d803e41fc42987dd244e00f45a4401980aa006c010840b01160b2400f80190d7a015400d80210816022c164801f1f823ea4992802901ca279a045c2c9003e120438d84a30d8604440498fc11f523fec092808b072230ac5fc8c6d0d764f9415680a48117128c16480ff024a0e4404580c901962af2045c6bb27ca20cc4178f5f10f6189c30f816901162aca049c14502221b0c32f82c9003e128c07f9365178e0d74049800527f2049435d8dd5072216dc9f280c5105d051600f907f10a2214c3a583f90822197c16484810a721c6c25180ff0e3e036c0a284eb0d7622ac096913f07222ed436e800e828b007c1fc874b20fe214c61580db8fba208c164846511f6105c31086670cd20e445ab8ad5078e4eb2052d371105d01c60148b7a8043015400d80710042029408884850eae09a406d40a588160292028c4eb0a720142052c0550036007c0388539094603fc2428145032a470421580a520160fb41f383f52116051c38393f50c5618c40a6848c828f0d7c07f848505e606cc8d7814d1e310296251814506be02940888707023d051602a802109d60d7c9d2412199a617a206dc01f09d6120429c857310c2217c435884f1e8621ec55c845f0c3e4f3a010c055003601c409080ff0126036c2748021146e29843ab911706c6288a010c01b01fe00841b194490191008602a801b00e2048406d84e9028e008455e8145153d051e07f809301922e140a2c757222d008602a801b003e01c422c812106be41fc42987dd00421d5c13c8144824304845b440db803e116483f8f5f10ba007c07f8459012641fc42987dd01b62da45e88abd06be09e41b18145973a30ac09fc3c72229036e29c857308ca036a090d449141d01c6299813f214e0e6400d84a300e23fec5be812516d20e44299813f214e0154275801b003e246c1cc8b5f153a09e4090818b090214e4368866902d220cc41e83631806126a09fc399003604fc0388b7a827f01541cc801b003e01c401441218732006c0388b7e803f007c083c0ff1f8242743ab817881d3119423a403d8fba21ac83786212841007e088801f01fe1d5c62b8acb1812314423283c9212242d4419861f10d64f3a010c35f26a1007e00f81110eae03fc074401f803e128c07f8021012613ac07f835d1ee61d5c6048c5708ca2b2c32e848516724e9c44a87710ae6371c9e885aa804303fc2058be4803f1b0c07f85331f6a246c3ab8be48037015407f801b0d8600841b3803d003e14cc7d48fb512362aac0908be2803f00f407f83c90286263c23e87450e32046c0968b7114e22f8c00f86bb27a2230489f8ba6807b1b0c251803d020e14cc7d48fb5123604941c8813f179e2a9c090c66b17ea230c09081ba827f1204366853d0d76430c41793e4825b046c5a1403d807a041e08d8143003e3db483f403d8d863f047d48fb516ba2a643358bf5118600f4856402180aa0e640a180ff00420f24a138c9e80430e640a1898f025a030200dc01b00aa1b3429e80ff01820d747e08143027e041c0108a9b16e200141fc867315c90086366853d08ca008209fcfc1028603fc096898f012504b61b685431409041e723941d1535006e02a801b01eb03fc04980c081a3279c07a8bee8037006c0a180818a66198c0758742803711f427586cd0a7a263c04086bb214622ac7e1801b2186279c20984150c421392040c0ff15921f046274055890a093402a8123020e04bc04080ff090a0344239812d090a3f8c4dd8853159a1c2c62d40d1890a03fc7e0836717ce2f745568beb28020344461412f81fe1214626802918b9041e0918055090a093435e84a30222049404081071f52))) (q (q (ReplayFast.packedGroup 6 0x2cba045c005140d02060028a3080fb00146164071800a297a036c00515f901ae0028a4480cb00145a54057800a2d1a02ac00518dd014e002853480a3001454a404d800a27b2025c0050cc901060028b3e805700141b0802a804700140158361031a001401181170eb6017c9b4403d826e517c17c8357081a103c162802e804715a4383800508121c8c3af85590cf24ecc147851f00ee236c2918f770046109c60f402b80561bbc9eb402b800a1bec37787230472017c3af802b0396071c06e858d0a3e3f1c20780b2805700ac0c180b880570c5c002805f031a156418940238046045a014c0f9038500860028a84803b131c1d4401b954200145458aa30222006c026875e80371d6c1b68aa4803300145444009822a0016205801d000a00640048abb00360d7408e8aa880371af407f8005090a0074563801915822afc0048fa91586006c0a1401d803a0024078800506da10fa00ec009000a10ea00dc30b1f4e279a004c00513de12140028acf01fe2b2c00c8ac5157a1af400d84e900123ea455c8f8315ae0fe42b0811915aa19a410289e7048a23ec38388610af207bc14f811e8037001400c8ac5003604e400e835f26420ad419b911512c6181c07e401d800a12145678019158a2af400d81390d7a03fc565847f01522a74088802b003a14cc7d483a700ad007656b80ff159612145678ab900a60fe43a5853700d5006e4818005800a006c20580ff075d006e07a8005800a007400c801b01021af47d48fc1073214cc3ab80ff090a00846328bf900ca31141d38363176a158400486bd090a01f414f832f1481008635e8fa91f820e643ab80ff090a008461d8c3517b62db401480e080431d5c7e08485026a041c3ab83990d7a3ea4010802908fe1c6c3288fc101fe15847fd80d7007a1aec0708b8b0a3a16c433486d3227e1a444478140807b2d7c1b18b54804300a40728070803b4274002401b800a42740028485022e3f0400d810701fe0eea00dc6bd1f521d5c07586bd1f523f041cc80ff0052287452380e1150d001600d8005003203fc00e8c3317c603fc59a80ff1e7e0dcc62b401d800a006c00c80ff003a2f4c79f80c117c90076002801b0042006401e840b06ce119432886bd01fe30d400e8c510cbe0d8c5d480e904f222343ec893b042e29cc2ee85610272014a01ec0ff04122ef479f81fe804303fc2428bdd06ce0a0c626401b8816001400d8020803b0074629911f0bee4d1430f8d3c804303fc2d5401b800a03fc00d93d114e64f4407f944280371b7435e80ff090a006a002c0ff090a008401e86bd0dba001400dc757021a182c0204005807a008436e86bd00960af4242801b0032014461d8c6506ba115c59e816f04ea19b4002811280a31b7435e82bd00320d749e88a8707f211945358a091eba0852025c03d0042121402593d1022d012e01e87450042006c23f853b283221544628ff900a2012c5958fe7168501461ad8295011a449a025c01b007a008408d804b014603b49e88a7e809701440768b78807b0304205804b005200f4010801b08fe1b7402a8bf101b22fe4036827503750156010840b009600f400d801904f20154014808b02360352045c02908fe03fc0368a8700ca044409c802b0ac2014a036c65d07f21c6c06f8b7d020a319c035c50b01b6214a02ac6dd005219741fc871b1882036462280df1885012e01e840b0036197400c80c100962f6c1af8005188a078c598404b8036008401e80c1081619741fc847f06be015413c804b020a142c42987dd265e4452025c08b00962a1a02ac021003600f4060840b00aa022c5fc4055818225ec4bb8105037609f45fc403d881612149e5402b8dba197c9cd93ad2116084410687050649008600d8021007a0154015806b00da1b6c317808b17662a0c22383630a39022e232865d07f21c6c33480df0d0209cc13c8275111a213c9a3816f03760d6c87b406d8cba0fe438d80191886311406f8a6b04e609e4a2d8bda80d700ac01e86c10042006c1fc847f00321d5c36b93f50c56197c84185370a163514429886b1e7e30f461f866903bd00ae01e86c101fe1c7c36c806b06b60adc219802b0eae19d421690c72282069c23b8189030a41546f184cf0be900ae01e806b056e0d6c36c801b00420154360808b03da01b4180816f268e21444188093005625bc10b81090941024ea2d8a8081170adc1ad8343003203fc24289a513463114535945b018e09cc31d8b3128c619b413e9339090630c2035c01b004200f402a801900d6022c5ed83631745022e00d8021007a01ac32e80550d820fe4036808b17e231a41af8465000a09fc5a0408b89fe0fe423293a11a7901b632f880c80d71d5c801405580320154036847f28322154462853b00d61d146f8406b8db201aa036c47f28322154462853b1f4e3f6c04d406b80d60bdc88f85f706ce2434068406b86d62e8202ac47f28322154462853b0e8a1b0432f830b1ff218245a1403d8042006c23f803d0e8a14eca0c8855118a0154051836b01363fe4185812c80ab008401e853b00361d1407f8051012a0c2c09680cd06e1014623f941910a220c442988230a761adc7d3839b00564de4144894f0c0500f601e840b0c5d00f6010801b08ca00f42058485005201c404d832d06c62fc41ae829f1d82307c769403d807a197c24287571c12) (ReplayFast.packedGroup 6 0x27ca00ac36d01020d9c05f82bd0e4a19bc2d8807b00ea1ba438c801522560fe432c88ad0ee63d7c139835702de144423d8d9c802b005413b82bd087621a44568f45165601d41b68f5f00ce1d2432d8719010605bc2848357140609cc14c8a0481070db400a80750ad227e4872932d140a22d405a843a8103005413b8a0280f7024400a827720ae22d4435836d0876280c90e8a0480eb01d400a80bb077501d600a93812885005603a9443022e185c64d88ad1ebe3d1403d853b06da019c3a48b2b002a044203dc11700ea326c4568f451ebe10ec27c853b1ff20dac1b689f9145a019c51786b311ee447a03ad3d90c2d01ce4fe89f91f4a27da033c61f0e8e3d244fc40238046019c0884023a892003e00789de803707cc2338576801f01ec4f0843b13de01cc00d800f13ba3d1c03a401b80f6278421d89ef00e61acc329872b115a3d7c45b8771116620c44f385af0902233c46587170542045c43d85391ffa3d8c8a693e524d6013c1fd83fd03e60f5c01189d72452006c040800113b502064f3843b13de01cc03d89e10d66194c39588ad1196233c7af82a1022e22cc418914d24d614e445b8771009e21ec1fd83fd1ffa07cc9f28f6307ae008c4eb861f0fd20ab41bc89eb1b2245c2011c0ef02120b24087802d0f2e1e741b1809f1fda006c101824f04563e3a007c43b13de01cc359807b13c2141c39086610dae1afc4f5824b281222cc45b88310ee20a8408b85391ffa3d8c8a693e503de118c0848391098a238c9dc800f247e4d44436802301620a9c08f407b80f619344f5407b887627bc03a89eb087627bc39788b510d621d433c855f00f6006c04089e9223e17dc99d89d4810327ac33489d5274e0744a108463076610144ee407b88763cec4f7407380e61b5c9eb4079831a442a03ac2a1022d01cea2489e280e3006c1b4836b152d00ae4ad833d0055019e0618abc80c71c943568337224e255c0cd81af213203ec17a86330c8a3754033406186d601b4130808a809300947c640439ea222d43ee8080807f1564887930a804f213c3b78562803b03cc2d680e7237900069f980ad057a0a7c17f82a106861c843a280bd0e9a01c40008fd722160d5ca2f8fa1003a083c13890590266075c0f0808300c607040298411007e01841d290db1baa108411786a30d52370c1a580b71d8e009c0218df71b96059473a4043a1b60704341808725a601240218e0480c31a0c030807316ce38b46ee872d015d01ce341809d00ea01cc82f80b280eb0ddc3fe87910f0e4ad4586407380e6125470182971d6900fe282918307da00fa031c1d720b218cc7d081c500c614148c1819507da411c04c406383ae3e8414f935d0d460e24961401d857a00041ab8633015a01c48858fa128be3f5c05e874d053e0a84390801d018a01d4031807b02ba08040dc8079258501ee000945f057a0d5c3198721017a02b400e80c500ea018c88592dd0c8a01c47d08fd7053e0a841a58ec7022e13bc03d80b321c6021e0e080871d8a10849db40b3813a38a424a8ec2813b4d3470c40878ae237dc6e58e5d02c901ee3a682bd0e42112404e91530ab202cc03cd0db00f601e47a0911b048d018e35f8120800301c405e874d015a0a7c15086d70e42060404380c70302000497082bd053e0334961915324b205fc1f581cd0dee108c03140019f4200049244071817a02b415080c901960604970829f049a01c4066915308c6297444889f8819b067c76b40cb857a1b5c06540c9817a02b415e829f0dae0324065d10b06ae09cc31993b114ba277c4fc8a0f00e2476c03786b50582137452d40c98e420604063c1a1035a047c062c6fb027502f6056829f05421c8498083e5224a067c0c083c3017902b614f82a105be02b4978930107ca4494383819f030202f65208116815b4c4416f93f30e0e0b7c15093f30df61c8415e86a30e0a002c3a691fd0dae0ca496e833b053e0bfc0628fd706ae517c22d86330c8a0c8c8cb83c1015a3d0422080b32586393405e8e2e818b0af40c48185048644c419140b590d61f74313861f07fa4bd49e781012431025e04b80bf178d025ea248a34810b038c8de408184f2196c146402d81de1d4c9bd4025804a15fc052402b8d5612442c58f78804b15fc04d8023066e06e40d090f30331008e37d8721067a002c3778705004600941ac86ab1f2a43cc92082490c6604a40d38dd50109009619b800b0afe008c29b847b022e0dbc9888035004a0d8c0358a3714721ca427586d5107212e41878614804b289c1b18a3a80471bec19b874d0e4214dc00586ef08661a8c05a82dd004600940e1816f0b8619240158363144e02043998a22805728ec0358733146d009615c841f012e0a1a011c00b0afe014a006c3590625002e063800d00460cf419f870701e600b42a3802b0b4a009416181930306002a016c7070046003419b80f30eb6112c954402b8a8e0642006c023066e00ac062800d08960662006c6ef004600b43918025001a00ac28b81b90191031601580c503720684064c023066e1bbc87993d72551031606280c78dde4f5c04d40c58b1a061a015d4050b320292011c02b004609c400294050045017e38b90fa800b001402f40c3800a4f9a059c005089902a60029134814b001484a40a3800a4bda04dc0050ebd02560028b3681270014573408d800a)) (q (ReplayFast.packedGroup 6 0x3419b800b148e1c8400c801f0c9a1b040088a3f002a19b499d94210bee025c9909199034a092c12e8038802b005c00181ba8023005c00181bb0032003400f864d267625142fb9321002e000c0058a47281e092a006c0170006287c00b800306d206ea005c0030c2d00168728a368007002c1ac9351002200a40028725004a016400191fd09f1000e00c835926a2007c00580110052193400280030e5e1c9401280590cd600643268569116a22b44358f451eea0dac51280631ca627ec745812701a64e9a005c001013611c2002c44b0007000c0008359000a4d42001c0032622005c00c8015148d000e00c800b001a000c297802706b24d442cc808e804f005c00c8a3b0516025a001c00d00160b2400b8019022e000c51c8a3b004e217c0278c9b146e22cc45686b310623d7c8a6926910f60ff4016400386b24d4402980030009003600585270a52045c03c8019193622dc3b880171472025c51b8f6308ca007a005c537005e00340dc81a103664d44018800b057500c6017800d03724d442cc8052805f005c294852f022e371c0019458801b14dc00b8019001e21a44598831005e00342938a39012e28dc08b86b327ca06ec9af84151122007a017c019011e014a00dc01513f5005e007810b11620d941b189f3006600c4017801b04f21b8c00c811721ca22cc41888b510d61f7435987210cb6007c49d832125ea085c7c783372642029c08481bf036217dc175849f1f02184c2b8839108c615ac73c8dcf1d2210bc00b40338032439445a87dd06c6006c13c8033027e007a019c035003d00c600d834308f616e40cc401b80360d944f8401b803200bc08b82790cb63d443fc88b702de1dc41b29077003e4ecc01f8537003627e44fe80190cb609e43fc8f51116a1f7497a8089115a3d7c0218037043e08640b890d91e9200c498983fb11ea0fda018c0190cb609e43fc8f51116a1f7497a8089115a3d7c4358043006e085c10c817121b23d24989861f07f61e1490c87670bee466446f402f86ce0044088402980320054008401980520062004c001001200bc0308064805f0024130800100e2150c00f800100120984088809b006619ac2a581fb00622b6c231912c8013000401e802f001201060198110807b00040328051005e0234000801f0ca200240cb80952802150c46180930fba21ac1b58caf00da17dc97682730c660a348378217232e0102017c01f0cd619342a1802f15c22a3c35a91b306d648ac45a8af10bee1f7497682730c660a348378217232e03b2017c5430302517c00080090566007c326866b0d9a00f4862802f0a7e2a4201ec6b50d662b7a017c001003e0444366818128be002415981fb0c9a19ac18190c508c614dc29f838103ce376437c813325da16dc095863b132d00ae015802f002a022a017c001141100ae0008a09000200ac504853f13f500ae4fe89fb0a7a4d2c08b401788aa43b49ca804a800300041bf85590001000e0008559205d000601e944913fa000401e944913e61d1400c82a1022e007c001931106b227ec03489f08007490401e8003005600bc1a98351053e18ec34d82c5002e08bca2489f113aa040c500402f8cf205bc01e86d70e8a007c3aa853726ee060428a8019193222b47af855f13fa49a44fd402ba4821b5c39286c1086609247ca90f3025207ac319863b01421d443aa802f00ba0e2402484390346009411a802a800700f436b874500063e54879863b02de1d5402e854300e60062001c2a10e4a011402383531fae236c319863b00ee0264a248002808f0114150800100ee307c2ec87070302045c7bb88e31bda0a8405440039eee000a022c001003e00d4a2486d725a2157c878829f1e4900f6000801f06d200d200ec085003900ee3ad8e1080671d6c373400d831a0032012c35900fd007e012801f0279009600f8c2b2892297400fc0250c6e007c0199449148500ce00f9449003e00ec502401f8066007a01dc369000228ba012c01f0ad20086a248008803f007c01282a1007602ac4be80f10fea00847a68386807700ec57d8bb4807700ec1b58b4880770db4055402585421cd200fc03d11a2008400f8c0b1f9a22cc01280011756045c138854318962dd423f803b21b10096632836d1675007e0108025189600f46328f4d18720dac00f8baa807b176405281168077017c29b90af18bd00960c6852900790086012802100a900ce2b4800880435124010402986da022a012c36d00ad00660338018801f003c02640039ce200949a8811f0052057c3828edb05ca3acc12a80471bae033c0198d3900061c1c76a841b1db203140ee943280534d4408f8e4b0e0a3b6c0a48dd7019e009401481f50f7a1eec0199351023e1c1c76a8e6f258e00ea014d351023e00a43838ed4805315a49a8811f09d215c411b8ed31dae011472f87051db60f8401440458892069c7008e2b18aa12547678421015100a60a48045019e00cc0448029258e3fb401dce9704aa4b7475940298f521ed402d854c804b375c0679351023e1c143838edb1daa0f840148e4b0076009476b403b82ae3b6411b84ab007500a69a8811f0d821c1c76a81570e0a3b6c1f0833d066e1bbc6eb80cf1a72187437884a3005208dc01d4029866e1bbc36086f103ba1344014406780ea019c03540758002028a033c3650115005600a836b06da) (q (ReplayFast.packedGroup 3 0x8400681fb001e153c1c0400f8cda17aa006c1fb011e060439285430046004c01d81c50d6a17c2002c02101820104060811106ca5124002400b801206ea003c36d001100160618bd080075124000c01f000600140008a6101860442001c019000e0db400186b5194a1b3400d400386da000c4f84007800a0db40154005802e06ec00281170032000c00b8a0d236622d443587dd0c9a01bc33685f72842025c007938f043e085c8cc8a3e800b00141df80b8800b005c0028617148d00163ad801d000d000e00b80030016291c00685b9066e001408b875b077e0b6a002c0190006005c008888d0ede0012008c0170006) (ReplayFast.packedGroup 1 0x3e00040888003000a030c1b3800b000600141b680c2800b0014a24807d000e0302002c005001204441b680050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30439 : (runProg 6 (evenMask 217) (s30439,get4 s30439 0) p30439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h31 h32 h46 h64 h78 h86 h87 h96 h103 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),(R (R Z4931 u15 15) u87 87),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u117 Z1903 117),(R Z5671 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u60 60),(R (R Z6972 u24 24) u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3801,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1039 53),(R Z5046 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2095 57),(R Z5990 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2883 u24 24) u64 64),Z7439,(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4116 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1343,(R Z5223 u87 87),Z1343,Z1343⟩,⟨(R u124 Z2285 124),Z6326,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),(R (R Z7686 u24 24) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4478,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1666 1),Z5417,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6610,Z2484,Z2484⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R Z4954 u15 15),Z885,Z885⟩,⟨Z1961,(R Z5767 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2729 53),(R Z7083 u24 24),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3840,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5098 u86 86) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R Z2162 u46 46),Z6058,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7518 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4200 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1389 u95 95),(R (R Z5269 u87 87) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2346,(R Z6402 u24 24),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7797,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4604,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1736,(R Z5477 u120 120),Z1736,Z1736⟩,⟨Z2500,(R Z6672 u64 64),Z2500,Z2500⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z952,(R Z4974 u15 15),Z952,Z952⟩,⟨(R u103 Z2008 103),Z5806,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2749 117),(R Z7171 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3883,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1277 121),(R Z5158 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R Z6154 u46 46),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7633 u24 24) u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z544,Z4256,Z544,Z544⟩,⟨(R Z1441 u96 96),(R Z5302 u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6473 u24 24),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3207⟩,⟨⟨(R u78 Z698 78),Z4690,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u103 Z1797 103),Z5526,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2576,Z6733,Z2576,Z2576⟩,Z3481⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3761,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R (R Z5020 u15 15) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2029 103),Z5846,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2785 117),(R Z7335 u24 24),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4076 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1320,(R Z5199 u87 87),Z1320,Z1320⟩,⟨Z2238,(R Z6253 u30 30),Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R Z7662 u24 24),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4346,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5356,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2445 103),(R Z6537 u30 30),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3317⟩,⟨⟨Z749,(R (R Z4912 u15 15) u86 86),Z749,Z749⟩,⟨(R u4 Z1838 4),Z5561,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2622,(R (R Z6828 u24 24) u64 64),Z2622,Z2622⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),(R (R Z4936 u15 15) u87 87),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5686,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u124 Z2700 124),(R Z6980 u24 24),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1082,(R Z5056 u15 15),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7448 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,(R (R Z4122 u86 86) u87 87),Z440,Z440⟩,⟨(R u31 Z1348 31),(R Z5228 u87 87),(R u31 Z1348 31),(R u31 Z1348 31)⟩,⟨Z2310,Z6342,Z2310,Z2310⟩,⟨(R u124 Z3098 124),(R Z7728 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4512,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1694 65),Z5424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,(R Z6628 u64 64),Z2488,Z2488⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z911 u86 86),(R Z4959 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1965,(R Z5782 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2736 53),(R Z7107 u24 24),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z232,Z3866,Z232,Z232⟩,⟨Z1235,(R Z5106 u86 86),Z1235,Z1235⟩,⟨Z2195,Z6082,Z2195,Z2195⟩,⟨(R u121 Z2943 121),(R Z7553 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z520,(R Z4220 u87 87),Z520,Z520⟩,⟨(R Z1393 u95 95),(R (R Z5276 u87 87) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u78 Z2383 78),Z6426,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7821,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4624,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1760 u106 106),Z5487,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2504,(R Z6686 u64 64),Z2504,Z2504⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3730,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,(R (R Z4992 u15 15) u106 106),Z967,Z967⟩,⟨(R u103 Z2012 103),Z5817,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2753,(R Z7227 u24 24),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),(R Z3907 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5168 u86 86) u120 120),Z1288,Z1288⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨Z2999,(R (R Z7639 u24 24) u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4288,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u30 30),(R (R Z5309 u87 87) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u103 Z2432 103),(R Z6486 u24 24),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z702 78),(R Z4716 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u103 Z1808 103),(R Z5542 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2585,(R Z6767 u24 24),Z2585,Z2585⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u39 39),(R Z5859 u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2807 53),(R Z7352 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,(R Z4088 u15 15),Z384,Z384⟩,⟨Z1328,(R Z5207 u87 87),Z1328,Z1328⟩,⟨Z2242,(R Z6278 u46 46),Z2242,Z2242⟩,⟨(R u121 Z3041 121),(R Z7671 u24 24),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4366,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z5381 u106 106),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2454,(R Z6546 u30 30),Z2454,Z2454⟩,Z3323⟩,⟨⟨(R Z755 u95 95),(R (R Z4916 u15 15) u86 86),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u68 Z1854 68),Z5567,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R (R Z6847 u30 30) u64 64),Z2648,Z2648⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4943 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R Z2715 u120 120),(R (R Z7033 u46 46) u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3829,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1101 u30 30),(R (R Z5065 u86 86) u87 87),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u106 106),(R Z6026 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),(R Z7483 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4158 u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u31 Z1358 31),(R Z5233 u87 87),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2320 u46 46),Z6358,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3102 124),(R (R Z7755 u30 30) u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z638,(R Z4566 u106 106),Z638,Z638⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨Z2492,Z6642,Z2492,Z2492⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R Z916 u86 86),(R Z4964 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1971,Z5790,Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R (R Z7117 u24 24) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3875,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1245 57),(R Z5110 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,(R Z6098 u64 64),Z2202,Z2202⟩,⟨(R u57 Z2951 57),(R Z7567 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z529,(R Z4230 u87 87),Z529,Z529⟩,⟨(R u32 Z1406 32),(R Z5284 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u78 Z2390 78),(R Z6450 u24 24),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7842 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4636 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1764 u106 106),Z5498,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4997 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2021 103),Z5827,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2757 53),(R Z7244 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4054 u15 15) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1308,(R (R Z5179 u86 86) u120 120),Z1308,Z1308⟩,⟨Z2228,Z6206,Z2228,Z2228⟩,⟨(R u57 Z3013 57),(R (R Z7645 u24 24) u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4309,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u95 95),Z5320,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2437,(R (R Z6492 u24 24) u64 64),Z2437,Z2437⟩,(R Z3259 u95 95)⟩,⟨⟨Z733,Z4731,Z733,Z733⟩,⟨(R u4 Z1825 4),(R Z5550 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,(R Z6794 u24 24),Z2601,Z2601⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1018,(R (R Z5032 u15 15) u120 120),Z1018,Z1018⟩,⟨(R u103 Z2061 103),(R Z5914 u30 30),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2819 53),(R (R Z7424 u24 24) u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4096 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1334,(R Z5213 u87 87),Z1334,Z1334⟩,⟨Z2264,Z6298,Z2264,Z2264⟩,⟨(R u124 Z3086 124),(R Z7675 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z618,(R Z4382 u106 106),Z618,Z618⟩,⟨(R u31 Z1566 31),(R Z5393 u120 120),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2472,(R (R Z6554 u30 30) u46 46),Z2472,Z2472⟩,Z3337⟩,⟨⟨(R u32 Z777 32),(R (R Z4921 u15 15) u87 87),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1862 68),Z5576,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2661,(R Z6883 u64 64),Z2661,Z2661⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,(R (R Z4948 u15 15) u120 120),Z869,Z869⟩,⟨(R Z1949 u46 46),(R Z5756 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2725 53),(R Z7070 u24 24),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1148,(R Z5074 u86 86),Z1148,Z1148⟩,⟨(R Z2157 u46 46),Z6042,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7504 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4187 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1377,(R Z5250 u87 87),Z1377,Z1377⟩,⟨Z2334,Z6378,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7763 u30 30) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z651,(R Z4588 u106 106),Z651,Z651⟩,⟨Z1724,(R Z5465 u106 106),Z1724,Z1724⟩,⟨Z2496,(R Z6658 u46 46),Z2496,Z2496⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R Z4970 u15 15),Z940,Z940⟩,⟨Z1975,(R Z5798 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z7134 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3879,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1270 121),(R Z5137 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R Z6129 u30 30),Z2212,Z2212⟩,⟨(R u57 Z2955 57),(R (R Z7574 u24 24) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z538,(R Z4246 u87 87),Z538,Z538⟩,⟨(R u124 Z1429 124),(R Z5291 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2402,(R (R Z6456 u24 24) u30 30),Z2402,Z2402⟩,Z3199⟩,⟨⟨(R u78 Z694 78),Z4651,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1789,(R Z5522 u106 106),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6716,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z5014 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2025 103),Z5837,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2761 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4066 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,(R Z5192 u86 86),Z1315,Z1315⟩,⟨Z2234,Z6222,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7649 u24 24) u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4316,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),Z5333,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 Z2441 103),Z6514,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3293⟩,⟨⟨Z740,(R (R Z4906 u15 15) u86 86),Z740,Z740⟩,⟨(R u4 Z1833 4),(R Z5555 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2609,(R Z6821 u24 24),Z2609,Z2609⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3794,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z5038 u15 15) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2082 u120 120),Z5978,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7430 u24 24) u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4104 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R Z5217 u87 87),Z1338,Z1338⟩,⟨(R Z2268 u60 60),(R Z6309 u30 30),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3090 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4418,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5404 u120 120),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6565 u30 30) u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3353⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1879 53),(R Z5583 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z6940,Z2667,Z2667⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z4932 u15 15) u87 87),Z811,Z811⟩,⟨(R u117 Z1905 117),Z5675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2691 u60 60),(R Z6974 u24 24),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3803,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z5050 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z7443 u64 64),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4118 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1344,(R (R Z5225 u87 87) u106 106),Z1344,Z1344⟩,⟨(R u124 Z2287 124),Z6330,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3095 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4480,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1680,Z5419,Z1680,Z1680⟩,⟨Z2485,(R Z6614 u46 46),Z2485,Z2485⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,(R (R Z4956 u15 15) u106 106),Z888,Z888⟩,⟨Z1962,(R (R Z5770 u106 106) u120 120),Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z7087,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3841,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5100 u86 86),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2189,(R Z6061 u30 30),Z2189,Z2189⟩,⟨(R u121 Z2939 121),(R Z7523 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4206 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1390 u95 95),(R (R Z5270 u87 87) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,(R Z6409 u30 30),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7801,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4617,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1738,Z5480,Z1738,Z1738⟩,⟨Z2501,(R Z6674 u46 46),Z2501,Z2501⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R (R Z4975 u15 15) u120 120),Z958,Z958⟩,⟨(R u103 Z2009 103),Z5810,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2750 117),Z7191,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z322 103),Z3884,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u121 Z1279 121),(R (R Z5161 u86 86) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6158,Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z7635 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z545,(R Z4274 u106 106),Z545,Z545⟩,⟨Z1447,(R (R Z5303 u87 87) u120 120),Z1447,Z1447⟩,⟨Z2428,(R Z6474 u24 24),Z2428,Z2428⟩,Z3209⟩,⟨⟨(R u78 Z699 78),Z4692,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u103 Z1802 103),Z5527,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2579,Z6734,Z2579,Z2579⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z5021 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R Z5848 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2787 117),(R Z7337 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4082 u15 15) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R Z5201 u87 87),Z1322,Z1322⟩,⟨Z2239,(R Z6254 u30 30),Z2239,Z2239⟩,⟨(R u121 Z3038 121),(R (R Z7663 u24 24) u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4350,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u31 Z1554 31) 32),Z5362,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2446,(R Z6538 u30 30),Z2446,Z2446⟩,Z3318⟩,⟨⟨(R Z752 u95 95),(R (R Z4913 u15 15) u86 86),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1848 68),(R Z5562 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R Z6829 u30 30),Z2623,Z2623⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z833,(R Z4937 u15 15),Z833,Z833⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5689 u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2701 124),(R (R Z6981 u24 24) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3826,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5058 u86 86) u87 87),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2125 121),(R Z6014 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z450,(R Z4126 u86 86),Z450,Z450⟩,⟨Z1349,(R Z5229 u87 87),Z1349,Z1349⟩,⟨(R Z2316 u46 46),(R Z6346 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3099 124),(R (R Z7744 u30 30) u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4554 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),Z5430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6630,Z2489,Z2489⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u86 86),(R Z4960 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1967,(R (R Z5785 u106 106) u120 120),Z1967,Z1967⟩,⟨(R u117 Z2737 117),(R (R Z7108 u24 24) u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R u57 Z1239 57),(R Z5107 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z6086 u46 46),Z2196,Z2196⟩,⟨(R u121 Z2944 121),(R Z7557 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z522,(R Z4222 u87 87),Z522,Z522⟩,⟨Z1394,(R Z5280 u87 87),Z1394,Z1394⟩,⟨(R u78 Z2384 78),Z6430,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7822 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4626,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1761,(R Z5490 u120 120),Z1761,Z1761⟩,⟨Z2505,(R Z6690 u46 46),Z2505,Z2505⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z968 u87 87),(R Z4993 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u103 Z2013 103),(R Z5819 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2754 53),(R (R Z7228 u24 24) u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4049 u15 15) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R Z5171 u86 86),Z1291,Z1291⟩,⟨Z2224,(R Z6186 u24 24),Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z7641 u24 24),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4292,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z5312 u87 87),Z1479,Z1479⟩,⟨Z2434,(R (R Z6489 u24 24) u64 64),Z2434,Z2434⟩,Z3243⟩,⟨⟨(R u78 Z703 78),(R Z4718 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1815,(R Z5545 u106 106),Z1815,Z1815⟩,⟨Z2598,(R Z6781 u24 24),Z2598,Z2598⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z5028 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u39 39),Z5862,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7396 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R Z4090 u15 15),Z387,Z387⟩,⟨Z1329,(R Z5208 u87 87),Z1329,Z1329⟩,⟨Z2243,Z6282,Z2243,Z2243⟩,⟨(R u124 Z3083 124),(R (R Z7672 u24 24) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4367,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u31 Z1560 31) 32),Z5384,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2459,(R Z6549 u30 30),Z2459,Z2459⟩,Z3325⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4917 u15 15) u86 86) u120 120),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1857 68),(R Z5568 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z6859 u46 46),Z2649,Z2649⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4944 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,(R Z5704 u120 120),Z1936,Z1936⟩,⟨(R u53 Z2721 53),Z7038,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5067 u86 86) u87 87),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2140,(R Z6028 u64 64),Z2140,Z2140⟩,⟨(R u121 Z2930 121),(R Z7487 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z464,(R Z4162 u86 86),Z464,Z464⟩,⟨Z1370,(R Z5234 u87 87),Z1370,Z1370⟩,⟨Z2322,(R Z6361 u30 30),Z2322,Z2322⟩,⟨(R u124 Z3103 124),(R Z7756 u30 30),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z639,(R Z4572 u106 106),Z639,Z639⟩,⟨Z1717,(R Z5450 u120 120),Z1717,Z1717⟩,⟨Z2493,Z6646,Z2493,Z2493⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4965 u15 15),Z917,Z917⟩,⟨Z1972,(R Z5792 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z7123,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3876,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1250 57),(R Z5114 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z6110,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R (R Z7568 u24 24) u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z531,(R Z4236 u87 87),Z531,Z531⟩,⟨(R Z1418 u60 60),(R Z5285 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2394 78),(R (R Z6453 u24 24) u30 30),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7843 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4646,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6702,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3738,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R Z5001 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2022 103),Z5831,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2758 53),(R (R Z7253 u30 30) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4056 u15 15) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),(R Z5182 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R (R Z7646 u24 24) u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4310,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u95 95),(R Z5323 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u103 Z2438 103),(R Z6493 u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3260 u95 95)⟩,⟨⟨Z735,Z4732,Z735,Z735⟩,⟨(R u4 Z1827 4),Z5551,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R Z6796 u30 30),Z2602,Z2602⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R Z5035 u15 15),Z1023,Z1023⟩,⟨(R u103 Z2065 103),Z5958,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2821 53),(R Z7426 u24 24),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4098 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1335,(R Z5214 u87 87),Z1335,Z1335⟩,⟨(R Z2265 u60 60),(R Z6301 u24 24),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3087 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z619,Z4396,Z619,Z619⟩,⟨(R u31 Z1568 31),Z5396,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6557 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u32 Z778 32),(R (R Z4922 u15 15) u87 87),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1863 68),(R Z5577 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R Z6889 u24 24),Z2663,Z2663⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z877,(R Z4950 u15 15),Z877,Z877⟩,⟨Z1951,(R (R Z5757 u106 106) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1152 u24 24),(R (R Z5084 u86 86) u120 120),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨(R Z2158 u46 46),Z6046,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z7508 u24 24) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4190 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,(R Z5256 u87 87),Z1381,Z1381⟩,⟨Z2342,(R Z6386 u46 46),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4596,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1729,(R (R Z5469 u106 106) u120 120),Z1729,Z1729⟩,⟨Z2497,Z6662,Z2497,Z2497⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R Z4971 u15 15),Z941,Z941⟩,⟨Z1976,Z5801,Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z7148 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3880,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1271 121),(R (R Z5148 u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R Z6130 u30 30),Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R Z7576 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z540,(R Z4250 u87 87),Z540,Z540⟩,⟨(R u124 Z1430 124),(R (R Z5294 u87 87) u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2404,(R Z6462 u24 24),Z2404,Z2404⟩,Z3200⟩,⟨⟨(R u78 Z695 78),Z4652,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1790 u39 39),Z5523,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6719 u24 24),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R (R Z5015 u15 15) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2026 103),(R Z5839 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2762 53),(R Z7295 u24 24),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4068 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,(R Z5193 u87 87),Z1316,Z1316⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7650 u24 24) u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4322,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z5335,Z1533,Z1533⟩,⟨(R u103 Z2442 103),(R Z6518 u46 46),(R u103 Z2442 103),(R u103 Z2442 103)⟩,(R u124 Z3296 124)⟩,⟨⟨Z742,(R (R Z4907 u15 15) u86 86),Z742,Z742⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2610,(R Z6823 u24 24),Z2610,Z2610⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3797,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1033 53),(R Z5040 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2083,(R Z5982 u24 24),Z2083,Z2083⟩,⟨Z2865,(R Z7431 u24 24),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4106 u15 15) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5218 u87 87) u120 120),Z1339,Z1339⟩,⟨(R u124 Z2274 124),(R Z6310 u30 30),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3091 124),(R (R Z7682 u24 24) u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4419,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),Z5407,(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64)⟩,⟨Z2481,(R (R Z6566 u30 30) u64 64),Z2481,Z2481⟩,Z3355⟩,⟨⟨(R u78 Z788 78),(R (R Z4928 u15 15) u87 87),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u53 Z1888 53),Z5586,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2673,(R Z6942 u46 46),Z2673,Z2673⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3629,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R Z5676 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2692 u60 60),(R Z6975 u24 24),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z175,Z3805,Z175,Z175⟩,⟨(R u117 Z1069 117),(R (R Z5052 u15 15) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z7445 u30 30),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4119 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1346 31),(R Z5226 u87 87),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R Z2290 u106 106),(R Z6334 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3096 124),(R (R Z7696 u30 30) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4488,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),(R Z5421 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,Z6622,Z2486,Z2486⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R Z4957 u15 15),Z899,Z899⟩,⟨Z1963,(R Z5773 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2732 53),(R Z7091 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3854,Z225,Z225⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5101 u86 86),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2190,Z6074,Z2190,Z2190⟩,⟨(R u121 Z2940 121),(R (R Z7527 u30 30) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R (R Z4214 u87 87) u106 106),Z517,Z517⟩,⟨Z1391,(R (R Z5271 u87 87) u106 106),Z1391,Z1391⟩,⟨Z2376,Z6418,Z2376,Z2376⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7806,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4619,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1744,Z5481,Z1744,Z1744⟩,⟨Z2502,Z6678,Z2502,Z2502⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z964 u87 87),(R Z4977 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u103 Z2010 103),(R Z5813 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2751 117),Z7195,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3885,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1280 121),(R Z5164 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z6166 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R Z7637 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u31 Z1459 31),(R Z5306 u87 87),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u103 Z2429 103),(R (R Z6477 u24 24) u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3211⟩,⟨⟨(R u78 Z700 78),Z4704,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u103 Z1803 103),(R Z5528 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2581,Z6740,Z2581,Z2581⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z5022 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,(R Z5849 u120 120),Z2044,Z2044⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7338 u24 24),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4084 u15 15) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R (R Z5204 u87 87) u120 120),Z1325,Z1325⟩,⟨Z2240,Z6270,Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R Z7665 u24 24),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4352,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z5374 u106 106),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R u103 Z2447 103),(R Z6541 u30 30),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3319⟩,⟨⟨Z753,(R (R Z4914 u15 15) u86 86),Z753,Z753⟩,⟨(R u68 Z1851 68),Z5565,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,(R Z6838 u64 64),Z2639,Z2639⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4938 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z5692,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2706 124),(R Z6993 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3827,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5059 u86 86) u87 87),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),Z6018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R Z7450 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z456,(R (R Z4150 u86 86) u106 106),Z456,Z456⟩,⟨Z1351,(R Z5230 u87 87),Z1351,Z1351⟩,⟨(R Z2318 u46 46),Z6350,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3100 124),(R Z7745 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4556 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R Z5444 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,Z6634,Z2490,Z2490⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,(R Z4961 u15 15),Z914,Z914⟩,⟨Z1968,(R Z5788 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R Z7113 u24 24),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3873,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5108 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,Z6090,Z2197,Z2197⟩,⟨(R u121 Z2945 121),(R Z7562 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z525,(R Z4223 u87 87),Z525,Z525⟩,⟨(R u32 Z1395 32),(R (R Z5281 u87 87) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2388,Z6442,Z2388,Z2388⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7829 u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4628,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1762 u106 106),Z5493,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2506,(R Z6694 u46 46),Z2506,Z2506⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u87 87),(R Z4995 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u103 Z2016 103),Z5822,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2755 53),(R (R Z7234 u24 24) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4050 u15 15) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,(R (R Z5174 u86 86) u120 120),Z1296,Z1296⟩,⟨Z2225,(R Z6193 u30 30),Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R (R Z7642 u24 24) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4296,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,Z5315,Z1481,Z1481⟩,⟨(R u103 Z2435 103),(R (R Z6490 u24 24) u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3245⟩,⟨⟨(R u78 Z704 78),(R Z4720 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1818,(R Z5546 u106 106),Z1818,Z1818⟩,⟨Z2599,Z6787,Z2599,Z2599⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z5029 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2058 103),(R Z5865 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2810 53),(R Z7399 u24 24),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4092 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R Z5210 u87 87),Z1330,Z1330⟩,⟨Z2249,(R Z6290 u64 64),Z2249,Z2249⟩,⟨(R u124 Z3084 124),(R Z7673 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4368,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5389,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2461,(R Z6550 u30 30),Z2461,Z2461⟩,Z3327⟩,⟨⟨(R Z757 u95 95),(R (R Z4919 u15 15) u86 86),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R (R Z6880 u46 46) u64 64),Z2659,Z2659⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4945 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u53 Z2722 53),Z7042,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3831,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R Z5071 u86 86) u87 87),Z1141,Z1141⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u121 Z2931 121),(R Z7501 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4185 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,(R (R Z5248 u87 87) u106 106),Z1375,Z1375⟩,⟨Z2325,(R Z6362 u30 30),Z2325,Z2325⟩,⟨(R u124 Z3104 124),(R (R Z7759 u30 30) u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z640,(R (R Z4576 u106 106) u120 120),Z640,Z640⟩,⟨Z1720,Z5453,Z1720,Z1720⟩,⟨Z2494,(R Z6650 u64 64),Z2494,Z2494⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,(R Z4967 u15 15),Z935,Z935⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R Z7127 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R u121 Z1265 121),(R Z5131 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2208,Z6118,Z2208,Z2208⟩,⟨(R u57 Z2953 57),(R Z7570 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,(R (R Z4238 u87 87) u120 120),Z532,Z532⟩,⟨Z1423,(R (R Z5288 u87 87) u120 120),Z1423,Z1423⟩,⟨(R Z2395 u106 106),(R (R Z6454 u24 24) u30 30),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3197,(R (R Z7845 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z692 78),Z4648,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1787 u39 39),(R Z5505 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3739,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R Z5012 u15 15) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2023 103),(R Z5833 u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2759 53),(R Z7274 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4058 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),(R Z5186 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2232,Z6214,Z2232,Z2232⟩,⟨(R u57 Z3015 57),(R (R Z7647 u24 24) u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4311,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z5326,Z1498,Z1498⟩,⟨Z2439,(R Z6494 u30 30),Z2439,Z2439⟩,(R Z3263 u95 95)⟩,⟨⟨Z736,(R (R (R Z4904 u15 15) u86 86) u87 87),Z736,Z736⟩,⟨(R u4 Z1828 4),Z5553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,(R Z6818 u24 24),Z2607,Z2607⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z5036 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2067,Z5970,Z2067,Z2067⟩,⟨(R u117 Z2843 117),(R Z7428 u24 24),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4099 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5215 u87 87),Z1336,Z1336⟩,⟨(R Z2266 u60 60),(R Z6302 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3088 124),(R (R Z7678 u24 24) u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4406 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u31 Z1571 31),(R Z5399 u120 120),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6561 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3351⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4923 u15 15) u87 87),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1864 68),Z5579,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,(R Z6905 u24 24),Z2665,Z2665⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R Z4951 u15 15),Z879,Z879⟩,⟨Z1954,(R Z5760 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2727 53),Z7076,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3837,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5087 u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2936 121),(R Z7510 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4194 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,(R Z5257 u87 87),Z1387,Z1387⟩,⟨Z2344,Z6394,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7767 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4598,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1734,(R Z5472 u106 106),Z1734,Z1734⟩,⟨Z2498,Z6666,Z2498,Z2498⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R Z4972 u15 15),Z942,Z942⟩,⟨(R u103 Z2005 103),Z5802,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2747 117),(R Z7159 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3881,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1274 121),(R (R Z5156 u86 86) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,Z6146,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z541,(R Z4252 u87 87),Z541,Z541⟩,⟨(R u124 Z1435 124),(R Z5297 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2407,(R Z6466 u24 24),Z2407,Z2407⟩,Z3205⟩,⟨⟨(R u78 Z696 78),Z4671,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1791 u39 39),Z5524,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6725,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3758,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2027 103),Z5842,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2763 53),(R Z7332 u24 24),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4074 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,(R Z5194 u87 87),Z1317,Z1317⟩,⟨Z2236,Z6234,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R (R Z7651 u24 24) u30 30) u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4330 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),(R Z5336 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2443,Z6526,Z2443,Z2443⟩,(R u124 Z3302 124)⟩,⟨⟨Z744,(R (R Z4909 u15 15) u86 86),Z744,Z744⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R Z6824 u24 24),Z2611,Z2611⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),(R Z5041 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),(R Z7432 u24 24),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4108 u15 15) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R Z5220 u87 87),Z1340,Z1340⟩,⟨(R u124 Z2276 124),Z6318,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R (R Z7683 u24 24) u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4420,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨Z2482,Z6602,Z2482,Z2482⟩,Z3357⟩,⟨⟨Z793,(R (R Z4929 u15 15) u87 87),Z793,Z793⟩,⟨(R u53 Z1891 53),(R Z5666 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2678,(R Z6947 u24 24),Z2678,Z2678⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R Z4935 u15 15) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5679,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 Z2694 124),(R Z6976 u24 24),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3806,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5053 u15 15) u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z7447 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R Z4120 u15 15),Z436,Z436⟩,⟨(R u31 Z1347 31),(R Z5227 u87 87),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨(R u124 Z3097 124),(R Z7719 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4510,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),Z5422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z6626 u64 64),Z2487,Z2487⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R Z4958 u15 15),Z905,Z905⟩,⟨Z1964,(R Z5778 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2735 53),(R Z7095 u24 24),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5105 u86 86) u106 106),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2194,Z6078,Z2194,Z2194⟩,⟨(R u121 Z2942 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4218 u87 87),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1392 u95 95),(R (R (R Z5273 u87 87) u106 106) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u78 Z2378 78),Z6422,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3158,(R Z7817 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z685 78),Z4620,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1750,(R Z5484 u120 120),Z1750,Z1750⟩,⟨Z2503,Z6682,Z2503,Z2503⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z966 u87 87),(R Z4978 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u103 Z2011 103),Z5816,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R Z3899 u15 15),Z334,Z334⟩,⟨Z1282,(R Z5165 u86 86),Z1282,Z1282⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z7638 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u31 Z1461 31),(R (R Z5308 u87 87) u120 120),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2431,(R (R Z6478 u24 24) u46 46),Z2431,Z2431⟩,(R u31 Z3231 31)⟩,⟨⟨(R u78 Z701 78),Z4708,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1805,Z5531,Z1805,Z1805⟩,⟨Z2582,Z6742,Z2582,Z2582⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z5023 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨Z2806,(R (R Z7342 u24 24) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),(R Z4086 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R Z5206 u87 87),Z1326,Z1326⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨(R u121 Z3040 121),(R (R Z7666 u24 24) u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4362,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z5376 u106 106),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2450,(R Z6545 u30 30),Z2450,Z2450⟩,Z3321⟩,⟨⟨(R Z754 u95 95),(R (R Z4915 u15 15) u86 86),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1853 68),Z5566,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,(R Z6840 u30 30),Z2647,Z2647⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4942 u15 15) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),Z5697,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2707 124),(R (R Z7000 u30 30) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3828,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5064 u86 86) u87 87),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4154 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u31 Z1353 31),(R (R Z5231 u87 87) u120 120),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2319 u46 46),(R Z6354 u24 24),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3101 124),(R Z7754 u30 30),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z637,(R Z4564 u106 106),Z637,Z637⟩,⟨Z1706,Z5445,Z1706,Z1706⟩,⟨Z2491,(R Z6638 u46 46),Z2491,Z2491⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u86 86),(R (R Z4962 u15 15) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1970,Z5789,Z1970,Z1970⟩,⟨(R u117 Z2739 117),(R (R Z7114 u24 24) u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3874,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5109 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6094,Z2198,Z2198⟩,⟨Z2946,(R (R Z7563 u46 46) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z526,(R Z4226 u87 87),Z526,Z526⟩,⟨Z1396,(R Z5283 u87 87),Z1396,Z1396⟩,⟨(R u78 Z2389 78),(R Z6446 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7832 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4632,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1763 u106 106),Z5494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z4996 u15 15),Z970,Z970⟩,⟨(R u103 Z2020 103),(R Z5824 u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2756 53),(R (R Z7237 u24 24) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4051 u15 15) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5177 u86 86),Z1302,Z1302⟩,⟨Z2226,(R Z6194 u30 30),Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R (R Z7644 u24 24) u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4299 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),(R Z5317 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u103 Z2436 103),(R (R Z6491 u24 24) u64 64),(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3258⟩,⟨⟨Z732,Z4730,Z732,Z732⟩,⟨(R u4 Z1822 4),(R (R Z5547 u106 106) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,(R Z6789 u46 46),Z2600,Z2600⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z5030 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2060 103),(R Z5871 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2817 53),(R Z7423 u24 24),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4094 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R (R Z5212 u87 87) u106 106),Z1331,Z1331⟩,⟨Z2253,Z6294,Z2253,Z2253⟩,⟨(R u124 Z3085 124),(R (R Z7674 u24 24) u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨(R u31 Z1564 31),Z5390,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2463,(R (R Z6553 u30 30) u46 46),Z2463,Z2463⟩,Z3331⟩,⟨⟨Z758,(R (R Z4920 u15 15) u86 86),Z758,Z758⟩,⟨(R u68 Z1860 68),(R Z5573 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,(R Z6882 u64 64),Z2660,Z2660⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4946 u15 15),Z864,Z864⟩,⟨(R Z1945 u46 46),(R Z5755 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),(R Z7056 u24 24),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3832,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u31 Z1146 31),(R (R Z5072 u86 86) u87 87),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨(R u121 Z2932 121),(R (R Z7502 u24 24) u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4186 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1376,(R Z5249 u87 87),Z1376,Z1376⟩,⟨Z2328,Z6374,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7760 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z641,(R Z4586 u106 106),Z641,Z641⟩,⟨Z1723,(R Z5464 u106 106),Z1723,Z1723⟩,⟨Z2495,Z6654,Z2495,Z2495⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3715,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,(R (R Z4969 u15 15) u106 106),Z938,Z938⟩,⟨Z1974,Z5796,Z1974,Z1974⟩,⟨(R u117 Z2743 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3878,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1268 121),(R (R Z5134 u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z6122 u24 24),Z2210,Z2210⟩,⟨(R u57 Z2954 57),(R Z7572 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z535,(R (R Z4240 u87 87) u120 120),Z535,Z535⟩,⟨(R u124 Z1424 124),(R Z5290 u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2401,(R (R Z6455 u24 24) u30 30),Z2401,Z2401⟩,⟨Z3198,(R (R Z7850 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z693 78),Z4650,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1788 u39 39),Z5508,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3750,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z984 4),(R (R Z5013 u15 15) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2024 103),(R Z5834 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2760 53),(R Z7279 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4064 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),(R (R Z5189 u86 86) u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2233,(R Z6218 u46 46),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7648 u24 24) u30 30) u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4314,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1499 u95 95),Z5328,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2440,Z6510,Z2440,Z2440⟩,(R u124 Z3291 124)⟩,⟨⟨Z738,(R (R Z4905 u15 15) u86 86),Z738,Z738⟩,⟨(R u4 Z1831 4),Z5554,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,(R (R Z6819 u24 24) u30 30),Z2608,Z2608⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3793,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),(R Z5037 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7429 u24 24),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4103 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R Z5216 u87 87),Z1337,Z1337⟩,⟨(R Z2267 u60 60),Z6306,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3089 124),(R Z7679 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4417,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u31 (R Z1579 u15 15) 31),Z5402,(R u31 (R Z1579 u15 15) 31),(R u31 (R Z1579 u15 15) 31)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6562 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3352⟩,⟨⟨(R u78 Z785 78),(R (R Z4925 u15 15) u87 87),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨Z2666,(R Z6934 u24 24),Z2666,Z2666⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z4952 u15 15),Z882,Z882⟩,⟨Z1959,(R (R Z5764 u106 106) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z7077,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3839,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z5092 u86 86) u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R Z6054 u24 24),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2937 121),(R (R Z7511 u24 24) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R Z4198 u87 87),Z493,Z493⟩,⟨(R Z1388 u95 95),(R (R Z5268 u87 87) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,(R Z6398 u64 64),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7768 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4600,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨Z2499,(R Z6670 u64 64),Z2499,Z2499⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z943,(R Z4973 u15 15),Z943,Z943⟩,⟨(R u103 Z2007 103),(R Z5803 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2748 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z311 103),Z3882,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u121 Z1276 121),(R Z5157 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7595 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z543,Z4254,Z543,Z543⟩,⟨(R u124 Z1436 124),(R Z5301 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2413,(R Z6470 u24 24),Z2413,Z2413⟩,Z3206⟩,⟨⟨(R u78 Z697 78),Z4672,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u103 Z1792 103),Z5525,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2560,Z6726,Z2560,Z2560⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3759,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R (R Z5019 u15 15) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2028 103),(R Z5843 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2784 117),(R (R Z7333 u24 24) u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4075 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,(R (R Z5198 u87 87) u106 106),Z1319,Z1319⟩,⟨Z2237,(R Z6246 u24 24),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z7660 u24 24),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4342,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),Z5339,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u103 Z2444 103),(R Z6530 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z746,(R (R (R Z4911 u15 15) u86 86) u106 106),Z746,Z746⟩,⟨(R u4 Z1837 4),Z5560,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R (R Z6825 u24 24) u46 46),Z2613,Z2613⟩,Z3533⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3800,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R Z5043 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2089 57),(R Z5989 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z7433 u24 24) u64 64),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4114 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5221 u87 87),Z1341,Z1341⟩,⟨(R u124 Z2278 124),Z6322,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),(R (R (R Z7684 u24 24) u46 46) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4474 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u1 Z1663 1),(R Z5414 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2483,Z6606,Z2483,Z2483⟩,Z3359⟩,⟨⟨(R u78 Z799 78),(R (R Z4930 u15 15) u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5668 u106 106) u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2679,(R Z6971 u24 24),Z2679,Z2679⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30439 ok30439)
