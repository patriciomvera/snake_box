import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s21712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080977169327194190) (lf 90117) (lf 90117)) (node (lf 11068532859376786292772) (lf 125351037141068) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348809) (lf 140752388063326) (lf 53332287348809) (lf 53332287348809)) (lf 3244315)) (node (node (lf 10403029131) (lf 119858310889516) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 1080989263351119972) (lf 34638441930791) (lf 34638441930791)) (lf 141302345490641) (lf 3490135)) (node (node (lf 1253401) (lf 16107044948) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 5903633724897170210836) (lf 55531042086981) (lf 55531042086981)) (lf 130857723052202) (lf 3539327)) (node (node (lf 2886000675) (lf 98961684267060) (lf 2886000675) (lf 2886000675)) (node (lf 114912858300559) (lf 1153018272636338212) (lf 114912858300559) (lf 114912858300559)) (lf 1040507) (lf 98964972814388))) (node (node (node (lf 1597603) (lf 123154362794070) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 131949851967564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765696388194831515674) (lf 999920076709412932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375405)) (node (node (lf 1215980696489771014) (lf 12080627764) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12416622745) (lf 107764756799556) (lf 12416622745) (lf 12416622745)) (lf 9445746397716005126304) (lf 3490145)) (node (node (lf 14563877013) (lf 15033221216) (lf 14563877013) (lf 14563877013)) (node (lf 927851487757353094) (lf 7305703369191469744150) (lf 927851487757353094) (lf 927851487757353094)) (lf 15906676909) (lf 835589)) (node (node (lf 125905692565667) (lf 1026919679543509044) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843418185) (lf 1153035864956862502) (lf 62127843418185) (lf 62127843418185)) (lf 1720444884832075870) (lf 123154362794038))) (node (node (node (lf 1171591) (lf 119855828156506) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 123151745466452) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53332690034775) (lf 140752254009424) (lf 53332690034775) (lf 53332690034775)) (lf 3375425)) (node (node (lf 10805715087) (lf 12482953274) (lf 10805715087) (lf 10805715087)) (node (lf 139100906021037) (lf 140750105968652) (lf 139100906021037) (lf 139100906021037)) (lf 15369535652) (lf 3391851)) (node (node (lf 10805797005) (lf 8855247897879028072492) (lf 10805797005) (lf 10805797005)) (node (lf 14564270279) (lf 140752253534230) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992464) (lf 94563100622853)) (node (node (lf 1384489) (lf 119855223881782) (lf 1384489) (lf 1384489)) (node (lf 1080987069898621072) (lf 990906279042613296) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3547567) (lf 1080966174076698682))) (node (node (node (lf 1646725) (lf 138546787434503) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 1080987063388209238) (lf 3959873587) (lf 3959873587)) (lf 15034212558) (lf 3440973)) (node (node (lf 10403111059) (lf 16912449612) (lf 10403111059) (lf 10403111059)) (node (lf 3825606689) (lf 990888684574605326) (lf 3825606689) (lf 3825606689)) (lf 893003) (lf 3449251)) (node (node (lf 14832607381) (lf 94566456393772) (lf 14832607381) (lf 14832607381)) (node (lf 59928820162629) (lf 999902482107449376) (lf 59928820162629) (lf 59928820162629)) (lf 811091) (lf 1135001673023848492)) (node (node (lf 12416589993) (lf 8412697184591615311930) (lf 12416589993) (lf 12416589993)) (node (lf 102762974708232082422267924) (lf 972881985733853246) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3244303) (lf 125353386082380)))) (node (node (node (node (lf 548871) (lf 119855827861588) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 123151745466444) (lf 97318390292645) (lf 97318390292645)) (node (lf 103971162662587912732344344) (lf 1153030369009254462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244321)) (node (node (lf 13624270987) (lf 138550008840236) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 103363623280654) (lf 34638307581975) (lf 34638307581975)) (lf 141302345474265) (lf 3277145)) (node (node (lf 5972893719) (lf 15033172054) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115943860034904068) (lf 6493992585651732906004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7584194637) (lf 1089590)) (node (node (lf 11476967587) (lf 1080962874132234292) (lf 11476967587) (lf 11476967587)) (node (lf 131405666967695) (lf 140750106165284) (lf 131405666967695) (lf 131405666967695)) (lf 1711436586065756268) (lf 1135006071070359604))) (node (node (node (lf 172037) (lf 138547525812310) (lf 172037) (lf 172037)) (node (lf 11879669903) (lf 1008919572671807566) (lf 11879669903) (lf 11879669903)) (node (lf 121510733373595) (lf 8191291226307494019142) (lf 121510733373595) (lf 121510733373595)) (lf 3375413)) (node (node (lf 1187857) (lf 688182) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909018) (lf 14765490275) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 843875) (lf 3424613)) (node (node (lf 1269787) (lf 15301656676) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 120958896750614) (lf 4899528773) (lf 4899528773)) (lf 7584211047) (lf 16107233392)) (node (node (lf 6641602578041397330052) (lf 102263037575222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101553310987325458780586000) (lf 855787295105073200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249050865) (lf 131950321729590))) (node (node (node (lf 335879) (lf 1080987063388209159) (lf 335879) (lf 335879)) (node (lf 3288702993) (lf 119855223881812) (lf 3288702993) (lf 3288702993)) (node (lf 69825498701911) (lf 1153043564893814872) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 11879456909) (lf 12483084346) (lf 11879456909) (lf 11879456909)) (node (lf 16980091061) (lf 1153035863212032012) (lf 16980091061) (lf 16980091061)) (lf 13208364209916567371846) (lf 3408241)) (node (node (lf 12684845205) (lf 8043618180232095678508) (lf 12684845205) (lf 12684845205)) (node (lf 1663051) (lf 1153025968546758682) (lf 1663051) (lf 1663051)) (lf 132507191877809) (lf 94567060373548)) (node (node (lf 7046766631) (lf 1008908577555447866) (lf 7046766631) (lf 7046766631)) (node (lf 5704933395) (lf 120958091067440) (lf 5704933395) (lf 5704933395)) (lf 3227913) (lf 102263037575175))) (node (node (node (lf 1384601) (lf 1135039056419192944) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 8855446081551400173658) (lf 31339638464533) (lf 31339638464533)) (lf 53332690018337) (lf 3457359)) (node (node (lf 10182836929063844724740) (lf 119860592590926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1441185969377509408) (lf 140750105985038) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 909387) (lf 3391869)) (node (node (lf 990895282853200020) (lf 8265123224305089069100) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12249124497688531386380) (lf 990900780410650656) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389566565) (lf 94567060717612)) (node (node (lf 3959775267) (lf 1008908579568877626) (lf 3959775267) (lf 3959775267)) (node (lf 52232775720983) (lf 140750643232836) (lf 52232775720983) (lf 52232775720983)) (lf 3195157) (lf 131950455947340)))) (node (node (node (node (lf 1138823) (lf 131948912214021) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 119855223881804) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272265) (lf 999920076306759742) (lf 15101272265) (lf 15101272265)) (lf 3506467)) (node (node (lf 1155085) (lf 12080218164) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 103364831240224) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 141302345474209) (lf 3440987)) (node (node (lf 3825475609) (lf 1032278) (lf 3825475609) (lf 3825475609)) (node (lf 125357748953220) (lf 140750106034196) (lf 125357748953220) (lf 125357748953220)) (lf 7315693613) (lf 13825531982)) (node (node (lf 55528894275619) (lf 98964502904884) (lf 55528894275619) (lf 55528894275619)) (node (lf 8781587041621250719886) (lf 1153035864822644772) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1711436586065756268) (lf 5100716037))) (node (node (node (lf 1220741) (lf 1026940570734198874) (lf 1220741) (lf 1220741)) (node (lf 16040583345) (lf 981897976920883278) (lf 16040583345) (lf 16040583345)) (node (lf 120960977551514) (lf 8191327255104513048646) (lf 120960977551514) (lf 120960977551514)) (lf 3424567)) (node (node (lf 5435957263) (lf 15301640246) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 17181409403) (lf 105015911211163) (lf 105015911211163)) (lf 59930430971941) (lf 3359079)) (node (node (lf 1270064574753816586) (lf 16107044966) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5436416069) (lf 990899680227917846) (lf 5436416069) (lf 5436416069)) (lf 7449927759) (lf 16912539772)) (node (node (lf 8412526040113757855876) (lf 8456339510) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 132506252353743) (lf 140750106263600) (lf 132506252353743) (lf 132506252353743)) (lf 141304157569248) (lf 102263641702458))) (node (node (node (lf 79791760605869320014184452) (lf 123154363039840) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686381) (lf 131948912361556) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451407) (lf 140752387375198) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 14027202705) (lf 13825065036) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 6493929531958414721038) (lf 4228341815) (lf 4228341815)) (lf 62129454243881) (lf 3506545)) (node (node (lf 14832607387) (lf 981879282807177260) (lf 14832607387) (lf 14832607387)) (node (lf 6107521035) (lf 846773497706709024) (lf 6107521035) (lf 6107521035)) (lf 1153054011731837104) (lf 981879285692973100)) (node (node (lf 3825606697) (lf 981886979388637242) (lf 3825606697) (lf 3825606697)) (node (lf 48933972369429) (lf 855787295641944120) (lf 48933972369429) (lf 48933972369429)) (lf 3178765) (lf 5637767175))) (node (node (node (lf 1138699) (lf 138547525828732) (lf 1138699) (lf 1138699)) (node (lf 11363716796102272647188) (lf 1026940570264436826) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1585320401457315872) (lf 3260753)) (node (node (lf 12147957909) (lf 131955220676686) (lf 12147957909) (lf 12147957909)) (node (lf 97322144410151951708749891) (lf 8191291195521168441358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 614443) (lf 3506557)) (node (node (lf 1318945) (lf 1008900882987483180) (lf 1318945) (lf 1318945)) (node (lf 52232238784583) (lf 990910676015448096) (lf 52232238784583) (lf 52232238784583)) (lf 7852564533) (lf 98961147199495)) (node (node (lf 11611234467) (lf 1135009369135480890) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 999913479102775376) (lf 52232641372183) (lf 52232641372183)) (lf 3326229) (lf 8456339463)))) (node (node (node (node (lf 1335435) (lf 8456404999) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 123153758814284) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905947) (lf 7674737355146901635140) (lf 52232909905947) (lf 52232909905947)) (lf 3162407)) (node (node (lf 81000834017446539126980612) (lf 123157382692916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655849) (lf 140749300326448) (lf 3825655849) (lf 3825655849)) (lf 141302345375905) (lf 3162463)) (node (node (lf 10805780631) (lf 131956025983066) (lf 10805780631) (lf 10805780631)) (node (lf 98531217785703672605851654) (lf 120956212019220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 1106006)) (node (node (lf 88255274378863047984037892) (lf 8855419039062914973748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 140750106181670) (lf 1712209) (lf 1712209)) (lf 140754468831420) (lf 9060384822))) (node (node (node (lf 122887) (lf 1080983764853276677) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 1135020364117360718) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16980353243) (lf 1153043563685855302) (lf 16980353243) (lf 16980353243)) (lf 3440955)) (node (node (lf 3288604689) (lf 1032246) (lf 3288604689) (lf 3288604689)) (node (lf 103916399665325) (lf 990879888347234316) (lf 103916399665325) (lf 103916399665325)) (lf 107598382910851810972958756) (lf 3211625)) (node (node (lf 12550627467) (lf 16107159664) (lf 12550627467) (lf 12550627467)) (node (lf 7047094345) (lf 8191291199919214952470) (lf 7047094345) (lf 7047094345)) (lf 1958095) (lf 94566925910060)) (node (node (lf 88859811120682653817520134) (lf 131948912214070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1008921229322158224) (lf 1153029268558086192) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227907) (lf 1008908580172857402))) (node (node (node (lf 1646727) (lf 1135032459349426276) (lf 1646727) (lf 1646727)) (node (lf 3691421747) (lf 1026940568519524438) (lf 3691421747) (lf 3691421747)) (lf 123160269373646) (lf 3162439)) (node (node (lf 5570207763) (lf 15033172044) (lf 5570207763) (lf 5570207763)) (node (lf 1564858) (lf 990879888481452046) (lf 1564858) (lf 1564858)) (lf 13282160193960348811304) (lf 3473779)) (node (node (lf 14832377997) (lf 94566456328236) (lf 14832377997) (lf 14832377997)) (node (lf 14698504387) (lf 855787294031331360) (lf 14698504387) (lf 14698504387)) (lf 1153054011597390000) (lf 1026915281966759980)) (node (node (lf 11879653543) (lf 981886979388653626) (lf 11879653543) (lf 11879653543)) (node (lf 64327403610133) (lf 990899682509619256) (lf 64327403610133) (lf 64327403610133)) (lf 3293453) (lf 123154362794060))) (node (node (node (lf 5033271307) (lf 11543347244) (lf 5033271307) (lf 5033271307)) (node (lf 103366442524836) (lf 1026943868799320160) (lf 103366442524836) (lf 103366442524836)) (lf 141302345490653) (lf 3473749)) (node (node (lf 84023517546404981246148614) (lf 14630469716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 46734412128323) (lf 999920073085534222) (lf 46734412128323) (lf 46734412128323)) (lf 1941675) (lf 3408255)) (node (node (lf 15100813465) (lf 8043618184630142189620) (lf 15100813465) (lf 15100813465)) (node (lf 52232104501263) (lf 846773497975144484) (lf 52232104501263) (lf 52232104501263)) (lf 1777849) (lf 981883683873701940)) (node (node (lf 12550758563) (lf 1135020364117164108) (lf 12550758563) (lf 12550758563)) (node (lf 12617996332616565440534) (lf 140751985410136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3277079) (lf 113258758062158))))) (node (node (node (node (node (lf 548869) (lf 1135020364855738446) (lf 548869) (lf 548869)) (node (lf 11068532859376786292748) (lf 6845792332) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332287348761) (lf 17181409384) (lf 53332287348761) (lf 53332287348761)) (lf 3277083)) (node (node (lf 11476770955) (lf 123156845821996) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930775) (lf 138546921832550) (lf 34638441930775) (lf 34638441930775)) (lf 123710025113761) (lf 3178841)) (node (node (lf 1677910037) (lf 16912449620) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 7969669061156398088212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 9060139013)) (node (node (lf 3422904355) (lf 981883680853688372) (lf 3422904355) (lf 3422904355)) (node (lf 122609573945543) (lf 7231952429390097743908) (lf 122609573945543) (lf 122609573945543)) (lf 1007707) (lf 98962892029959))) (node (node (node (lf 7158066364012550996100) (lf 125353251864662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 138546921832524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825607806998102042) (lf 120959433244740) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440941)) (node (node (lf 9961593089371192508422) (lf 12482723894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716906541208) (lf 108864268427334) (lf 101716906541208) (lf 101716906541208)) (lf 9445746397715736690848) (lf 3514795)) (node (node (lf 12416458905) (lf 131956428636256) (lf 12416458905) (lf 12416458905)) (node (lf 109964519030918) (lf 7674638250666331865110) (lf 109964519030918) (lf 109964519030918)) (lf 16980484269) (lf 1106022)) (node (node (lf 125906229436579) (lf 1080962875072053300) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192781) (lf 1153043561538371622) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884832075838) (lf 125351036895237))) (node (node (node (lf 1237127) (lf 1026943869269082208) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 125351037157460) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53332690034767) (lf 1153043564356943952) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 11879456911) (lf 119859250413626) (lf 11879456911) (lf 11879456911)) (node (lf 16980091067) (lf 1153025967607234572) (lf 16980091067) (lf 16980091067)) (lf 129757741613220) (lf 3457387)) (node (node (lf 12684894363) (lf 810742499382820908) (lf 12684894363) (lf 12684894363)) (node (lf 14027399365) (lf 1153043560464629782) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510992432) (lf 94566926090284)) (node (node (lf 2751782949) (lf 123153758814262) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 8191291214212866113584) (lf 5839167571) (lf 5839167571)) (lf 3383707) (lf 1135009369605242938))) (node (node (node (lf 1253521) (lf 138547525812326) (lf 1253521) (lf 1253521)) (node (lf 3691405347) (lf 123153758814294) (lf 3691405347) (lf 3691405347)) (lf 14967062734) (lf 3457357)) (node (node (lf 1220629) (lf 1032268) (lf 1220629) (lf 1220629)) (node (lf 175926021652528) (lf 8191147080333092323342) (lf 175926021652528) (lf 175926021652528)) (lf 892971) (lf 3187075)) (node (node (lf 14832607373) (lf 981879282807259180) (lf 14832607373) (lf 14832607373)) (node (lf 44535388872717) (lf 140750106132512) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 1135001673158066220)) (node (node (lf 1400875) (lf 981886981804605498) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 120959031279678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260687) (lf 8926314572)))) (node (node (node (node (lf 155659) (lf 123154362794068) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 1008926169741606988) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691760790363645214744) (lf 990906279982137406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277089)) (node (node (lf 11476885643) (lf 11543756844) (lf 11476885643) (lf 11476885643)) (node (lf 11437260579666835947558) (lf 103364025933844) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 123709890961569) (lf 3342681)) (node (node (lf 2214797333) (lf 15301640278) (lf 2214797333) (lf 2214797333)) (node (lf 109964384813188) (lf 6789140490831622602772) (lf 109964384813188) (lf 109964384813188)) (lf 7584194605) (lf 1105974)) (node (node (lf 93469629776035) (lf 98964502839348) (lf 93469629776035) (lf 93469629776035)) (node (lf 122609439662223) (lf 1153025969217847332) (lf 122609439662223) (lf 122609439662223)) (lf 1711436586065756268) (lf 98964502642695))) (node (node (node (lf 303109) (lf 9060728918) (lf 303109) (lf 303109)) (node (lf 12819243175) (lf 113258154082382) (lf 12819243175) (lf 12819243175)) (node (lf 122060556427466) (lf 936857581124190278) (lf 122060556427466) (lf 122060556427466)) (lf 3424565)) (node (node (lf 1140973581) (lf 704566) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751532957843482) (lf 122058407960670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 811075) (lf 3457381)) (node (node (lf 50031738707987) (lf 131956697071716) (lf 50031738707987) (lf 50031738707987)) (node (lf 5436416071) (lf 140750106050582) (lf 5436416071) (lf 5436416071)) (lf 8523751535) (lf 16912449541)) (node (node (lf 8412490009117514285188) (lf 5637767222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101553901283135817486237712) (lf 936852088397889584) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249050849) (lf 131950455947318))) (node (node (node (lf 335889) (lf 1080987064931844192) (lf 335889) (lf 335889)) (node (lf 7583703085) (lf 1080987063388209236) (lf 7583703085) (lf 7583703085)) (node (lf 69825498701903) (lf 122060555485278) (lf 69825498701903) (lf 69825498701903)) (lf 3490115)) (node (node (lf 14026940557) (lf 131953878499386) (lf 14026940557) (lf 14026940557)) (node (lf 16980091053) (lf 140752253452300) (lf 16980091053) (lf 16980091053)) (lf 13208364209366475784230) (lf 3441009)) (node (node (lf 14832328853) (lf 837764097147093036) (lf 14832328853) (lf 14832328853)) (node (lf 5302231115) (lf 990906277566218266) (lf 5302231115) (lf 5302231115)) (lf 132507057660081) (lf 94563771711493)) (node (node (lf 3288670245) (lf 102263037722682) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 140752253747248) (lf 6107619411) (lf 6107619411)) (lf 3260681) (lf 113254932774917))) (node (node (node (lf 1646745) (lf 131949851967495) (lf 1646745) (lf 1646745)) (node (lf 11363446580124630417428) (lf 1008926171754922074) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53332689952801) (lf 3178833)) (node (node (lf 10182981044251920580612) (lf 123159127523406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175925618933792) (lf 990900779202691086) (lf 175925618933792) (lf 175925618933792)) (lf 909355) (lf 3416479)) (node (node (lf 990895282853200012) (lf 8855419034664868462636) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12249124496039062568972) (lf 1153030366995988512) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389566549) (lf 98964972421172)) (node (node (lf 3959775243) (lf 8855464078357723643962) (lf 3959775243) (lf 3959775243)) (node (lf 48934106488855) (lf 140750777450566) (lf 48934106488855) (lf 48934106488855)) (lf 3227925) (lf 138547391594572)))) (node (node (node (node (lf 1204359) (lf 131950455947348) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 1026943867054456908) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101272217) (lf 140752253861950) (lf 15101272217) (lf 15101272217)) (lf 3178789)) (node (node (lf 42334217707533) (lf 12080283700) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 103365099675684) (lf 1515577) (lf 1515577)) (lf 141302345441489) (lf 3473755)) (node (node (lf 5972959257) (lf 123159932829786) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 1153025968144105492) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 688133)) (node (node (lf 55528894308389) (lf 1008905279020646452) (lf 55528894308389) (lf 55528894308389)) (node (lf 8781650092566125297806) (lf 999920074561929252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 208915598835820) (lf 8926101558))) (node (node (node (lf 1351813) (lf 1026940570868416602) (lf 1351813) (lf 1351813)) (node (lf 16040468623) (lf 8412724217184495861838) (lf 16040468623) (lf 16040468623)) (node (lf 122060489179290) (lf 999920076843630662) (lf 122060489179290) (lf 122060489179290)) (lf 3277113)) (node (node (lf 2214731789) (lf 835638) (lf 2214731789) (lf 2214731789)) (node (lf 104466222637226) (lf 140750239850558) (lf 104466222637226) (lf 104466222637226)) (lf 57731139018789) (lf 3424615)) (node (node (lf 1270064576834265106) (lf 16912449638) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5973286981) (lf 990900779739562006) (lf 5973286981) (lf 5973286981)) (lf 8523735119) (lf 1089662)) (node (node (lf 1368103) (lf 113258154016822) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 1153025970023153712) (lf 132506252353737) (lf 132506252353737)) (lf 3162371) (lf 927843786880041018))) (node (node (node (lf 1187975) (lf 125353251881060) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 131949851967572) (lf 16174686377) (lf 16174686377)) (lf 69825364418639) (lf 3260741)) (node (node (lf 1204243) (lf 688204) (lf 1204243) (lf 1204243)) (node (lf 8523341883) (lf 8191029986742780477454) (lf 8523341883) (lf 8523341883)) (lf 62129454227529) (lf 3359091)) (node (node (lf 10805747853) (lf 1008900880974053420) (lf 10805747853) (lf 10805747853)) (node (lf 13893198019) (lf 990888685782564896) (lf 13893198019) (lf 13893198019)) (lf 1085498367919390896) (lf 1008900883457245228)) (node (node (lf 7046832169) (lf 1008908577555513402) (lf 7046832169) (lf 7046832169)) (node (lf 46734814781461) (lf 936852088934760504) (lf 46734814781461) (lf 46734814781461)) (lf 3195149) (lf 9060384844))) (node (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 119855223980122) (lf 103916265447573) (lf 103916265447573)) (lf 1585320401457250336) (lf 3342673)) (node (node (lf 810731505810817156) (lf 138552290541646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13356277955) (lf 1153035863346249742) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3539325)) (node (node (lf 6509830169) (lf 1080958477025542188) (lf 6509830169) (lf 6509830169)) (node (lf 44535523106831) (lf 1153040262600785952) (lf 44535523106831) (lf 44535523106831)) (lf 7852433461) (lf 98965106819124)) (node (node (lf 12550774955) (lf 113255335444556) (lf 12550774955) (lf 12550774955)) (node (lf 12617996333166656897094) (lf 140751448539216) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3162391) (lf 9060728908)))) (node (node (node (node (lf 1597579) (lf 9060728916) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 1080989262411497548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696389844703002698) (lf 990900782826569796) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227943)) (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639449) (lf 140749300523056) (lf 3825639449) (lf 3825639449)) (lf 9445746397716005191888) (lf 3318163)) (node (node (lf 12416393367) (lf 138553095848026) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 140752253517844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980517101) (lf 14630838362)) (node (node (lf 88255274414891845003001860) (lf 981883683269722164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412365) (lf 1153025969352065062) (lf 53331750412365) (lf 53331750412365)) (lf 140754468700348) (lf 8926183478))) (node (node (node (lf 188423) (lf 1080983766262743130) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 113258154213454) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16980386013) (lf 8191327260602071187536) (lf 16980386013) (lf 16980386013)) (lf 3506491)) (node (node (lf 5436088337) (lf 12482871354) (lf 5436088337) (lf 5436088337)) (node (lf 12685107381) (lf 990888684440387596) (lf 12685107381) (lf 12685107381)) (lf 107598678076771388835266596) (lf 3228009)) (node (node (lf 14698111115) (lf 16912466044) (lf 14698111115) (lf 14698111115)) (node (lf 7047159881) (lf 1153035863883120662) (lf 7047159881) (lf 7047159881)) (lf 1974385) (lf 94567060127788)) (node (node (lf 10847144912192706764806) (lf 8456405046) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1080978823360086160) (lf 990900781484392496) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3260675) (lf 1026922976333217797))) (node (node (node (lf 1187973) (lf 125352782102533) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 1080983764853276758) (lf 3959857203) (lf 3959857203)) (lf 123160269373646) (lf 3260743)) (node (node (lf 1812127763) (lf 15301640268) (lf 1812127763) (lf 1812127763)) (node (lf 4228325425) (lf 1153009475066789902) (lf 4228325425) (lf 4228325425)) (lf 13282160193960214593576) (lf 3506547)) (node (node (lf 14832607393) (lf 94563772039212) (lf 14832607393) (lf 14832607393)) (node (lf 44535388921925) (lf 936852087324147744) (lf 44535388921925) (lf 44535388921925)) (lf 958563) (lf 94566926303276)) (node (node (lf 12416524455) (lf 1008908577555529786) (lf 12416524455) (lf 12416524455)) (node (lf 64327135043605) (lf 120958627938360) (lf 64327135043605) (lf 64327135043605)) (lf 3326221) (lf 125351037075461))) (node (node (node (lf 1812062219) (lf 113261241024556) (lf 1812062219) (lf 1812062219)) (node (lf 103366442524820) (lf 1080987064327864416) (lf 103366442524820) (lf 103366442524820)) (lf 123710025212065) (lf 3490133)) (node (node (lf 83573018345606) (lf 15033172052) (lf 83573018345606) (lf 83573018345606)) (node (lf 55530505150531) (lf 140752253468686) (lf 55530505150531) (lf 55530505150531)) (lf 1958091) (lf 3441023)) (node (node (lf 15100813457) (lf 8855274923874838855732) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 7231916400593078714404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248755897) (lf 1008905281503756340)) (node (node (lf 1417261) (lf 113258154016844) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 122060556173406) (lf 1777753) (lf 1777753)) (lf 3326231) (lf 1008919575289135182))))) (node (node (node (node (node (lf 90119) (lf 113258758389838) (lf 90119) (lf 90119)) (node (lf 11068532857727317475340) (lf 131948912214092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 1153029269497610302) (lf 53332287332425) (lf 53332287332425)) (lf 3178785)) (node (node (lf 13624254603) (lf 125355869110316) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 1135039055949430896) (lf 31339772698647) (lf 31339772698647)) (lf 141302345490593) (lf 3211609)) (node (node (lf 2214797335) (lf 1032276) (lf 2214797335) (lf 2214797335)) (node (lf 97926681079912863791333380) (lf 7969714097152671875092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584194661) (lf 11543830572)) (node (node (lf 87650737709102135901454371) (lf 1008905279020564532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912858267791) (lf 120958896865316) (lf 114912858267791) (lf 114912858267791)) (lf 1007675) (lf 1080962874132037637))) (node (node (node (lf 1089541) (lf 125353386082390) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 113258154065998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610379350219) (lf 140752253911108) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 13892706443) (lf 622646) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 114361826566224) (lf 1531963) (lf 1531963)) (lf 9445746396616225063072) (lf 3375461)) (node (node (lf 14563942553) (lf 138553498501216) (lf 14563942553) (lf 14563942553)) (node (lf 113263121064070) (lf 990888685111476246) (lf 113263121064070) (lf 113263121064070)) (lf 1135039063399366828) (lf 16107044869)) (node (node (lf 125906229469349) (lf 102259682132022) (lf 125906229469349) (lf 125906229469349)) (node (lf 53331750395921) (lf 846777896827027504) (lf 53331750395921) (lf 53331750395921)) (lf 1720444884831944766) (lf 125353251864630))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 131948912230484) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 999920078051590232) (lf 69825498701915) (lf 69825498701915)) (lf 3473729)) (node (node (lf 14026940559) (lf 123157785346106) (lf 14026940559) (lf 14026940559)) (node (lf 12685058221) (lf 1153030365653811212) (lf 12685058221) (lf 12685058221)) (lf 61029942616103) (lf 3285391)) (node (node (lf 14832378011) (lf 94563100704812) (lf 14832378011) (lf 14832378011)) (node (lf 14564270277) (lf 1153018271965249562) (lf 14564270277) (lf 14564270277)) (lf 13577312605488510795824) (lf 927836090298646572)) (node (node (lf 3288670247) (lf 131949851967542) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 1153035865627951152) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 1135009369739460666))) (node (node (node (lf 1384593) (lf 8456552455) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 125352782102614) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3490125)) (node (node (lf 46732801122323) (lf 13825114190) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926021652512) (lf 1153018271159943182) (lf 175926021652512) (lf 175926021652512)) (lf 909411) (lf 3219847)) (node (node (lf 846764701211852940) (lf 1008900880974135340) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12249124497688531386436) (lf 1153025968949411872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 679987) (lf 94566456066053)) (node (node (lf 3020251171) (lf 8412724206189379584058) (lf 3020251171) (lf 3020251171)) (node (lf 48934106587159) (lf 999903583498125374) (lf 48934106587159) (lf 48934106587159)) (lf 3326223) (lf 131948912148485)))) (node (node (node (node (lf 548875) (lf 125353386082388) (lf 548875) (lf 548875)) (node (lf 103915728511141) (lf 1026940568519524428) (lf 103915728511141) (lf 103915728511141)) (node (lf 12691792317210438467608) (lf 1153035866567475262) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326241)) (node (node (lf 13624369291) (lf 12080037940) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579666835947542) (lf 103364160151574) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 141302345474257) (lf 3359067)) (node (node (lf 3825410069) (lf 16107044950) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 7231862348601457147924) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389501029) (lf 12483354682)) (node (node (lf 1351717) (lf 1026919677798547508) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 990899681167441956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 208915598884980) (lf 102263507337270))) (node (node (node (lf 565253) (lf 1008926172358901850) (lf 565253) (lf 565253)) (node (lf 11879637135) (lf 8265123242996786741326) (lf 11879637135) (lf 11879637135)) (node (lf 122060556427418) (lf 1153035867104346182) (lf 122060556427418) (lf 122060556427418)) (lf 3473717)) (node (node (lf 2214731791) (lf 14630469686) (lf 2214731791) (lf 2214731791)) (node (lf 11585104749883086422042) (lf 12617318499) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 811043) (lf 3506533)) (node (node (lf 50031738707979) (lf 138553766936676) (lf 50031738707979) (lf 50031738707979)) (node (lf 5973286983) (lf 990896381692985366) (lf 5973286983) (lf 5973286983)) (lf 7584211023) (lf 16912523388)) (node (node (lf 8412526037914533249156) (lf 6845726774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 101553901350691461298454544) (lf 120958896963632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141304224686305) (lf 138547391594550))) (node (node (node (lf 598033) (lf 1135030260460388448) (lf 598033) (lf 598033)) (node (lf 7583703081) (lf 123153758814292) (lf 7583703081) (lf 7583703081)) (node (lf 52232909938767) (lf 140752388325470) (lf 52232909938767) (lf 52232909938767)) (lf 3178821)) (node (node (lf 11879587985) (lf 138550948364346) (lf 11879587985) (lf 11879587985)) (node (lf 1135011022429913260) (lf 1153002877996924942) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 62129454243941) (lf 3457393)) (node (node (lf 12684845197) (lf 927836086473424940) (lf 12684845197) (lf 12684845197)) (node (lf 6107537483) (lf 999920073890840602) (lf 6107537483) (lf 6107537483)) (lf 141303419117745) (lf 94566926172204)) (node (node (lf 3825541157) (lf 927843786276061242) (lf 3825541157) (lf 3825541157)) (node (lf 6107586627) (lf 1153043562209460272) (lf 6107586627) (lf 6107586627)) (lf 3293449) (lf 113258757996620))) (node (node (node (lf 1646761) (lf 131950456062064) (lf 1646761) (lf 1646761)) (node (lf 11363716797751741530148) (lf 1026940568653824090) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 53332287299617) (lf 3211601)) (node (node (lf 83418980840614172431630340) (lf 125358150811726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 1153030365788028942) (lf 1597507) (lf 1597507)) (lf 811083) (lf 3441021)) (node (node (lf 990895282450497676) (lf 981879285223211052) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12249124497688531337228) (lf 990906277968871456) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389566517) (lf 837768495663366196)) (node (node (lf 10994520700901422022666) (lf 1026922978078392378) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232641470535) (lf 972891881338503248) (lf 52232641470535) (lf 52232641470535)) (lf 3277077) (lf 138547525812300)))) (node (node (node (node (lf 1335431) (lf 138547525812308) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 123152148201548) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159866572952) (lf 1153043563148984382) (lf 123159866572952) (lf 123159866572952)) (lf 3195173)) (node (node (lf 9887652990688889487364) (lf 12080300084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655861) (lf 103365233893414) (lf 3825655861) (lf 3825655861)) (lf 123709622460577) (lf 3490139)) (node (node (lf 5973155865) (lf 125358956118106) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 990899680093700116) (lf 56630687948871) (lf 56630687948871)) (lf 8389500973) (lf 1089620)) (node (node (lf 55528894341157) (lf 8265123228703135580212) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125265038) (lf 990888686185218086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141304224522429) (lf 9060319286))) (node (node (node (lf 1613957) (lf 119855693742170) (lf 1613957) (lf 1613957)) (node (lf 12819193999) (lf 1008919574685155406) (lf 12819193999) (lf 12819193999)) (node (lf 139103322218715) (lf 120959567462470) (lf 139103322218715) (lf 139103322218715)) (lf 3359035)) (node (node (lf 3288473613) (lf 16107044918) (lf 3288473613) (lf 3288473613)) (node (lf 103366643761306) (lf 140751447810128) (lf 103366643761306) (lf 103366643761306)) (lf 107598678076773038304280644) (lf 3457383)) (node (node (lf 1270064576834265098) (lf 1032294) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 7047028805) (lf 8191246163922941165590) (lf 7047028805) (lf 7047028805)) (lf 16175194319) (lf 1106046)) (node (node (lf 30239321546787) (lf 5772050486) (lf 30239321546787) (lf 30239321546787)) (node (lf 132506252353681) (lf 7674728336952530599984) (lf 132506252353681) (lf 132506252353681)) (lf 3187075) (lf 102263641767994))) (node (node (node (lf 1253511) (lf 125353386098788) (lf 1253511) (lf 1253511)) (node (lf 16174686353) (lf 138546921832532) (lf 16174686353) (lf 16174686353)) (lf 12913288357932668993614) (lf 3293509)) (node (node (lf 1543675923) (lf 704588) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 1153003977508569102) (lf 8523341879) (lf 8523341879)) (lf 62129454227497) (lf 3391859)) (node (node (lf 12684894357) (lf 94564845715500) (lf 12684894357) (lf 12684894357)) (node (lf 14698537163) (lf 1153018272367902752) (lf 14698537163) (lf 14698537163)) (lf 9445818464107209818288) (lf 1008900883591462956)) (node (node (lf 7046897705) (lf 1080966172667183162) (lf 7046897705) (lf 7046897705)) (node (lf 64327403610181) (lf 999902483718062136) (lf 64327403610181) (lf 64327403610181)) (lf 3244301) (lf 5771984901))) (node (node (node (lf 1812045835) (lf 11543167020) (lf 1812045835) (lf 1812045835)) (node (lf 101716973625493) (lf 1135026961321525338) (lf 101716973625493) (lf 101716973625493)) (lf 123710025212121) (lf 3375445)) (node (node (lf 10256632912558071889926) (lf 13825458254) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 8191327224318187470862) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3359103)) (node (node (lf 6509830161) (lf 1135001672554086444) (lf 6509830161) (lf 6509830161)) (node (lf 61029271347279) (lf 140752253616160) (lf 61029271347279) (lf 61029271347279)) (lf 2105561) (lf 927840488345157684)) (node (node (lf 1532075) (lf 1008919572671742028) (lf 1532075) (lf 1532075)) (node (lf 12617996333166656897046) (lf 120960776110168) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3211543) (lf 113258758045774)))) (node (node (node (node (lf 1335443) (lf 119852807929861) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 125352782102604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765696389844703002650) (lf 891820485338775620) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244331)) (node (node (lf 774698310208405636) (lf 131953475846196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511025036863824265240) (lf 103366441852984) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8302034753247350751392) (lf 3375457)) (node (node (lf 14563877015) (lf 14630764634) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768226848774) (lf 7969714098252183502870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177901) (lf 15033171975)) (node (node (lf 125905424130211) (lf 1008905281033994292) (lf 125905424130211) (lf 125905424130211)) (node (lf 62127843434573) (lf 990899681301659686) (lf 62127843434573) (lf 62127843434573)) (lf 1153060608667254972) (lf 119855693643830))) (node (node (node (lf 319495) (lf 1080983766396960858) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 1080977168723214414) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 138553499295962) (lf 1153040265822011472) (lf 138553499295962) (lf 138553499295962)) (lf 3522875)) (node (node (lf 5436219409) (lf 113262180548666) (lf 5436219409) (lf 5436219409)) (node (lf 139100906021045) (lf 1153018271025725452) (lf 139100906021045) (lf 139100906021045)) (lf 15839568068) (lf 3309929)) (node (node (lf 14698373275) (lf 810742496027377708) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 999920073622405142) (lf 13490512069) (lf 13490512069)) (lf 62129856913489) (lf 837764097616855084)) (node (node (lf 10847144912192639614982) (lf 8456421430) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1080987069898670224) (lf 8191246178216592326704) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3416479) (lf 1026922978548154426))) (node (node (node (lf 1253509) (lf 125353386295396) (lf 1253509) (lf 1253509)) (node (lf 3557187619) (lf 119855223881814) (lf 3557187619) (lf 3557187619)) (lf 15034212570) (lf 3342663)) (node (node (lf 10134659219) (lf 835660) (lf 10134659219) (lf 10134659219)) (node (lf 4228325409) (lf 1153011674090078222) (lf 4228325409) (lf 4228325409)) (lf 909421) (lf 3539315)) (node (node (lf 12684796045) (lf 1008900880974118956) (lf 12684796045) (lf 12684796045)) (node (lf 44535388921869) (lf 972880884343177248) (lf 44535388921869) (lf 44535388921869)) (lf 958547) (lf 1080958476085460997)) (node (node (lf 11879653541) (lf 1026922976333447226) (lf 11879653541) (lf 11879653541)) (node (lf 12544308436063486623812) (lf 140752253812792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162383) (lf 125353251864652))) (node (node (node (lf 2885804043) (lf 11543412780) (lf 2885804043) (lf 2885804043)) (node (lf 101167217803412) (lf 1135032458745266276) (lf 101167217803412) (lf 101167217803412)) (lf 123710025179345) (lf 3539285)) (node (node (lf 10201784454) (lf 15301640276) (lf 10201784454) (lf 10201784454)) (node (lf 46734412161093) (lf 1153043559927758862) (lf 46734412161093) (lf 46734412161093)) (lf 1958059) (lf 3473791)) (node (node (lf 123156108083344) (lf 837768495193604148) (lf 123156108083344) (lf 123156108083344)) (node (lf 100949364644900102929465358) (lf 7969786163542802956324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17181638840) (lf 1008905281637974068)) (node (node (lf 24741897609229) (lf 119852807913548) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 14765490280) (lf 53332287348821) (lf 53332287348821)) (lf 3162395) (lf 1026933973798649934))))) (node (node (node (node (node (lf 155655) (lf 9060401236) (lf 155655) (lf 155655)) (node (lf 11068532859376786243596) (lf 8456405068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287332377) (lf 990900782423916606) (lf 53332287332377) (lf 53332287332377)) (lf 3211553)) (node (node (lf 10403045515) (lf 131952938975276) (lf 10403045515) (lf 10403045515)) (node (lf 30239992635415) (lf 103363489062924) (lf 30239992635415) (lf 30239992635415)) (lf 123709890961617) (lf 3227993)) (node (node (lf 3825410071) (lf 14630469718) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 990879888884105236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389533805) (lf 12080701492)) (node (node (lf 11208532131) (lf 98962892226612) (lf 11208532131) (lf 11208532131)) (node (lf 122609573945487) (lf 999902482375884836) (lf 122609573945487) (lf 122609573945487)) (lf 2072701) (lf 1080962875541815348))) (node (node (node (lf 106501) (lf 131950455947350) (lf 106501) (lf 106501)) (node (lf 12819243179) (lf 981897974504931406) (lf 12819243179) (lf 12819243179)) (node (lf 122610379350171) (lf 990906280519008326) (lf 122610379350171) (lf 122610379350171)) (lf 3522861)) (node (node (lf 927820697673220230) (lf 13825065014) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11585104751532957909034) (lf 118759873077336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 827491) (lf 3391845)) (node (node (lf 14564139161) (lf 15033417824) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 1153018271696814102) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 16107044871)) (node (node (lf 125906229502117) (lf 102260219002934) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843418129) (lf 1153022671488221232) (lf 62127843418129) (lf 62127843418129)) (lf 14093884496544365527102) (lf 9060532278))) (node (node (node (lf 1630343) (lf 1080987063388209157) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 8456421460) (lf 3288703017) (lf 3288703017)) (node (lf 53332690001999) (lf 140752254074968) (lf 53332690001999) (lf 53332690001999)) (lf 3522881)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (node (lf 139100905971885) (lf 8191291194421656813580) (lf 139100905971885) (lf 139100905971885)) (lf 57731273252903) (lf 3375473)) (node (node (lf 10403094669) (lf 94566456148012) (lf 10403094669) (lf 10403094669)) (node (lf 14564335817) (lf 140750106083354) (lf 14564335817) (lf 14564335817)) (lf 13577312604388730732592) (lf 94563637493765)) (node (node (lf 3825541159) (lf 138546921832502) (lf 3825541159) (lf 3825541159)) (node (lf 5704933443) (lf 1153040263674527792) (lf 5704933443) (lf 5704933443)) (lf 3211529) (lf 102263037575173))) (node (node (node (lf 1646737) (lf 1135039055815114757) (lf 1646737) (lf 1646737)) (node (lf 29140480991253) (lf 8412724223781565628506) (lf 29140480991253) (lf 29140480991253)) (lf 53332690018385) (lf 3539277)) (node (node (lf 46732801155093) (lf 13825130574) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926021586976) (lf 1153022669206519822) (lf 175926021586976) (lf 175926021586976)) (lf 1007727) (lf 3375485)) (node (node (lf 990879889287708812) (lf 94566456410156) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12248998395249496195084) (lf 990899680899006496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 13651140117477859147826) (lf 94566456066055)) (node (node (lf 3959791659) (lf 8855446063959214129210) (lf 3959791659) (lf 3959791659)) (node (lf 52232775721031) (lf 140750240579646) (lf 52232775721031) (lf 52232775721031)) (lf 3178773) (lf 131950321729612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060532308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1080983764853276748) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691792317210304249880) (lf 1153040264614051902) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3359011)) (node (node (lf 7453250302387237781643) (lf 102266661453876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437260579666835849238) (lf 103364428587034) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709890896033) (lf 3391835)) (node (node (lf 5972893717) (lf 16912449622) (lf 5972893717) (lf 5972893717)) (node (lf 125357547602052) (lf 1153018271562596372) (lf 125357547602052) (lf 125357547602052)) (lf 7315693645) (lf 1105996)) (node (node (lf 24741763391523) (lf 1080962874132299828) (lf 24741763391523) (lf 24741763391523)) (node (lf 8191291231262545068174) (lf 1153029267752779812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 208915598884972) (lf 102263641554998))) (node (node (node (lf 1155205) (lf 1026940568519524357) (lf 1155205) (lf 1155205)) (node (lf 12819243151) (lf 8412697195586731589710) (lf 12819243151) (lf 12819243151)) (node (lf 999920078253801626) (lf 990910678565584966) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869)) (node (node (lf 3288473615) (lf 15033172022) (lf 3288473615) (lf 3288473615)) (node (lf 103916399583387) (lf 17181409379) (lf 103916399583387) (lf 103916399583387)) (lf 1876069) (lf 3539301)) (node (node (lf 1270046982567772170) (lf 15301853284) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 7047028807) (lf 1153025968278323222) (lf 7047028807) (lf 7047028807)) (lf 8523735143) (lf 16912449543)) (node (node (lf 8412526040113556504708) (lf 131948912148534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461164236816) (lf 999902483181191216) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17248952545) (lf 138547525812278))) (node (node (node (lf 598057) (lf 123153758814215) (lf 598057) (lf 598057)) (node (lf 7583703057) (lf 125352782102612) (lf 7583703057) (lf 7583703057)) (node (lf 69825364451415) (lf 17181671528) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 14027071633) (lf 12483280954) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 5903633721598635327502) (lf 1564735) (lf 1564735)) (lf 62129454243913) (lf 3482023)) (node (node (lf 14832328845) (lf 94563637755948) (lf 14832328845) (lf 14832328845)) (node (lf 6107553867) (lf 140752253567002) (lf 6107553867) (lf 6107553867)) (lf 1153054011731837136) (lf 94567060389932)) (node (node (lf 7046766629) (lf 102260353433658) (lf 7046766629) (lf 7046766629)) (node (lf 6107586579) (lf 140749300367408) (lf 6107586579) (lf 6107586579)) (lf 3326217) (lf 5637767173))) (node (node (node (lf 7379454317793767374980) (lf 138546921832455) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716797751741530132) (lf 8855464095949909688410) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1585320401457315920) (lf 3244369)) (node (node (lf 12147925139) (lf 13825261646) (lf 12147925139) (lf 12147925139)) (node (lf 4765294659) (lf 990906276760911886) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3473789)) (node (node (lf 990895282853150860) (lf 8855446056262632734764) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1695823) (lf 1153035864554209312) (lf 1695823) (lf 1695823)) (lf 7852564565) (lf 98964972601396)) (node (node (lf 1417387) (lf 102263037935674) (lf 1417387) (lf 1417387)) (node (lf 52232641470487) (lf 120960239239248) (lf 52232641470487) (lf 52232641470487)) (lf 3293461) (lf 8456339461)))) (node (node (node (node (lf 1597575) (lf 8456404997) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 1080987063388209228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 140750239891518) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 9887797105876965343236) (lf 119858847760436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772813353) (lf 103365904982064) (lf 31339772813353) (lf 31339772813353)) (lf 141302345441441) (lf 3539291)) (node (node (lf 10268893333) (lf 14630568026) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 999920073488187412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315497005) (lf 1106004)) (node (node (lf 88253503491431971867082756) (lf 8412697181293080428596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092016033906830) (lf 1153018272770555942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140754468831452) (lf 113258757996598))) (node (node (node (lf 1105927) (lf 119855827959898) (lf 1105927) (lf 1105927)) (node (lf 12819161231) (lf 1026933973194670158) (lf 12819161231) (lf 12819161231)) (node (lf 15101305051) (lf 140752253927494) (lf 15101305051) (lf 15101305051)) (lf 3391803)) (node (node (lf 5435957261) (lf 16912449590) (lf 5435957261) (lf 5435957261)) (node (lf 104466155389082) (lf 1152999579327774732) (lf 104466155389082) (lf 104466155389082)) (lf 107598678076773038304280612) (lf 3178857)) (node (node (lf 12550627475) (lf 138554572243056) (lf 12550627475) (lf 12550627475)) (node (lf 5973352521) (lf 1153030366324899862) (lf 5973352521) (lf 5973352521)) (lf 1974511) (lf 810742499852582956)) (node (node (lf 10847144904496058220550) (lf 119852807913526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1080987069898670280) (lf 990899681972748336) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3195139) (lf 981886982408585274))) (node (node (node (lf 1384583) (lf 1080989263820882020) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 1008926169741606998) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123710025195727) (lf 3342661)) (node (node (lf 1812111379) (lf 14630469708) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 1153006176531857422) (lf 69823216705591) (lf 69823216705591)) (lf 13282128667113555558440) (lf 3424627)) (node (node (lf 14832378005) (lf 1080958476085723180) (lf 14832378005) (lf 14832378005)) (node (lf 13893197963) (lf 846777895753285664) (lf 13893197963) (lf 13893197963)) (lf 1153054011731607728) (lf 1026915279751708677)) (node (node (lf 11342766245) (lf 102263037788218) (lf 11342766245) (lf 11342766245)) (node (lf 48933972254741) (lf 140750106329144) (lf 48933972254741) (lf 48933972254741)) (lf 3260685) (lf 123151745384455))) (node (node (node (lf 2885787659) (lf 102266124582956) (lf 2885787659) (lf 2885787659)) (node (lf 846777897163456660) (lf 8855464099248444571744) (lf 846777897163456660) (lf 846777897163456660)) (lf 123710025212113) (lf 3424597)) (node (node (lf 10256777027746147745798) (lf 704596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 1153040261392826382) (lf 1613893) (lf 1613893)) (lf 1941707) (lf 3383707)) (node (node (lf 1297089471455625232) (lf 1080962874132054068) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 52232238784527) (lf 1153043561135718432) (lf 52232238784527) (lf 52232238784527)) (lf 2105529) (lf 98965106901044)) (node (node (lf 1400971) (lf 1026933971449659468) (lf 1400971) (lf 1400971)) (node (lf 12617969311018801217558) (lf 999917877149286488) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3227927) (lf 113255469662213)))) (node (node (node (node (lf 1597587) (lf 119855827861590) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 8456552524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765696389844702937114) (lf 936856481612562500) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309867)) (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 104466221916222) (lf 12416622761) (lf 12416622761)) (lf 9445746397716005191840) (lf 3408225)) (node (node (lf 12416393365) (lf 125359358771296) (lf 12416393365) (lf 12416393365)) (node (lf 927851487757353094) (lf 990879889018322966) (lf 927851487757353094) (lf 927851487757353094)) (lf 16980484325) (lf 15033491552)) (node (node (lf 99517413499043) (lf 8855464075059188760628) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192783) (lf 1153030367398641702) (lf 62128917192783) (lf 62128917192783)) (lf 139104060407996) (lf 119855827861558))) (node (node (node (lf 581639) (lf 1135026961925505114) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 1135020364251758670) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1826911) (lf 999920077514719312) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 9731956877) (lf 12482936890) (lf 9731956877) (lf 9731956877)) (node (lf 12685107373) (lf 120958896668684) (lf 12685107373) (lf 12685107373)) (lf 15839568036) (lf 3359083)) (node (node (lf 10805797013) (lf 8043591158634331406380) (lf 10805797013) (lf 10805797013)) (node (lf 14027399367) (lf 120956346236950) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 837764097751072812)) (node (node (lf 92370185240710) (lf 1008926169741606966) (lf 92370185240710) (lf 92370185240710)) (node (lf 8855446076609906933904) (lf 1153030368069730352) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3514795) (lf 1080966172666970117))) (node (node (node (lf 1384581) (lf 138547391594598) (lf 1384581) (lf 1384581)) (node (lf 3557187603) (lf 1026943867054456918) (lf 3557187603) (lf 3557187603)) (lf 123160269373646) (lf 3375437)) (node (node (lf 10403094675) (lf 16107044940) (lf 10403094675) (lf 10403094675)) (node (lf 4228259873) (lf 1153012773601722382) (lf 4228259873) (lf 4228259873)) (lf 893027) (lf 3252619)) (node (node (lf 14832279693) (lf 1080958476085788716) (lf 14832279693) (lf 14832279693)) (node (lf 42336231399437) (lf 120958896832544) (lf 42336231399437) (lf 42336231399437)) (lf 958515) (lf 1080958477495304236)) (node (node (lf 12416524453) (lf 8265123232001670463546) (lf 12416524453) (lf 12416524453)) (node (lf 12544308436063486623764) (lf 936853188714823742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211535) (lf 125351037075463))) (node (node (node (lf 9597722763) (lf 11543429164) (lf 9597722763) (lf 9597722763)) (node (lf 103366241058964) (lf 125352782119012) (lf 103366241058964) (lf 103366241058964)) (lf 123710025179297) (lf 3424599)) (node (node (lf 10134634630) (lf 835668) (lf 10134634630) (lf 10134634630)) (node (lf 55531042054213) (lf 140747018665998) (lf 55531042054213) (lf 55531042054213)) (lf 1663147) (lf 3506559)) (node (node (lf 2617548835) (lf 927840484519936052) (lf 2617548835) (lf 2617548835)) (node (lf 122609573945547) (lf 990888686051000356) (lf 122609573945547) (lf 122609573945547)) (lf 1024123) (lf 1026919680013271092)) (node (node (lf 11068262641749675245580) (lf 123151745450060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106603593) (lf 17181671612) (lf 48934106603593) (lf 48934106603593)) (lf 3195163) (lf 113258758193230))))))
set_option maxRecDepth 524288 in
private def p21712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16de2db800e9ac70c04287856f06d60244111818d09751a862c086a0854f161415342a98b0a0aa2156c5850559163e2bf858e883f160c20f44238b06108a20dc583083510762c1841c8843160c21044b7894e12da25cc4a7097112ee25384ba8ba7010c2e94ce38082338a11fc1ef047d0c86023832081ff010c07f4cb98a6632e2649c1d7192508660658218837f01140df4323808e0c8a18fc047063d0c960238324835700cc0d540fd808603f2053c041014d0276017809c81e700c407940fb808603ea0d4c033035106c601981b0835b00cc0d641af806606ba185c03506150c3e01a830e861b00d41864c638afe318a044c041011129d62bf8a749a8f00cc6a34d618a3212f26a0c51d1a8116ce2d9800e9abf11fc20a4d5d96c62fcc2368bf89a57043c0168d2a9ab72d8c5eb82e1176102060b7816901020272044c0c5070202226acc37f08c5022604480a69aaf14440ca820098972494222891a94eb160c2c08a749727312c5c984b3184134be25284111a5d351e02b8015035918f631e86491a8d18d62bf863499cf315435246e999ce1ba237ac57f0de916462b4850d0afe16426aac5690a1a162e2bf858a8f1b0b54169878c8c4b1b3c3124d5397122c441348bd69aa30d3c62c4d4f85763536018803304fd352e2fe812e8b1b15fc2c64c9b8796113c20e46f58b16326c37a46698d9e19a2644c44f0b4118d664486349a931bcc2e082e29a570f5c6954d478e02168a6a2c26d0d571aac367862c9a87079c6764d41805e00cc12881ef043d34fe35486e10c4534f612c82950515320e64185669a4f349c0284d3b8a6a0ec42a74d3998fa1902346c68d0dee1a742374c9f993e0d9269bc6cf0d5516d601c85b4899314bc26445c98dbe1724028460d8ce605dc31f860c9a0b0eb4681cd0300a1065e0288d05032d34d635486e10dd934ce08d806e8d0f1a1c2064d318d0617ce37185f29a5f104c0374d118246344236ac6eb0daa159a2e5c5cb00a134660bb8d190bed34ae69580eb1a5b1a142f4c6e50bd134ae199840e9a53014404a8d279a2a171a515c0d501ed28a65148441088611145154a29945228d42268a629453113c2288a289a4b28b42298a569a4729742238a30944f11242258a268ba7047407d4135826a174a690c3b500dd347e14686fb0c631b843184d1d8ae21b5e37086d70acd346e30285dd8dc61772343c6871a331b7c3044d178cda345637285d29a270494688c0cd00dd343e067806e9a1b0c543fe4d0b888a2962684c2f707b920ce419883100dd341e02881991a0b18542e34311806a0c422e5c5cb01d61b142f64c99881e014464c86889a07172436f866e9a0301041214cff818a01ba67ecc5705c533ee093806e99f3079c155423f84a214dc11f458998b215ac270858899ef18f432486968b4b161416b85a499eb03340be467f8dc219fa679c0d100dd33c6324863c8d6b1b3c35a4ca38b0a0b5c65146f58dea32b2677cc7d0dcd33b62c282d1194533ae1e58441083533a606883c100da095a673c6eb0d3d32962548ca499cb14bc2d04ce38186029a670c3150991337e66d82b48bfb1b8c2fe4cdd9932014266dc4ff08611b0e1e583f489e71b0c2794cd98a6e08ea66bc57f0b4910b621b813d085916f62de86e899ab0e742a24cb18b060d342898cb099a707d42804cd18dee1a322d3c5810b4d1a8629985a68b7f16fc35040ff81c203fa667c52b0b4133361fe83f49997144c6624cc98c42080a663c35706a6008a662c5810b12329c2d1c5810a5e168a265c4a909951afe28985938ad6164a2e1c5c30d7e13ca34ac5bf0d29330e2898cc188a2160465f85890dce170c37a8646997f11441a785330b0215742d083bd08351a3e375868e997b16841dec3bd0d1d32ee12585428d671acc37d4cb988a6168265bc6ef0cc71b3c3314cb58dd21bac36445b58b6a17740514cb398aa1b1a658c6f90b7a1a3c37a85c30dce16242ae841a995f14ac656c5810b4532ae12585449953147c25f4c918a423242653cc9b0de91ace37086b28d831b042794ca5862a132a651c261054d0fce1e183f28b4316042d04ca188360da464fc68d0dee197a64ec68d19371bdc3734c998d8a172a190c2f30641325e2f481358dca181a099c135001604ca003c005000e04ba64ac031023e01ba649c187035532460f985008003003400083d70605086601782190139323e13f82a28c2b1b9430a4c8b83ae322a646c12302f9322e0228187037d196637186589913170c2c8c6e70b21321e28f8598990b32142c886e70b8618d436982a709de159a642c4df09c6159c1538c838dae1b8431c4c8180c6105263fc3c307fa0fca63ec6f70c6931ee635846e877b16f437c43b7876e019c1de4c7987360d2c1b44c61894e15c42888c6098ef0a541724c758d1a0f1418085c30cea0f72639c091031a088a638c52305961662637c3fd08dd31b62fb86df0bc1191e2c085330b4117062e0864698d7315434e4c698b1e138c1534c638ada14542c54c5f8b02169231bc58118c6170c3738c5f0c6e16f437c85a498bf0aa42af8c5e98cf1be4632c6eb0c6d318e2c086f50b4931860ca84ba98bf0aac271858a98bb1604346868f0b8616f437386f90b1213742d04c5b89e61be4360c6eb0d8131662c183c50835315e3208c558dee1bd2629c5150b1d) (ReplayFast.packedGroup 6 0x6a20fcc1f905653a362a585490a0110ce27f84329ceb0c0473a4d9d878a11446ce4c5d879631722acc1951cf1155e2ac84f50aad33862548ce09d17162c64e86ea9d13096430740fd823603f2743c52104413a16678870119593a0e1aa838c9d030b546564e7f995a13ac1534e7d8496080265dc50b197539ee27986109cf3388412c8dc49cef34dc3494e75896a0d94739c6650d5939c629582d31c4d39be18a8cb908a61bf4334837a9a7334e41714e6d8a5614241d185409cd7079c1534e69834e148410e46a38d461b22733c1251ccb033c0be4e63899a12d2730ccb30b4137462908dd09cbf32cc2a045e5862e19742f24e579cae16ea076c0d501d9183605d860d075139760fc82b49cb7131c0db4e598c1205da72bc5f301e9395601380b70b75394e13a80f2872b19742fd438f871e0e52309c46d1891133e0e4803d005605fc26781b70c32184c2dd84d303313946181863f0bb5393e06883c09c9b01b403484149a0f14fc62844cf8056133c2668d069c970cbc2e44e498a0e391e2b6858a9c8b13dc27f821c9c87148c2cf4e41802e01ba5f6c0bf17d938fe06a80ea9c7b121c20a4e3b81ae03aa71cc383063d38de06a80eb0bce17cc3624e358c32184a2f7c6170bdd06e6142817f037138ce68a85de9c6303a470580f69c5f036c09880f70bee1802716c07f017e029a715c6411c5331546564e278b0a389427986fd195938962b18e23995a319e63382a69c43096414a826c9c3f041470b80db0bc217dc07b4bed80fe02725aecbf717da11ac5ae4e1d8892113c5334e1b89ba32b270cc0db01e9385e03d80a2961b00a4016802b161938562e3864f09b51b7619e86dc9a17083c0d54a6594ca342c52f4e138ad23312635c5a718d611ca708c3c307bd383e08c80fc9c1b03a4705c5e90be9382615e859909f20ad2703c2591b9d38160fa8dda9c07073c66e4e018ad635ca6ffc50f1bc137f62eb85ec9bf7096c1544df9869a0daa6fbccdd0d12102a6fac29504b20a326e9c1f51ba537ce37f8c5e9be3148c2cc4def832a15c425b4ded84b21b5a6f5c56b0b1937a60f782209bcf07bc2804de5832a09b26f1c3c50839378618084ba9bbf069c13f4ddd857636b26edc2bb0565376666385009baf162c6538c5e9bab13b420d4dd3856e05441594dd1834e12fa6e7c4a90dad37362b6858c999b0f0c6664dcb89fe0882522c3cb078a29126e4c2610551371e08e80fc9b8b18bc2b34dc389ca16826e0c063078136fe15f8d7c9b7b069c29084c29b7715ac6508c9d0db1337e09e8cde9b73148c6dbc2cb0b3d36d629c85009b670f0c1ee4db187fa317c63584709b5f07cc15946e98ad60ff42c686e908e136b60fa82b49a07340c1d54dab8ad2162a6d4c3c51b39317662e841b09c213a46d3c58b194e16826d2c5730dad36762b5858918ba106c37c8d9c9b47319c62f4da18b1613742d04d9f98aa106c6cec4e90b41366e34a841c9b3319ec3784d978a1e0ff42b783c31b2b0c041ee83651b27198c33c4d9182f612926c7c43b0b2d2dae5b78b6b06e62b6a6c6c11f0545362e347841a9b1310ec24d4d87860618fc0284d858a3e165a6c1c6950c39360628f84bc9aff0c043724d7d83e60ad26bdc2bb056935e60f082a29aef07242e44c9b9936107a36fc50f0dbd1b9637286d89aeb1be434786d89ae714542c545898d1e16f42c44d7186020ff41e1856f07b935be2db85de9adb03e42f985ba9ad70b0c6b4c43b0b35021e04380a69acf10ac27b85969acb0d343544d11896a33e61ee8ceb8cf61ab2650c5130b1528ae1aa8a2a98d3144c6348c9b993a162a634c3cb18a70d3420d4a2b886e10aa37bc1dd03611bae1a7841a8dcb0f7433b86908dc7038407d46e1869a107a36fc30109690e3e27d838e8dbb0bcc19146db8d2a106a36cc34d18b11b4e2c18ca08d9f15fc64246cd8afe31a22c4c57f0b11191e22886468d8b00ec51544c98952132235ec1e11a211aee2c08c9a8d63161467c46a98b0633aa353c57f18a5000619980008557161415544b5894e12d2074c02901d106660158198833700ac0cd4305805a0c12181c02d06050c1e01683068133009c04c4095804e025204bc027012d026e013809a81f300ec07c40f7807603da07ac03b01e903b601480ec814300e405040a38072028a0dbc03d036d06e601e81b8837b00f40de4309805a0c220ddc03d037503ae01480ea863300fc18c431b807e0c6a18bc03f062d0c7601f831c8d471bac353460f8dee183a2e6c6f70b991a6e37b86b0801f1b1400746538d8a194a2ebc6c50bad178e36285e28ce31b14338465b8d8a196a2dcc6df0b71194636f86ba8c931b7c328461b8dbe186a2fbc6df0bed17ae36f85ea8c5f192431746278c92189a178c6a305e11a0635186808cf71a8c33d46658d461992279c6cf09e51a6636786cc8c571b8431546778dc219da32bc6e10d5118fe31f86568d1718fc34546738c7e19ca32ec63f0cb907b634d81ec8c9f1a6c35e46178d36185a2dbc6e50b6d192e372864e8bff1b942ff45b38dc616ca30fc6e30d31186637186188acf1b742b3461d8db6159a308c6d90acd183e369856685e3192c17841ed8c3e07b22e7c61d03d9061630881848b9b183c0c240518b9e01422e3c5cd00a117162e380508b771714028400f8b76003a2dcc5b9001d)) (q (ReplayFast.packedGroup 6 0x33ac25d4c838b0a09846418d429f470c042b784a7069a142469b866309e61b7c29e83649ce70f5c5b8461f9ce637e222ac61f08a918761ee867b0c393e7e2968f9e9f4314e41aa85009f3f0e742a046a38d4615027a7cf4f1f2934e669c8e6a81bf037c0794f9d806600bc10d435d86ba15127cdc34b06d53e66064809c9f2f051c111419f833e088a070c0e1023533562968cd4886710cc15a4d838ade0c046c18f95878a3e526b1cd370cc6358a7cac34d08413e4e30786a49b0739dc25d4b31878a15bc253830116612e7617a830e96630d345988b9d08420a1c6c14f219e420ad20b7c16f019202027c8c9391f1f092c4454f83897a3e0c1854f8d85ea0c2a78dc3391e353e2e2d5893a9f1304840794f7d83ba3df27c3c0d104ad3e1611d8ce3048534060228d009f0701b40d484be9f03142c1014f7f8b060f1436a4f7d8186095a7bdc433056d3de616a8cae9b1732241e5844f1b161be22aac51d0aa9269e4d382d305a226ea4d3c9d705aa269a7bbc1f505653dd629b82510a3a15427b9cc5518fa32b42758cec9ee314342b484b686b30d642154f6f81de05a27b6c51d1ed707cc10e4f698a56092c69d4f67832a079c73e4f658b161b9c63e82d319da13ac37a4f6383de14742804f61886e337a64dc34d19353d7e2be84950aad34861d98d209cd7096c7354f5d801e180c0984c5b8b02316a7adc5070de9390601a8e40800700fc0014c978216325a6d8c4491b611b4e1a686d29d2f0cb474b4f3786763cda6d9c56b1b6532d62838cb49a33036c68c4f0781b63c1a74ec10502ed3a6e74e8e9a9cdf14cc7374e2589ca3892372c3c50dc935fe2b78d7e9eab09847aa4d0f8086343a103c10d040d3c460588f109dbf02c476f4edb82123b6a1c4c0b107113d660828eb09eaf042c0754e5b8392396a0c2c4ad0309173625685cc85e312ac1784f4981923d22791c2bd1e45045e08b8ee69dc311f47704db78a3e36da729c11f1ca533862988ce09c730cfc71c4d0b83ba342a362c1030d89076e01c81da9d330cf474c4321867a0c82649c03319253a1616b8e8519453d560f382d7054d316e2548c5b0b45102608784089ea709446f44f51859616727a7ccf705593d361de85a69c4713742718e2299f7078467d4f4b861a006c04e4f4983ba083c12b4f4783ba06a274bc10905de0fac1838e9708153d1619f838306493d0e29c8e2c9e8300ec08485c89e7f12f40d54199839212cc0bf81989e7b0c5c00680a29e7703141c38086872713dc1c94f398a720e42720c3b51c820c2a79bc1d51e6b04542e44f338a3a154a2dac02d0c92172400483028017181400585b4811b13d427e821c8117023404585009e630bcc7644f2f870e3cb606283b89e57144c1a683649a1f04646874f2986960d9265ac24b1ae632d42a24c6d922223d4226891c8483385c06d8c6c8473090427e82389e4f12a429485c29e4b147c2cf4f2385663c8627c859e9cc71be46328dc8831706840c54c318a0a398a57acaf518760dcc6184f1f86620bbc1b88ee89c7f040c71f411b823603ea78ecd151ded3c6e75484d69e3301cc05580969e2f00b41988cdc9e2b0dbc70b4f13868201ba788c07b1dbd3c1e03a80270176041401d85bb0b8a3c1c2f985fd1a2a03d407b8131025e3aec04b83cb1a863c3e67b8c52826b04d404b431f867e0e1418f4f0d871638b2785ccdd0d121032784c65d00a13c1e05d846b00763c1666e8f038c1605da112c0c504493c061c08e2c9abf0d040928d5e9dff0d141854d2780ea02dc6938ef8844b0e14053421b843613e41124efd872a0c6a636cc6d01e93a467488176814301cc0504efb868a105277cc0b706c6025a77bc075012d3bae0858eea9deb0cac18b4d19820a346407b4ef3824a03040be4ef180e602ac0514eef8a321542776c341063d3bae06a8c969dd30fc418b4ee781ba03ea399c7350e6601ba725c03f1c953b9606783b89dc7042c71d4085810602142804ee1868e3a3e08e841483af075c7474edf86e6028a032c06500da027400d830a8b9700a42e54edd8052043c19b85ca871301cc1b1809887030e041c485009c530b4c7144d3b85aa0a5467e8cac858f0b1c72142338a3234ea114c2290466140276dc3eb01ed3b6606580850139081e06b826901d107fe0ff84e3040d3b5e01081ac9dab00ac084803b0676380a696c10501b6346407a440981d634b42044ed381c2174a768c38b063d32060338c809d9f0e2c0434e37820638da001c65b19ba000c18b4c9782ee325c0754ecd867a0e2c1904ecb805a0ccc66e4ec986860c2a763c07b0141387e0568e1e9d873b0c4678ec585a222e2761c2d305aa228a04dc363016e026a760c10301aa03d275fc5ed01d53af6019802f04453aee0598eb980ea02520cbc17f032d3ade2fc80f69d6b035c6954eb381563372758c0b300ea025409ac13502ed3abe08280f69a23143c1808d109d5b0e1c7164eab87961072754c64f0b8d3a9e1a18ea485531be463282a89d4b032c1e04ea381960ee2750c6190b753a7e22988ea9a4b28a46924e9d889e11144ed4e9b93b211244ef41db8076076c56a4e9985e60c3274bc6530d11076e01f8aed03b63a5608e834101f6007c1914e9395ca0b845734e918c0e17a407441db807a2b7c0ed811b0af9076e07d801d0afa076c0df4e8f830e) (q (ReplayFast.packedGroup 6 0x1b520fec1fd06d5365e1cd834b1b2d136675484d89fff1b6473b8dfe9ffb32c462f4ffb819a095a7fccdfd1c7d2cee1b98b3a9fef16ac7e84ff58a66362a7f9c52b1b153fc61258cd49fdf11246674fed888a36a27f5c2590ae61b527f4c44519793f9e22e838c832f070c0cb4fe5978e2c3c1eb8bb89fc71b7c180861e93673f5c21c89b29fc3003c301812e9fbf128c0ab849a9b6b07d46da4fdd9ee234d46aa4fdb81aa172a677ccef1a8539a60f78251058a39a26f0c56f1bc13f6619a81ec98bb111462e4dff8ade37fa36fc56f0dbd37be2888dee9faf0b0c09e82b49a8b14446f781951a893f5608585ca9ea3148c7a84fd3859235a27e8c43b1b09364e6c9836a87ef00fc01d83f69f9f0f141e18a5c9f9b147c3214fcb85ee3602718c10301aa38c266ac50919a9167621d859c9f9314d41c84fc7874614242a245418a5615026ecc5351bb116861308585088a0f142d0499f8a22267a7dcc39f074627da6bacd750b4d1bae7dc84510dd53f160f7853704a208ea7e1ccf10e0218ec34a83cb089e169c7e0c4e908453efe29b823c9f7b13fc11e4fbb888a314a7dcc53308a2169a65ac26105ae32d27dbc1ef0479084627b84fb0aa1082610482110a01187625383010c393ed629988f09f670f1426f46cb8a721b2a784c0131e1118d631a82a69c370e7462044df9c36137c27286f49f5f13dc2184fad8a0e162a784c05501e532560f08c949deb3c2477a4f9183ce3a12650c3c50786295a2d2cca1194e32e22d0c5a50b421bec27286d69c3715fc36a86d70df21bb470d4cd38a5632222d0c5830b421bec66986f89f1f34fc6ab4f8b8592167a7b1c6d70d22106a7adc581095214bc73d4f2998fa1a92793c2c90b31088627e82209d8b147410f4e1b9c36162a155c4eb05553a7e29784ca9d0f113c48440a78182029a73fc0ad02ed18de16986369c8b10e41634e259c5218826f6c3430719379e63e8e6a9bab14bc62d4daf9aea317a65eccbd0db135fe34a86d899b72c6c62383d71849334e36b868f1ba9159e2c08566996b388c7b24c918a1632aa4d4c58518ca26a2642c44f1b51316674f8908981714ac7ad46eb877a1baa4f7c6391815159e4f785670dae33c4605c6fb1cfd27be2778e2493c714dc66949cd97f22fa41eb8b10938314dc7b149b3827a336a157c2af0a0126a61d086d492970d0c188494781aa040c7d64943858236ba367c12502f91b2e2918de68ca30d141884643806a00cc26145d9888635422c4c6cb0a89158e1e28d7e800f16bc0034547827a377210dc57f05a2098464240079272001c762821a885f15ac2bf83a884373e2c2b580070436228412d891107861b3a10dc21b086e3e2c2b58507000e162c3738c7d054a0b6445c8be31a860b1444543a98786373a1d0c4ef0ac60a9a15bc355085d086e7c580070ad6141c2c586ed117209842bf891d078a080e6e7893483073884171818d048a087a003c8cf0306001a0f6c4b30609060e1678183027a07d415b418391c63e2c283856b0b161b9c66882cf123a07d47ca8129056d001e0c180071f16120423c843f0a0e07b44f184571396273416c8c0a83db15ac2c586e719a21b644e541839f16086c1d081ed0a0e15ac2c586f30b8204f40fa8d7b1f220b8c0c1898a83db0e8410d8007090a11e421f8f8b0a0e15ac2bf846514220f142c4858b0c861b2437786ed0dce18946688d511bc6316409484f109d213b41a881f51af607b42a3824b040632ec65a80b3012e0ce41d44547928e37b44a141ed85ca0b9c5af824b03da0a544a3442d867217221d0c24d0436001c21f8a111f1615ac283858b0dce33446f18263825236fa10dc007087e3e2c283856b0b161bbc373869919a21b6410d891d08ae3e4466a88f48437001c21f8f8b0ad6141c2c586e719a21b6424084791f16086c126c13d1b7d086e15f856b0a0e162c37985c10dde34dc12683a117de0b8c29f8bfc800f001c467408d86023ca2003c42d011a001c508408d800e02347c5856b0a0e162c37985c11f1e086c17183a1027a10dc217835511420a544a389b30a5a098a1d0c9c1052a266a10dc1f505760ad409e891c811b001c7c5856b0a0e162c37985c10dda18ac37786631a6e0afc21689c1049a266c14a8e2105c60634122808d04363914648809114e21b7c180853f06d909366e88a710dbe13345394183852a26c2003c8e31f1615ac283858b0dda19dc1e28fa90de617043738cd10dde1a6433184651f2a060c17182e71f5e04440bb86050c1217f43288007049a151479585470a520c0417e81d509ad09361d085c9053222e20c1c56b0a0e162c37386ed078a1bbc3318d370afe092c126824f03061b7c2ec89a9129609646e789ee8bb3092c2ec82bf111517663738cd11f2a04a46d641ed857e0aec4a14183869a33447ca83c50a0e15ac2bf853f1e560da418082fd00ea3ae42ea85d90ca2135c79381ed0306373a4bec2bf1d0d252e4be894b1ba227b27d8c2e305ce0ce40ea80bb02223c12677ccef1ae5302e1ce8c0a9d430a541374d17869a0da21d4cd1707510a3e15d8f6084c70e7465a41b7851a0a3c131803d1d4206da7d7c3a70166151427483689a37346c0bb413580ea02cc09a4fad9c1a03d27d5c0d701d13a4606b810b1d213ea6014802d07c53e9e29685429f4b0d5422b842e99d7) (ReplayFast.packedGroup 6 0x1b9c62a8031006a140c1808b15204a422402e805f1ef20a8c3b5826917b11d0e3a187e7099a1f8a3a1c50d0e2a15bc844901f0b161b9c62a84ff0fce3de43c944ff9a821d0a25ac52b0a8500be02d802f0eb63af442f402f80b600bc39b8ebd0f1100be27f908900b6165438a85030ade00c401788690f86141426682d304b6159c4f78657096a0f4c58c402fa11214bc02d850300ba00bc019805f05461db4266875f0f5207bc2919095043d1db65ed82951d7a1ce227fc05b0b2a140c02e805f054a0a8c3b784ff21221db439c476f90d21eb43b6c4cd052a2f6a2cacd410ec2018628d8f8e80b7140c030805b032a1c542b784a700ba017c15185950f261c540198035060240945c785a90f59165638a90890b0200c401980350b29016e0308503032a016c38a856f094e42242c0805d006200cc01a805f05461ea42cac2951cf22c2c1e98b8280b707ec38a805b006200cc01a805f0a76092c12b8b8116f62de458483d716fe2df42ca84890b6101860fd850300b6017c3bf87890eda095c3c3824b0ede1e1c38a805b006a01841808bb90b561dec1e083a317691db63bf87890b52146c2cc90890ed61e042978f910ed91dfe28190890ed60b5470987808a0700cc01a850309821dfa281c50320fe1d6484687bd1d7a21623ded0891c921b9c62a8f790f49140e01980350982422428186c918ca40bc84e88590f7a1f7442188318b5635aa3eed09d10b2422428186c918ca40bc3de87dd136620c23eec5030d921a3c38a9089078a3eec3ee4503a0fe1f7484e907f10b2140c38a908900ba016c02f80610a2e215c2d48f8f0b320b0c21c87bd10660f14850843b108542862228fc11f75140e281851b0fba215e0fd908900b600bc01a805f04ae215c295824b0a8a0e8c42185ab17720d8c55e509d806600d4850909d0a4b149426150a1806a358484ed09d0f4914962c381fb006600d42608524a13f14ac65d463585ae18d269acc631a6a318226cc56f09b1427684482d50a2a15b46628852a13700d442c8d6110d142660198035211a358426185210ebd3f6e01d8fdaa12f32cc7bc5095848a34ea849c52b0a0e369a846d08d0eb11db6161876ca1231f0427f875ea11f0d346c54d6d807635b27eec1951fb934762538d1ca11b350442b46438a061434283864310ad422e283858e9937144c64d4e7386c63c62583cb671ce62c1a844c05d00b6017c0308732a10f0af46a643f3862a0fca842c7bd1f9a1f0a841c7a51f9a1eb227fc2c109fd420615c8d4c9c670d2436540a180e602ac71980a09a2315bc6884f8f8b52165a6f7cf8f1bdd41fe0198035098141f61808c609cd718f47354ebd859613fe0f785231d79090e022804109fe13ec121507b8e32114c3884eb3818a0cfc1c283ba994f009c01c8eb28bdf17bc103459399ca329c2c94e758a1e39d283cc125015205f277ecefd0d8941de1f480f6a0eb0134025864f09ad41ce17783169bfb37f477b507186563372837c32f19b93c7678e85c4a0db035c2e5506b8a76095a763cd1b1d8d41a623f86ce9fb7040c7ed4f35865a3cd2692c3c307c5289e5138d249c6738cc04a506781ee17ec832c68b0819418e0598d189c9f1534727506181ba174a82fcd151d7141762f385dd20b702b4763505381ae414a82cc47d0829177e2ef90578156028282ac03d03921712829c10b01d118d613081e70c6941462d48550a09f0b64121504d80d601b41514973950225cc4d14f299bde3ca47354e67892a399a6a4cd491aa928ee294852d1475412e12d826ca093096c3075047888229c2822c1dd035525ce0ca8972a087001c5294cff89f213f42a84c3f868e33fa1c9c4f507252be661f8af906e630ca820caf306f230b281fcc4318720dcc57e503d99ca232281dc05900aa10521bfc53509ee0dfc2a7438d86820d1c1c64a5b94b611242278a6894b729842228a5a9a7b0b5469e5035927240d481cc90d0892248a81ac8cb027a24e481a890d08a623c26b7cd6f014540de09e9035886e3e925a1c3e707d62d0a819c2df17cd3c4e0238f128c3b15bc30e50318df23194817c2d31cd5316e29781e70a2e316a816c25b0ada18d2815c55f0b1540a61e185669b4b0b242cd436d878a36921b3c36d09c20d9a813c5131a2d409635f8d351bfd408e2b48f6498cf079c16986f5195a157c633502185ae32ba6d5c50f1b55403628d8f269f831a5437f900c994b315466883cb089e3f0464445318a623292709c50d1c2509f6019803104f9348e5148d22832f00f40cb4f538a3a3d4a745c50d1d15407e80f86de9b670c0435f8d991b65407e69a86bea03b23e422788f6a03714d41c65019840a02d41004d9f99a2367a80bc5d9202b0ef4323501398be0b3c702501182523772807c2d518bd40361698c5e8b2714342c94e1187fa38420fec4f103f9402e16a85a311914026035817c89e70f0c2795007878a0c041f14e0d81aa040c70644f387fa0f7226cc34d078a143c1808581094e3ffc36c85630d261a4469b866309e619dc36f836b06ca14bc1f181cf067202dc08784d88c3f0c0430f8dfe993f1414180834d0db20e8c64f50058a56169a745c3c51d15400e06883baa00304a47a64ff58a0e164a7a6cf95193a1afa74fc03f007a3a7a6a5cd4b0bcd28ae22b8a2a8d77113c7a686ba869f0d3c7fa4ea984c2)))) (q (q (ReplayFast.packedGroup 6 0x189c7fb8811004e00ac12581ff0c46188432b84b918aa216c7bc87a28c4f219c31387e5049616ac013802b005a07fc31186570d663f443ed4627804e00ac01685170f7637e433086670cee189c42f8573049207fc102824b03ce1efc15e87848f77009c01587cb0f7637fc357862703fe092c41c89b30f7d1eee2d5843b0b2e13e46c2882f1fae1eea3e5c5170b56009c01581e7040a188c310865718fa37fc6a18fd10f451e4611987cb0fde1e4416a86ea90cf10ec03044b98a0a12e2359c56f186110be67086b319710fe67de8f38850f19fc1e1842f050e0fe21f6c027005a37e21f0c3e707da0f8225cc02b005a133425c485f878a3ea242cc027005a3e6a269c66309a5215e015802d0ad212ea012c025187d214e0128f12908700946ec416f804a05ba41dc0251a4120d60128d0e9047009467d4081804a02023f5c0251a5d1af60128d128b6b009435e42e9804a331a011c025004501be012806e835704fc0d542b195762f041b18bb68357050c0d580cd018214dc16c82b104fe322c11e41ab8286016c0b8827f04f60a840a08c8d1ea6051401285af05b204f4070829303be06342bc8c8b05d234842da80151ac206aa174c537059e04a42ab854f093609141178519087e118c39a86dd05d11e36523856918d10ba63c688230fd60ba42978c570b4d208e49688e112361e4c481478d922e22cc46e89290f1a23fa3f5c92f11c624742b48c9a8fcf129c2b882590da91f8e0c3820f1a163cfc28c8f488fbb00941a38cf28edf00fc3b74525866e14921b6c58306d918d628a86348f8700fc79a408d8a1e02323e0c4651a451ef62b78e8a83fb138c0fe47ad888a3ff239ec03f0e790dee1ce837a8f53143481147a58ada412a3cec56f200d1e6e2878fe28c3f143c30f47938a1e360a074c10301d10d5e1949072811f0d5c047478d8b062cc23c4c56b1f651e1e2858e7c8f03160c7d1477f85aa3dca3bdc5af1ebd16d61d98e4081d3035407444ff86c616d42ea8097000a003427f476f817641c2041c0cb1f323b6412b80831d191a1e1b186868edb040c06a83f10cb63ada292c4670a491dae5b182dd17ad1c7e02080470e3e0e3c22e804700821d861aa8f388ebf059c02980110596027239ac4f509ee0e4238fc71f0e691d7603087288ea32ae45b6836316cd1c7e38f8711089611843a8475b841a06a23acc51f1f151d4e59a8373167105f602a805302f91d46023804115f11d3636c8e770dbd110e03d80ad0bce17a42ee85fd0c0e385c098844302ed1d0e1f88d188e7b0cbc0fb4739804e3c7239bc0ad1d8d196e2f1865b1e791cb643385230eb9101e01f840707fa3bd238ac453120d1c261a38e4e8d0f02cc77b464386620ce460e437b869614b41bd45a1949e096c2d081e7149e065428886430d0e18b431282011ece0914529851b0a6e4142343ca4f0ae238844dd4643949e144452a88191c8e079c12d81950ae2144437786ed0dce34dc312862b18fa31841009019209609c4156833503a2043483645a18ae2079c6f78d4505b63ca2181c333060507de0158e02814b042407b408f83ee02940474599899a23222cac519097d149608783e9081a34c43624503804a010c699428385063b0227fc02d06c60cc46c344d38dde163a17fc15117950a3613482ea84fb15c46f242778a6a0ec422b8e82849316ac6b441978d0e05da02ec2c300b7146c2d48598806b11246d3403384b23472018c3011a6900be37e86990a81009638a9089006200940198035005e099402d81fb1a8236f4840805d0f1a09243d6886910b21f0c7bc852b0a0a098437e86fb0e0234dc34c86310b820b147ce82770fd609141498de10dbe1514174828b051a134c1d38105032d0926017805b2102350438a90890ad6190c12487c11eca1ea2124c05b005e4224840878d006a36f438a8ff50dce31547bc87a5058a00c40198f9d04ee09141498d4880bb3af402dc05b005e1c54844805d0ade15ac8418249210a421c84d827d052606da124d08921063e44297907f10a5017e2d4900c80bb016c02e802f2112353402f8d4f05921f0c7c8852f10bd06de16a824b19fa3de202fc02f05921eb202ec70921120b54677805d0a2a331401785471191017602e851521121e7416a8cc51069017602f87152112321402e882280bf00cc01a8d610a49017638a9089190a1e6c38a9089190a0f146b986f30b821b9c66886ed0c6219dc28a802f04ca009416a86f51fda3314274842104fa0a4c17182e50492091c74883e307be0bfc08981b700763c2a02dc71521121ce416a805b0ec215ac605805d2131016e844802f0e721c542c085871f9a421c3ac873d094e15bc130805b0b2a1d7c7bc86fb0dae0f0c3a6405b805e421c39e87390e5a1c547e687590ade42242d0843b0ea500be38a90890a06129c2b7805b005e017c27f87370ec21ce416a825908721d447bf86f90b461d6a396c4390ea113fe02f8ebd0e59017e02d87150a0615bc844850d1aaa1b9c62a805f09fe3de438444ff8e2a42243c387a905aa09647b98fb31bae40d441d405fa112350439c82d500bb384c3ad402f80b61c54281805d006200d402f802f0e86350427f8737060240943b68b148e87140c017805b0e8600bc281871500ba00c401a805f0602409458a876b0f0e1db613482a317b11dae38a802f0d7e) (q (ReplayFast.packedGroup 6 0x141c2958c669b3727ec53d4d839b0616c45ff4d839b06337c6cd88c51b36249c1698be29b7b14bc28a8c669b73335c37c8bc198ca16f45e04d9b9b06337c6cd4d41854235026d3cbf516be11a45fd4d9b9b362fd45af846d17dd366e5af8bff0a9a2eb416f8be385b22f8a42cc1cf10b136660e98cdc9b27117446e8c4c9b23032c25c4d8f997e31726c3c3fd15e9346e0568d1b1c2d360e46e8d7f88ba2fea6b5c73715d135a674d89e898a328841cd8a3c974730e462884c71745306e197833518350e5e29a83969017202c42283010fb11e2616a82590f11353e0208047071d316e1a68c5a84a7094c12a806e9a9b0bdc6b044e18b1e13842c64d498ae61b926a2ccb119c9350614f806e8c8f31543234d3f9b3e1a72389c2d50e25236e7e0841a8f7b36ec46887bd11b5143628688849a6b237c1cd88f09a67145c1a683c51eb528d60928cf493f734cc51a839f13f5089e11382310a0114a62958529126934ce1d18a349a630cac77e4d2f818a33ca693c2ef06520c6a691c5dd20ad348623581768cb71b1432d85f89a2713541824d0781b63aba581c8a7089622e227fc0b709fd1cb6089872c86bb14241ae471588a21c520dcc1c3037103b608180ec81f3040c07c470982162c0a119c5af0465124e24987088e7302cc39c4a35946a0e7450c4b33807e2cca659c4f509f208f2621c0b71bf92b866218d0717991a8e05680b915c112de35184b692cb25944b1897094cb299470e904714f112d66578cb30969282650c8a0b089e2822687c4f509f208ea685c13d08b9269616982d5134934067308544984f1414285888486f30de46134bdb97b6410481f4cfd816202f457247cf865e1f3a5bdc1511ab52bbe1b88b7a86f30de45774cfb824e105260fc0ad01662ada60cc6091e0a306460f4cf9852a17ac8294cf3868e0f025e9c42708792cce01d8b3296a30b6c5a848eb99562f4c1ce88ea9833182460c8f048c87190c5ad4ccb841608542804a339f7228cc7dc839d1425331e27b8dca844313d41104cc5894e12a453f4a3b8a5628ea60cc335065e306265bc167042605a2615c10b20d9307e6158329183d2f4e65588d8975702ec01d81051e2e3c0a321cbab17a5182605d81770c12182c2e4876f0c852eae1708baa942b28545094acf80762b3a434c04503b201ba3e6c3a3073e1f32309c8690c252b3e01c8ace991b02ec64640c38082030a343cb45157a1a1c5dc429d850a0a72655c3a3073e234264ec041017e01ba646c0ad15e531ee0bc817b00dd2c760858b1c98eb011c19e806e98d3322c13f40f981aa03e260ec07318392c76087810316392c0e08281131605316601f906e98af148425e442d885a1752620c1251df530fe1988d268f230cc41778790987b083c7cc4c31823a214a216c1d508592c861f58edb072a0c723abc3c50ead1db61bc876c95a32b441b98b20983b3fe404a4acb98822b2c1b18c2497b740fc1bb837115d92b1655b8373158913fe19884fe97b30d0c1e04bc183ce145481582a6976b14243318fcb06c92e0e2b68cca9703378c64e8e0096fb112462f4025808200925bdc32b1dd106260c481a896f30754014810d1c952db60658b3986860ee259ac0d51d5d2cc60928414885f39bc29f842e963306546ab8d3f1bfd2c561fe8fef089231ea4bdc5391fcd25964b1896512d1258e4bd84450892258a4bdc96d0882259a061c0c300dd237646e897b124d2c2e34e8470942b133450a4b0997d2252c5f94abb9d3237b41884ab98ade31d47ca4a2998f640124b2c44f12c9289e27b84f50082011c1cb49918ade15cc4d0497b9d0e244a309c61318851aae4bd82d712ed09f613e86ab18c124a61168b98920f0fa43df45a1932225842d089d691bb237448e8441122123762248445120d21a6235846918791e2e27c84f51a011e0e3c18e9f0f15216e62c844b0892239a3e0ca29144e1f04535485989660cd470a4235846a022428042bd857a3c82270c4e10aba106a42bc25b054d20e67319020905f0f141a683011bfe3ffc40e86ad08ce19941b2481d860233e46ff4811887625c21aec52b03ce092c1698e290d36389c363835c8fef0b54130877f1c461b9c2c747e58ae6096c814406b80d637023edc51719551f5612d8d1c831707c40c547cf804e02d466e47cb81823b3a3dfc10920cd1eee05b8ef68f4710e46dc44e589d213947b147919df20d8c7284785827a3dea3abc6cd088a366a3a5c6cd088a35fa3a3c44518bd1d060908efa8e5b036c83b472183ba09e2389c6cd0d2a11142c083c5083613a427685a71fd61be2366c4451be51ace19f83851e591a6e0f3852b049638947c044b9810a027215cc2b91b7e07cc6ef8521034e3e5a1f6c5190aa507fe0ff84b90d361acc1f687db0a1a15a442b86ad0cf6217c3e746b387da1f3c3f283c50b5e1e4234dc3ed0f9e15ac42f8d991f59199e1a183ba8c4f077c15144d3876a3642264c2d3195a1be463285bd0b1a157c36644b98e2607fc2b5802d005237ac37686771a4a207451587d50fee144c42c8cb70b150fb628984d307d907fe39081ff0e550f86013802d069a14246c9885e83ff07fc25c802b005a00a431385230a36147c39687410eae15bc6ff84cd0d4a1ab462a869b0cf61d943a58ce507c21322313c5ab1b1d12e60ff85ab0e8e148c6c741ff90ce) (ReplayFast.packedGroup 6 0x28041e286eb190a239a500d01d1ffa28024dcc90518da36ec4dc49d18a3235847c689e287ab080c2d78437087e11dc1ea85370aaa2d5c4cdc5150f1a23e42b58dd712db0b54456478d942229244b68a7100621afc4cd86ef1bba0aec69b814b187e37fa28ac5150a2625421eac2030b5e11dc29b8b570aaa10fc21b843b14ea1e341ea89b9087e36a24dcc56b078a33144d88a1d12b22e042ac81291bba262a1eac3d50f1b080c2d784770a6e2d5c21f8dd3059e1e345008a068f1b3ff43c68a4e934b26dc3fb89d092fb26e43fb89d48abb0aec13d43d5887e36ea101c43b086e080c48d8203086e24641ea82030a5610dc47c88d70d7e1b9c62a8e8111590f5610184371239080e21d820307aa26942ae88e087ab10ec1ea88e10876080c1ea855d920624dc55d890e87ab080c1ea897d190a243464286bf0dce315469a43d591a624041a688a91ef20b5437c8c0b0d1e15742b684212022224a101cbaf0876080c62889a511c211944818937119a14ac284835d119a0b4c16c8a4b116e2d946078ab30dfa1be413081130cc61a3c7bf8f9507aa3ac46fc47898f121b624d2c9a51a06321435f86e718aa34d445a87f71195340e45487f7117d269646f88d3134a340a628c8e3087624ec101846505b224142b588cf11723b0c7a68cef16ca303c5f3811302c63ac456147898d2a1bfc8024203840610ec3c488e111a625f646f88a50fb70b546814789840610dc21d834d1a3e10fc25183990f12240c62889370dfa14ac28486630d3215141b283690fb609141808091111207d44be892c8f13113c80e8f4d0d7e04a43738ddd18aa34d445a8789113934d67bc88aa9a4b15b44494d1f840610ec68f86d90d2a1bfc628843b040636ec68fc903173a2402101c8e3087624ec4828437087629d468f89390ad60f1445c88a11c92096410186ec9a3f40046ee4d038ad6302a66fc52f1ae9331e16987e49963418c55e49fb832a20720cec59513f615f40ce904d11d523a638a88e8994b322c7db4ca1818a021a64dc45111e5318622890151aa1314649b852b14973a0445b44fd91d2292c46144f989f213f42a74c3f831a09fa617c7f720152f8e487844f12352f567bc88a6975f001c482437f86fe0e3a5d6c57118c1274e04889d28a9b03442a6429d820e0a725ceccb1199d101e1958406832f044c0cb4859805230fa273c02b10b1139627384e4905f15bc41747e383b21f8a590c32d16410a760e3829c903b15bc40e4a019402384c5014b8781a20d1c4114b739c9a095a139c2731e110fe629c83f896b3016402983c092d30dcc5ac439192d20e425b0ce0b01d92d761c383b696b70cfc7514b1d9f5e165a475cca91b0206a4010830a872323ac49142218442331c1c84b0183923162575c3d71d2d277e7c3806d20051c261d8849a8d3b2d7434e8b6082131c24084437786ee385a1bcc37906e20ddc5754109963a277c0848b00960b0b5468f8e808847108c6cd469d88d2119c5ad450183e6148c1108cc70a010b061608b048c8f33944984473873e11cc323869c96df319442b4b0b9b3e2c2a5b0cbf108da2d820c2c69503092d661958d0296af14642a744b78a0a12da5a8c041008e0e5a5a0ca5314422ae45404b058d9607e41744abb889e369a53dc43500c129de2d6904294d3113c6ba4a63973a2aea525c5330991290634c8cd4942b0bdc25e4a098ada326a4fdc595132615f24d4cbf916560fa460046d78ae626a22d3c2610dad155629b82510aa90aa616982a90b4d279e4f38b6089f713dc27d854e86ff0dfc7e449e797aa0b845d749df8e122c7458249d3983e02ac56d49c9820638ec6a48faa933b422c6f589009327077c0d4454d8a9a2f624b4ccab1a69184e4c9861312d1264e3098b72931b0d0c7c6431f8112152c1144225844a006c18f496f8b3e16c22a9c4f909fa154a4b4cb7708ce2dba4b2cc3d041e00647a3495d96b22d445ab4849a0662ec2423c3e7065a1032187c311061e01b476b46f786760cbc6174621988e2d041f58c368a1b036c76d41ad98ae06b2017c02f2009108e4fd8c50857b15ac2b4856d131905be28a850c82d7360c5f18cdf02d6390c02d816f1e4a29ac53d8a4d14f228644b8824b0602108c15e81291f2a1e4c349866303fa1e02211c97114f237844ce416f82d6390c02d859f12ba13e4792816f057a3c8c09482cf11ba248c80286fd0df21a64347909f1226188421183cb19422902310c34d142905be4ae8f25056a04a468588dd124614ac125891302de297c4c98195175e1bdc5c3416f8796329464486210df21a3c21184f1069a284c6ab898482d73c94721805b02d6298c4f48a6b14f6293453c8a1912e2079c12587810ade0c045d686791a4a038c0b7416b92ba25940f38a090252211c0b580910d35211e53488471092285c53b8a4b14b613624b2c9df139235a44f38da713a525764b7896912ba25944a98da78a5632f2530d03118bd282616986b119e21c04530835d14124012530ca611f8629a266fccdf17c6360c721805b118a248c49388d906ba220a630c4a70b0a096c7c98c6097c7369c66f8be296d32c7c5b483eb16e1378e4a38e109353096c4d44de1832a2eb437b8b848fab16143ea4ddf87fa158a6ecc3a31629369e22e8da69b97230448688d506ba21fa5f1cec317c5370616988ca98cf))) (q (ReplayFast.packedGroup 6 0x345e28487178e11dc5e683e916aa0414232809b161e035459a85f30c0a05dc02687be8137052c0af8cb1168900360068bcb02be2af400688a516aa02ec0828bcb08ca05dc30286070be634541bb8ef917721b745df83af179a1d0c04d43af9796052c23a8b450a1a2f1a1bbcbcb00ea026e0a58b44801b22945aa80bb179604142328a9b15322c3c06a8377157a05dc64b86050c0e182c2ee85f31a2a17a432586711d5e3b0407483c304b23fac2b9860f0d9219d482b8ae5008206fc1fd83dd06620d8c5d58ef9013618341d7800d0a16344c7d34377961e03544528b5501762f2c2328a9b15321f5c5e38475179a22f474e8e910c0a34643a18d2d192e17741f78bbf04b215cc1a0860f0cea0f745d581c1052e2e9c0938c9d06ed22f645e8bca8faf22945aa8399179611941fd84a30fae22f60a78b448faf0fec58780d501763a743028d19192e17741f58fe50fae2efa452cbcb10c3056c5d8437786ee2b923ebcecd06422b9467e8f148fa3072411b8b968f7b0cac1988bbf1d9a2ee23d4c38708ee0d0c796478d85e638e23c3c10502162c9c08b8b0e8ea7053c5e5473981c2356a25cc3431f1a032c1a189c1097214647a54715811227045f646d58ea62b4a340c1371b7d18f65a68b4b09022d3a289c22b1ab50af628982bd0b15159e02681768abf2b7c1428ad48a2b06fc24f447396c21b12227c34d0f02078c6b1441d92de3d420e6c35d03990fde165805a8723092c43c434f8896176434a847305be1b32163c2c70586092446c83f7058e26cc46a844908ca0d3c38a8caf0df619fc295853b1b160d244698c7f162a0c4c1cc897b07210fde16389b311ad0d3e16382c30e2a235402d82a51366283c4188a17089e317c37f85bf0df21a3c37d867f079610741a7841b140a0d441fe8db1199a31fc237817501b60cac09783ab0ce2180a163c8bb07ee159c16482650e2a235434086d50a2a0b1c6e8843b00b6283c50d8a170c7a1d1a28ac2c900b609945078957089e079c62f86fb0df219dc33f8c651a860a9c2af85150ee2285a36ac8d50d020f0c2b38e4508723e2c3ac851b1436255c253856f190626ba340c5670592016c50243f79176159c38a88d50a5632bc37e86f90e02189434c8c650b821b541fb87d1039a253c72289fd069e1ea21fbc5670e2a23541fb87391c8a1a0239cccaf0e02170437c8c650dfa1a6431287390ee316ac7e9473992a61f5c0e64681995e0b1c21d868087ef23541e18715195e1c042e086f918ca1bec33f86fd0d3218942b3846507fa0fdc0e687710d0223542248caf0df619fc63f831308ca1be434787388ee3391421c8759110a13344aa46d591aa1c5465786f90d1e1bec33f86fd0d3222ec2b382c90b02427c36a894f078609244a9844918fe0c4c3b884390eb222144a284a70ade3aa23b8d09f12a6235439cc951202e1aa44a6878d16291b5665786f90d1e0b1c722843b0d0227fc4fe834f0d5238cc4f946818df21a3c1e186811416113c1a7841b1c6627d2340c6f90d1e099458a863d0d021aa41a48dd10d9628ca340cdd1141918f637d867f089233341e186770df21604253856f0daa09846f145678e2a23542b3863d131232bc37e86f90d321a3c39c909f0d011ce62b388d50e2a18f44c48caf0e02170437c8c650d1e1bf434c86250ee20734340c93d05961e8c4c082491306261480b86a91c6625fa0e6c52b0a16079c34d824b0d621e1c171854505ce073419c81110e7118f62b3871511aa018402d843b0872261c1658981130a260c29785a3127a1b347c886f903ce19ec3408c650a2a157c15345678e2a23543f2825b0f7a159c1e589fd0f4618f23dec7e50c7a0b2c3d1805b13fa281465f852b0f5327cc7198d8a8c7b253c817863d14051e361a4839912f51c5616a88a48c6b0f142228b0a8a2b11041e58ccd07fa251c1ef44fd85aa21d21eac4fb071908fe08b8164846b10dc11a85150afe0f5411f891d11c624147a686bf078a15ac09486ed1bba22847038934847f1f6c11f43d5917214ac1ea8634846b08d421b8901123213f449c4635935626dc84789b48a2b08d421b85150c6a24142b58fcf1172086c4674635847e15ac7618c0a8a2b24e44be891909fb321448643d5915a3214455423fa03a234c5ce88f8846b06fc2098411090e16bc1298556846731b44748c6d0e2a113c47341bf887608d449d82350876240c11a843b116e10ec11a82d5040614ec2d781bf078a1bac0ff823f076208cc251843f11c235d4275852f14fa218426c423f993627e466f8a38837f08d421b843b1235008601081be846b080c2d78437046a0f5416c84fd047e155227ec515123a26942b5896d1bae10fc25183b109f90f5611a82030b5e10dc1ea84a307620ed41d982d9047e18d43c687bd08a223b445387a911791ef63de89a705b2305231ac3b118da18d211fc9c1011208fa3c6cd610b2a0c2c2be80211a82264a1eac203046a16bc21f84770aaa18d43c6856b1b760f523c6c635134e14dc5ab88ff1c2623f231ac9b912090f5645288790c6a22ea11ac2030b5e10dc1ea84a307620ecc11a85370f1a147415f8f5304a23dac7168ca48f1b27443c688e9133508d610185af07aa128c1d983b1086e10ec53a8234937336ec471423593a214dc6e982cf1372147415f8251046a32947b649b99372) (q (ReplayFast.packedGroup 6 0x112c2298820835b011c02081ad1779084e003881a841b247421c893a839b0de457c41ad95c60dcc5e1419785a234e20b1c573075105861e2834d1b290576161859c82a3111437e8cce811f080c24e4085810a023a08dc2d1119503e607c88c502360544491805b00c20b2416584391242226444188fb11b2244c12d857303ce34cc4934151924e046c07c88c50e3a0b4c2958cad0dfa1be438086250d3231942e081491106148c16587a311f6244c46c83c5089e1b5c48f8dd11131052629582d3039a32ea08dc0f9118a249447d856b124e32d445740f9924e046c49180f91366244c47d88d91576242208dc8fb00ba24940a4856b02a2236435f86ed0c5637746be811a82a3161c0a4813d122604a402d892511f63d3446c4149924a23ec2b582bb057e220c07c89231c021bb4315811b910622640a48595123e065408d41499132063408dce21115d03e64578927124a1f6c47d40a3835a264a041c08315d2056c57d408395d2028c5738adb010603e41398acc8107015c60f80b9191a0014109808281f3010c56a81050052028c573804715da011456f804315aa015402b82a304ca03a407c85ec820f14ec7fd40f996022bfa051c04500862b542af815101f2028c08d8acc8147057455b8027008e2bb40b089d301460cbc57f40a382a201140218adf15aa041c05180db15ae0524574416182ae2bea0aec15d15d103e600a805704ca058456e81a901f2085c57440f980ae099400a816115ba06a40a880450086157c56f81c715aa041c0238aed156e009c0b18acd01f217e4574820d000a02d462c8afe82c70994784416184d22b34574816115f505460a8826500862b540238aed07e22bf41f58af70526015400a805700b21054784847f159a2b6c1348e9315ba1d6c574415180862b540228adf02a2058c319829c82c7011c5768af306560114021855f0e062b541f88afd07d62bdc56f81c7020e076c3b78cdd15b611fc3d083a50f2905460238aed00862b541f58af700b201541f8905915f9046e70680f88147071c1428d6c813709d40eb406b89f6406a026c2ef005a00fc0e780510c7e3f641d184e6804300f46bb4005979600141d7400d818e1b3a002cbb1000a0bfc5a240059762026c00283ef179500160108abd00ea04a40268bc70f0e2c3c06b8163164e00140068327068e0d045e28bbf0d0e3c1c2ea85d10bee17742fe80f51dbe04bc0cb8ae4801b01345e3800d19f500165d38b0f01ae2af403a87870146009c0b18b27000a00845dc83571dee0bf41e886010262178418081290d0e2f140a8804d178e003420a806b1ac2247c485811b08822f321e8c03b01ae17ac2fb85c920a60a5c07a43578baa0d5c2fb860c82c72c3c010804d178e003408e8579174e10540a8c0a3025201345e3834706822f145e78bbf0d0e2de42ea4021957a01345e3800d068a00847478b26804301345e3834505ee028c0028787001a393467d8741174e2c3c16e815102c61b8c5cb802106150d5e67c85d482c7036c03a85f50be634542f485ff0c0a3bdc0988177088227220a8c0db00ea03dc7178e310bea0f142b98d150bfe0f7475d812f1bce19d2051c04d178e00340514005809a2f1c0068005014702ec05980ad178a2af45728347014500165e583ef009a2f1c3c3800d161e00a406b8ee3192e179c2f685fd000a2f34221846b15ca2f1402080c5068e3cb41c28bbf01462af403a81310882143471b806f023a2c9a051c7151d49001658780d71dc6179c2ee85f30bfa2f2c2f6802902362f14051800500ea01ec55e8ae50f7a058c61581511091028e0268bc70f0e00340978131082e028c572845b07162efc3b781970c1a371c593419785a22ecc0a8c7d1179d028e00680a306de116a08dc04d178e00341a38f2f20b62b92026c04d1761037606e811a809b013404dc1631795013655e80b305fe2d1403a804d001a2f2c0b08b0f01ae026c2368bc502a23b8c2f385dd0bfa04c420b845b06de0e1c70b8ae482a30fec0068fe507fa101436e87a906862efc572830b05da05441b7846082a3179470b409b961e035c03a80b3009a10fc3c38a9b1532325c7488177026a3ac41ec83d10c0a145c2fe812f0262079c12d834d09ca39ea026c04d179a0fa4593811707ce2efc23483fb02e2026c55e8861168a03845bd8bca81372f342348787009a0f9c5df809b02ee181c2f483e9164e045c58783fb0ea62d143a18ee2813702ec0568bc5044a2b92026cbcd08d21e1c0268bbf065a065c20680bb016602b43418bc5157a2b9432c84b91c5a2ee41b78356809b2f342348bcb0f0e05c42b3809b164e01345a281510e7101361f78b0f07f6035c4308abd0fae013405d8409178a12e47f247d787f60fbc58780d70fad218658780d701661f5e64b87438dba3f9204dc09b0e85159e2fd85f30d1618142b3840c8e871b1458746e3850a18360828e188a1b070462c8bce865300fc01683291e0912e60068b6d1d4e14d425c400d979600341d7c86116a90dde0ea8c58801b0ddc5a28171001a2c9c3718043023a06fa1bbc78708ca0ddc75883ae86ef0ddc58783ef82c22ec21bbc1fb07de1e1c21d846506ee3a421f7c0b3015a2af45f68ae486ef0ddc1d7cabd02c62ec21bbc1770c0a17f406b826501c607ec0948171012201d40b2812f054a0b32006c8a51796) (ReplayFast.packedGroup 6 0x20c0238bdb04620d2c1ce843f156a015c01b8cd480af14ac2c086c90d8e1b0462a807d03023de48028ce5037a0b4c30d85ce806f06b400a804700822f6c21f8729073a08c41a7801103f614240108083008a09141278239059e05f48028b6b0dfa0284082869903522fcc7cf8217099e2e42008c1ad002a1ca4020808300a6011c022801100ae095c04e800504960fe43a280a103510086139870f035a00540db87290386353c01b8021087e0b3c5ce90050df216f435f8808838706b400a8729036e070c70d8710838710dc0e1804700821fcc40d88411b7610fc1c78bdb1009070e21b871b0a0e33040e18b9d1b521f4a0e1c047008210fc14941b78e5206dc21d843710e21fb440a883f038609140e241c3808e011402083f918c2200a0dbc1c30e5201040418047008a06dc7a887ed0a12071412283f90472218c40182cf0b460e7437e8c2d0d3207347cf41c58a5607144018cd50d8e315474087ae838b353c01b8021087e20fc16787891029070e39480530022005c02b805904ae0274002824b07221d8c21d8d85061a2b2a0dbc1b71ea221c20dbc05300ae095c3b4824b000906a60238041158a2b2201bc4571a9d0086023804104863ce200ac1b7050e0054023804105fa2014121878b13c60b4c3d94015850e06dc0238041002a0bf44024015850e06dc29d81ad008e005c020805901063034604832b002a2c4c1ad83570616301200ac01504ca06dc0d68c0d008e30240208083016201145cd8043165e00a408180e90bda2c0460b4015836e06b4606804718120cac0208083016201145cd8043165e084c143853b006e005402b8f09162600a40818021075625a433681c5038634540028b8b1e3206a41078ac28043011c6048043165e0cac020808301621db460a853b004217843378e17075a2d243d68c13084e20dc5c187788043010c5978103005201145cd8021182d0d6e05883ab0cd619b42ee8d151c2e3c645a4814715850d5e1b18c1302be2b0a109c287036e14ec0d68055008e011401b8013002e0104021805901060d5c28d8f27042603cc6a3830d161a0de45978c0d173630245898b8b180a02c419580d5020605fc0e182ef0b9601442e289690b6e19741ad830106c201f418c8dd510b90de61ab851b008e010412189e31f921ecc169880486af010402382fd10050d3e0208083008e010c1a74287836e06b4143434f96762cda143c0410106011c143831580aa014c02b80590e66090c3c589e305a61c32143cc0d06e630220dbc1ad008e01040db843f071e2f6c83d8804836f06dc13942318082020c0238045173e0dcc5d042139e4e005400b8c8705963e0a0e6c373098e2e820dbc1ad008e011402081b7071e2f6c5d187fe836f06b40db8041008e0dfa0dbc1b704260a1c0e68060842706dc4338803036e219c3f682cf035a005c02c8557046213ec21b821306162b2a118c533107e35d440a41b7835a06dc2318047059e0d3c37c85bd002e016421b830b1ac2355461b88251a1a2152109c053002202741188cca836f0c5422f41ad835a06dc10985870b620c5417f434f99ca1a843ff4315808e010438f84251f92118217fc43d0e3d0bf61218fc88443206c3e9880f0f6a1d2462d880884270bf43988213036e21b44258221107a1fa4409874b05aa1eaa109c1b701f20bfc1098272844310e438f42138426014c02380450082015c110825707f1088616587a30e1e14ac38d834d02a2142402380410cc61a641b48fc7012209141104213836e084c0d642ff87461c3a17ec1b7035a16a4143c81510e2218c426843f1052339437d867f0a5e011c02083fd07e6200c7e4834906aa362c41f42138e3e073621c845e836f06b439182130b5616bc39487310a0e10fc67286f90b7a1bf434c86b50a5e06dc2a1909f039a33847cf82870e9e37446aa87e0850f39243b941cd848a3554023804500820fe414341b7887e339437c85bd00aa014c02b8059099a06dc1438457039a20346d48832839b01040238735002e016418584bc836f133421f8ce50df216f40db81cc850f39243ba87fd1ba21fd47008744839b39243bb88251ba2201c700874e836f133467286f90b7a392437e8669062a0dec3b981b71ba21f820dbcce50dfa1ad429883150df216f437d8287039a1e643a48285036d0a1e2b582871ae61cea151c2c70fd90a7671486c7213d073602980470082010c02b874904ae092c5688b22835b06b414e81cd0e620a8c17e82ff1b1e321447d42ff889a214402a80470082016420a8d8710350bf641581ad039a1cc414e8d9d100d0a8e0d681cd0e620a74151882b19862352151c1ad039a1cc41098c850e2d07360d687310e2e0a740e682a30896111c41542a380b201542328415008e010457a83fd0e31073614e81cd10a2208465c86f90b7a1afc3ec41cd853a1c6c0238041086e073214ec041008e0a4e1c78710835b06b4139c05500a6015c02c8732835b16ac0208047071e06b43fa87fb0b52200481d827307fa1fe2139c041008e0e3c3fc84490f9a30ea0d6c5a904e606b4020804700861b5402a8059082a2bd4149829d073e30a41f588070e9e1e8c40f88d502a20d3c52042938eaa23ec3d18c61105906b6139805300ae07ec12b81ad05260a8c125884a8547092c14ec82707fa204a149c273008e010481d8af484e7))))) (q (q (q (ReplayFast.packedGroup 6 0xd2407c802f11ae057645690971f8d00be3ab802f11a500de109853b000e057410b803703e626cc165852304ae06344a182b50252053c2808227069205d4129820d0746238a129ca11074629aa0bac1f3056a04a40ba88f913222844538825314e5095e109853b02ba001c10b81f30596148c111814f1b5905760038523175e0572106c8fb14f21e4c50c4175920a238c3c9892e806f05d401b88e282eb36dc21d80f8806f001c10983a31b6e10ec29d89b305960a1c00386810d96011c0d08ca8800f05d4003843b175e3d42003c00702ea084c29d8587041a085a003c175120a05d445082cb04ae05d44c8852303de084c1498007139627b428483a3046220bc13986450cf2091401b429384ae0b2c29181750526238c139892e85270b2c0ba8df10b56095c07c88e3048a0f140f782130596148c28482930122088c0c6882f125d0a4e1d18509069a1b4c1b484410cbe199463e86d11f8e13ac67689bc84e707bc6f4821d0122063430f4257859637c42d580f902ea238c13982cb0a4605d4109825711ea0a361d1834d0a5a1764121869284af0b2c6f886cb04ae084c1d185230b3e14ec654828d1e9205642bb8642851b0b2c10983a30a120d342918de9048a360417b83650cca1b442948fc684e705d44824257931a360201bc3a3193e00dc3ce84690519001e165852313ae27a4003859c84a7133473a402f8a1214ac6c5844507461d2c01742438d32198c284836904ae15120bac25305a6090c3d18273059637c42d582130a5607ec14986cb0692362c14e88d311f61424222802f8d9a28a46358175005d0a7616983c501f2111436d86cc85270b2c6f885ab042614ec143c3b70f8211645f841758d2a1994089833b081605d420f8d1720be1a12121c7a304a609cc1658df10b56084c12183a301f1090e1658df10b56084c469889105a60f141218287200a236c37c84f116dd0a1e222845113e9090e36583490486236a139c8d703de23e41658523042614ac284827307460a1c37e86630d3208c47e382451bd2024463c836706d20bdc1a48c570d9628ba143d021115909ce47c82cb1be216ac4ca82d30fca295a129c7a311860b2c2918df10b56084c295825311a623ec1a6850907460544331869906d23f1c12bc091048a37a2129c2530596148c6f885ab042614ac163834d0db2362c34989db089e07144ee4253859637c42d58243888a03e2109c2cb0492084a11ac22b0439084e07c83f7042508c61808d370cc637fc639836684430b1c51042178596148c20e421384261e8c48c42138426240446f89391b821d2a109c901042604a446f8f950d2a1bfc49c84450c8d084e1658d7c841f046473241cd8a560a720e2c34d03870e8c5da41bf834a12fa0dec11d0105023e23c848d0922122404741b784c20a9a008c0110a2906b600881be8353004411a418180222e1a0bec011058105ce0088c9482c300446a040f38022094a04ec01118f5020e00887dc80fb0044421406f802220ea02cc0111045015e00887ea80ab004435e4053802216d2023c01105d1008e00880228087004403740419aca0e8c3464021880605cc23840178a56340200ac4491fde191a009cd3f08dd004638c8011002e0084139801308a6005c0088041002a121c626404184e6004c00b8cb90df216f438b836f0022014c02c83bb0b5a1cc435f870e802b011c0218c49168630e2009c7110082005c139801308760582009c01700220ec4041801500aa004c0be805701e6027400b8011093201f20bec04104e605863988717190a1c6a041c01700220086240847d08ee0082020c017002a10dc7d28710802f01041398011010610e45ac816102fa0a9416b801707ee088200bc17d0082020c21c801100b22d6400b830b030220b41fb805b1ac20f143aa82c9101621145d6877c830309cc0208083087200445ac816102fa0b5c2c3805b05920a8c3a587790fca207a0bec04100222d640be805d0f6905f61398041010610e40088b5902c20b540be87b90f621d2c3db417d8082004402e8b5882c31e843cc87950f3e1d2c16783148107020c020409d8ebe05a2022c06102b6016a020c73104e6010438582d50e462e0c38740418e0e010429b801100a6016429c83be8083058404e80450082413a0b0c1ef013a09cc0b087c50ec61ebc7c8852f10c5058604e827302c21e3c39d8dbd0f4d05860f1809d04e630bc37c8c6502c2328c39f41618b7a1a9a04ec0151bb9020e008805300b201841e040578022014c02c80571f15005600a843f025209cc041871b0e46339437c868f083e0d343874083887e04a41398427027a1c3416986370e62020c6788701200a1d72041cdfb0d621c1c7228704802b09cc00a82d50e150056041871b027a005416c809c802b00440298059086e10a400a83b8813b011c0218c11165a301c1f88718810704a4139808301f21d5c38b40838e3209cc00883cb0d761bac295871107621ca203ec05300b201842cb8057944e0eea01bc50f02c1008602380430c410056029805916a20f02008c273035a004400a8c710e61005600a80210b0e0bfa00ac70f004206b400a8729008e010401b87610a1214ac02380450ff60e8c5d08c2d00ae09142a286c718aa3de43cb40578a56011402082390ffe0b3c2d184c71cbd00de00881fb035a005439485090082) (ReplayFast.packedGroup 6 0x39209cc0e7078a234c287834d102e20641e783cd1142096c0ba8571095e129c2c1841718fa170c049902d0b160ab4376812d0c561e9413881d5021a03ac2f386190b66173426282810375039e450825b0ae2129c2c1860f0143024425784170d4a1b9c0508dff01cb0af404940a18b22001c5114093834e2952048c175114215c425784a70b0602442d083c501261fc43f78959139614440ca825b03ce028409c8d572032074c07280e71b8a09c209cc3c5027103960f381950a220f142e485d501ca081409cc7d50c450396072809681430f1419d83350141039603a83510271024e25780910b420f140ba88a1094e160c1a6850f060206bc232888b032a00c483e8fff103a1a94356843f07f619941b283990362039404983990f9207940f3853d0b85039626a81e4812741f4356867b0f3a03942b8817d0a1e0d34180866506ca0f140ca881d0676187c049879300ea009c3528fff094e395402885fd0ce6067c1d6853f038a2c620d8cbad13e106be0d78971082e259c4b18dde835f143c0ca882f02a227a2048c8e3120a05d445080910eca1d9c0718975035e1d9c3b283010a1e0d342b884af1f2a1e4c55c86930d22064c19d86630cee0dac1b2817d016e171468a809500ee01743c08972835f024445081750eca1d9c07189750586143c25781291cba06bc0d8882f10222e120d8c3010a1e0d3425381b103e20daa0d8c7650ece0c04287834d094e06c41b281f18cc219dc3ce826706d906c603a8193054a15c419c80b7012a17542e885c90bfa0a6c073817d0cfa18bc137825f025d038e180850f069a15c42c58f4d0dde1bb469b86630cee37fc1b58f2b02fa064c03a8339016e34a2048c50f114215c4018819520fa20bc3c9861f0d5a1abc09480910cf618bc3ce8e2101c6271c161816d0876270a0bac8e302ea22842b884a70b060d3448283c507c20c043cd874d0dbe39d468886a50d5a0e8c668867b1f2a1e7403a80e5203e06c41f382f10c1e096c12e8fe1109e21bc41887c8836324144508175078a1d346888571069a39d41d183370dbe1ab433d817d073a103422a868282eb22842b8817511a6143c0d88a551fba162c3778d371ee20634469858b0dde198c529896104a207bc29b8ec50122409c1cc8f32836305d42578417034f023400385a082eb238c1e288a10ae2129c2c1834d0602143c3cd874d0dbe344473a86a50d5a0cdc2338cd10cf63e543ce807501ca05d442781a70c064124097417591421b7c356867b0f3a03943cd86a519a23e5403a8301078a15c40be86570dda1d34688834d1cea119c1cc833707f610fc05b80270a1e129c2c181750362318c0f2886f034e3414301819e83cb29dc6c441b18dbe1ab433d879b0d4a33447ca83c50ae205f4688834d1cea0cdc05b80271d7217542e4886b0ece0fdc80f886e82eb228436f86ad0cf61e74072879b0d4a33447ca807506020f143a68d11069a15c473a8467066e02dc013850f094e160c02481a70c0605d475c85d50bb619cc1d6837506e204bc2e182f103d216e20bac583094e0f141a683010a1e1e6c3a688a10ae239d436f86a50d5a344419b84670cf633447ca80750f3a039402481a70c06064c0e086570dda0e6421f84af03f6318c0d8819f03ca170c2938175171a10ec54285af171d05d65318a3f02ea28f20f2cf95038b079c097419f99a23e541a68583033d069e05b80270ce2175c1d6809506ea0dc42e182f103ca003a0cfc375025e079c2e1417d878a0c043ce810f07b905d653b851b0a9d05460f3825b060241f458c827d0d4a0b6c6f34139878a079c12d82ad0c761a54210408d811a0b0c02d8900811b023447e88f9120a20c447d88d301df07140a8408d920a23e404680ef099a23fa077c44501de1b1c62a8cce81df39b4469408d906223ea023c47b08ea06b201bcdbb117d00be2b588be800f148c16580071f1605d40af817d029636fc077843b1c8a084c0f7802f1bd2088c122818d034e067c2848047011a14ac09c8dff006e195c2c44139841a23ea046c1a7031a07bc071853b084602345268a250a5a04e2046cdff04621ab433c86650f3a023451840478596084c0038e450a463e2c21d8175029636fc077815f02fa00bc6f481ef044606340d3819f008e29e45388a4f051a28da023c0070a463e2c0ba815f059607bc11181a7042610ec722818d008d067e469819f141a28744fb90171425067e46982450a0a15bc01b8a3b0a8a12dc36384cd18aa287c4649021135905f60f8819e827314247e386c90d1e04e40be8a7114ca1b62106c3a30a5623e41a6824302a1011e163852b14ca011c10688f9211e290a106c3a30a562c547f48a5882eb0b2c003817504f505f67e7882f103a0ff452e413991f2359452340a18ade33ac1ee404791f604e4050850902fa0d347ff804682fb29ac53389bf0ade12ec673900e82eb148c00385771e4d028647d8139060202845334139858e2862050c301069a011e53c8ff314bd00de3e0853b084628cc16383a3073a23ec7ff8a2c800f0b2c1248006805f011c3654007800e0b2c6d682130a76085c00380370d0226cc1658523025204e40a78501005e05f467180070596148c10989b30d0200dc29d82170252053c280802f02fa117c3e081fb0a760edc07c8cab158e0284578402f848a14ac0fd82cf044e)) (q (ReplayFast.packedGroup 6 0x12a43628efd0bea2a8c2db8aa902b22a1c039807515121f2c547417d807214945464175820241920a3c04b154200e454683eb1d9a2a8a066caa508da02ec19b804b154200e4546810102ee181432c80c300b312ac25483eb0635012e25584a700960334553833303760c145458059019a2a9c0258aa903762a2c01c8a8d0952052c54780db02ae05d455181ad028d05d676d839502e9051e0a3804b019a2a9c0dd8a8b09562aa401c8a8d02962a3c06d802d007612b43598b5b15122a1c03d85b70bbd051e02580cd154e06ec5458aa902ae2a4401c8a8d02962a3c06d84a906de2c8455186b307062a2455583e91c3d03360a38aa5068e03345488125092a1052066c0cd153a15ec55740cd828e2a9417080cd152d051e25584a700960cc41828363150e2aa40a381591521051e55680bb0956129c0258331060a0d8c543802d05ee00e4546803b020212a478d81c903a6073c54a8a970fc62a4a066c493155d026e0a58a8e80b32a941b18051950e057c554404b8372026c548864d0be600e454680cd154e012c545812100a202e405d8183028e2a5c5528a95151e06043718a9c80a300b431f8039151a00ec080805100b203260be8a9680b300e4546803b020218fc016805103820334553804b151604843258083154a01645448aad20aa06ba02cc0cd154e012c54581210c9217543268659005a016455181e5019239cc5434059895612a40e3404b805a18fc0668aa70c9a17cc32c8039151a00ec08084ad095612a406a85b3009601440ec817d15122a5c0398a870192066c54e818100b22a941a08aa3038f0dcc18c419b80722a340e38283152a08ac54f404b81362a4431f85f10caa185c01c8a8d009602e405980bb152e2a1c552818101d22a74132819b12ca2a4a0ecc039151a00ec080805102fa2a5c0ec822f153d076601c8a8d1d820a240d7c22d152905f60e98aac819b026c548863f0be200e454680cd151603541eb8f5682eb0fac69341478166051c54340cd805a193404d8a91019a2a3c0a58aa8819b17cc01c8a8d007612b42558d0701b61cb41f585b315562a8c03d807515123c34543409b8c9a00b40d7809b154e0f5c0ba8a8a813706e432485d50c7e19340168039151a00ec08084ad0956076455281f10152033406080c700a22a5c5448a8702fa07440e5838900e62a5454e8a9303f616cc04d80d5151507c60ec8aa5024a06e43268659005a00e454681e515463c7c8348aaa83cb18fc32a8039151a00ec08084a9094e214c0e0805120ea2ab20ecc1250caa06e432784a9094e033c1a38043038207120dcc335155906c654a8a9d03722a4a0d7c63f0be200e454681af1c7e2a2a0d7c64d005a05d601c8a8d007612b42558153027e2a1c547807501b616ca01cce0f1522045c5458039154206f4553833307ae06bc31f85f11dc6076201cce0f00722a5c54882e1153a15dc55740c38dba2a8a01cc0390686030c54e8175152220d40e081dd155a2a4c0de8aa703621ae430a819b022e2a2a0dec575155d05d601c80c3153a045c5458175154e06f476981c103ba2a3c0f28a9282eb00e4061817102ea2aa20ecc0ff151d05d61fd81ad0a9a15f2061c1e103b100e60ba8a890072045c54580291c1e2a4455280c3154e11b405d80fd153a040472c8f37155905d67078a9101fa2a741178174818703f454e8aa5068a2ab408e8101095a12ac0ea833903e22a4c0ee8043018603245448a870072009c72a80730b66034c07d41f183aa3b4c08b8a8f151607962f7819a83b30d0c0688502838b135c55641bb866606ba0cdc4ad094e09a40cd41b18952129c0ea833b09ad06be25584a707ae0c1a0cfc3471c79064e7968a88832305645544183817602e45528a9703b2020a0bec1c9155905d616e8a9e825b02ec6904101825a2a440828a8d02162a2c0808ee6825b04b454581031c1e2a3209cc4a9094e135a096c157155104ae03a80e782a62a1a072c07b01c704fc54740d9863e2d72050c53308960df204acf0502260414361400381760dc4001409181b6241a03bc2d1052a060a015c905012a22842b888e302ea0244015807710be001c0fd8a8310ca038a04ac3c511c622842b8830102ea0244015807707c60afc0f98007069a129c2c184cd012a34dc6b18dff0a3a099c542836d0dda36aa04ac571095e129c3778611057a09644e340778cea33441318f948057238c4508091000e00ac4f881750f8e07ec3e480e2805702440ba88a10ae2028425880d90dce00ac003858b144500ae06c86e70cea197c0ba80a1096622840c984b10056096c04881fb0ae212bc1a682bd01ce0f146fc817d07ba0d9405b833b01ca171468a8eb9012a01dc7a740e5800e21ba06cc175014212cc4508191096200ac04881fb095e3344471834d01b2206409c80e7057a282462986ef025604b41e680e48273036440c88a102ea024405088e318fa12cc0c884b10056096c0fd8571095e129c2c1860f079a0f3c20c80e7069a096c15e82ad0dde07ac072c6630b720d941b585d5016e025206cc8a104b615c409c40a191c6028466880e503d207ac27884e31142096c2b884af0272206440b80e7057a1bbc3768d370c5612ec138826d05f604340cf80d901ae10820cfc00f1d7d04e62538583078a183a073c41701250396257841701ce0f1446981390dce) (q (ReplayFast.packedGroup 6 0x12408c80e117d6015407d8117003e034c5888e3917e6038c028836317d2019403985ca81c71b744e640e180122d1c01380fd17ae2fe408a803f065a03843e18cdd0b8e17542f6864f1d7207ec0718117162227341038fab1712099418781d7180612bc5cc84c709ad038e07e8bd717f204541968027007e038466e85ed00122d1c71d810081c303f403940dd81622b02004c009009103365f489cd0f21012607e80ff168e2f5c5b1804908ca371c6ae8bf90196044c06681171622059475681db05c22ec406e83fd18060754615404996c603945f5804901c22d1c07180f715d21cdc0858101822e2c42071cb63009203845a380e517d62fe40898d6b071638b411f404981ca2fac5b180cd17ae04440808bf900aa043c1c58ecd044a38b408b8be9139a2fcc56080e3009213fa087c0e517d604045fc805516c603340ed811701c504065b18bd7022203945f58ed3168e35ac07bc3411da2007c2e940e581ca3b4c5a3811716222d8c0858029019a05dc302860b0bba3b845f98c031e221dbc58081d301eb2ba4073cb99045a2ec2072c11717f20cb45b1803f019a03f4071c07317f22c440148b6302263c1206ecbd7162200a45fc80d1180607542e38df70c9e27344a58bd9095e14ec26d40cd817602cc0568bf315823ab45744055866e015471c8bf281970cec60140c981b600ec05d8e56817f033c1e0807f1582009c1c28beb070e30041f8803b01b603dc2fc80bf17ae0c7c00280b501870ddc60140bf80a6300c00281d30f9d01fe5f680bf09ea1484716838714c62fa403f8b63016305645ff407f817e38b4058800500fe08645c481cb17da14741c38c011d662fac00282e117ae030c07c8d2f08d22fe2061c00501721194194810502162cac06e8b10817f2fb40f78f0081632fb40fd807f017e30f4105821517120e04128822d1806199c7598b9917d22fac0bf81991c6a396a04dc0bb017202b45f98bb115d22fb410582151e0102665b18bd7022200a42e285e90b7617cc08e8b2b01aa01ee0748b2b16c62f5c088829501e901ce5eb81d51805019601f81db1d9a2faa02cc339180500f629b82290aa100060008c02803b055c5ff40018ca62fcc56080b700a600045c48059007a2fe45888ed5022e2caa000cac117e6014c0f08065067a000413a80a3003a394a032c5d717e62b0405b805300e60d145f4836300c901ce5f581e100e62c4413a8d8c80e72fe45f98ac1016e009c0878b0117322ffc0398145168d01ce2f18f11045a2ba2032cef7168e00260a28bfe8003194c2eb80b716220c9c1a0833d17f22fa44e6810f06c600041848303013212bc00481fb1d96324c0e48b98807b194c05b8053064e073c02c8bf9021e329c0fb8ae9007a24a202cc32706820d145f58be905de0d8c0f64055865a0ccc5f582f317d101466218e3a8097077402a403983a602e47ed400f801e06f4553807b00722a3402c8a8b01aa012c5508465014a17ec36e8175065a2a8a007c039151a016454580d5037a2a9c03d80a50bea012c55084a9001e0dbc59080c2801f12ac2568039151a016454580d500a200ec2db804b1542003c1a18b6d150e01cc0c9405980962a84007834300b2048404d8a8701963b241888043003e01946e88f888137026c0258aa1155a0cbc061409b8136014401c8a8d00760404058861901922a5c05a85c70c9e2ab404d813881930164090804b1542003c1a18039151a12a40c080d1010621a40ee81b08163026c25484a70d6e071204dc0590242003c0e0808301910166007804b154200e45468aa700f62aa47988aa3065a01640ab865d152217ec683809a80f7003c0258aa100722a341f483eb15561e34551400f801e0146014802700a22a2a007caa501ca2a4405d804b154200e454681010956003c555846b02ee181432c8aef0185003e0668aa7001e11d4554400f801e2aa4213845c801f2a9401c8a8d151e036c0078a8900f602c2007ca8f001e01d454380e70bd217fc0728a9100722a34552804b15420334553834509da156c2b08aa902be1b745458aa31dc6038c1ee83f10cea2aac6688c7d08ea106c67d8133153a0b741d040e781ca2a4401c8a8d154a02ec0668aa700962a8401d81010c0e17d4306812d15563b345578aa30af60cac54e82990b89003e0728a9100722a3406d803b095a12ac2db800f0c0e17d4301860d01ca2a4401c8a8d01b62a9408084ed0ac213bc096812f026233b467b841a81cb012c55080cd154e0d145528039151a00ec08084ad095604940728a8f01b606445438027016e01d42db80e71512030402181c10b8a0cac06140e780722a3406d80b081cb012c55080cd154e0d1401c8a8d01ca2cc423f8aab07e2030a072c039151a012c550813f15162a9406180e3895612a469840cd819a2a445528141151600e454680e501b6038a072caa5019a2a440a08a8b01ca2a240a380e7027e04ac547414780722a341f481471555039e01c8a8d007612b425580a50bea039c2db40e5954a033454881411516039405880e7804e039a058c0b100962a8401c8a8d0076066c1b7837306422a8a072c14101ca2a2a0a0c04b154200e4546803b005203540be8aab03060fac0a38aa315120c84058836f033601cc03d8a8702822a3a0cdc4ad095635ba0c1c17d155600e454680d500520cdc01d84ad0956) (ReplayFast.packedGroup 6 0x1efa016c00d0012002c071801f80062cac0048e371621002e0068bf900062cac0048b1101aa040c01d89a907d62fac00f80eb0bda00b476e8ecb00162fca016c0031656002458880d50206007c07585f10d1600345fc804f081d007e0068bf900062cac1f58beb0012038a006c0031656002458880d502062ac4007800d08ca007c5b1809b005a325c0bb86050c0e17cc2f486c51d8203a41e1857304b20a5c744862904da073c601402d801a007c5b1809b08ca000c59580091622040c014803b1e0a01640708bf2803f0124006c0031656002458880d502060034075801f17e600b46008003165603e42358b630072002458885e70bda17cc36283f108922fac1a080650096228201cc003165600b4600800d003e2fcc0048b1104ca03b423985ed07e22fac1a0806504f500b600680091622000c595802d009e01345b1806d180600e40e480e680db01345b1800d00062cac0048b1101aa040c574806d168e2ffc075814f0bce01d66918ac080db4174771404d809a3bcc574800d00122c440018b2b146a1b3c00280c7048e3074560404d803e2fcc05d907916c500b60169079001a007c5f980031656002458880d5020600ec2e5832b1abe2faa016c01f17e62d8c05d800d00062cac0048b1101aa00ec02c8fd4801b007c5f98003165600245888103007600b40368327068a0d045f48beb18060f4c1ed8bff00ea3b04006804d028a2d1c0ac8ac110b2073c0e48b8919162e62026c01f16c6300c5f58be917e6000c59580091622040c014803b1562003c03d8b9919162e240e7804d183101ee08180290076072482a8c190bd2013473c80e880eb300c5f98003165600245888103005217d42fc85e9001a2c0439e837717322e245eb818701d20994051400182b20002006c0bb016e00345b1402d966200b2032c003165600245888103005200ec0298005180602f419c8d988097000c59580091622040c014803b17ae354c0258005017a074402c8cdc805b2ffc0168b4716c6000c5958009162203540a78ac100ca109c67d876b1ab62f9c1178ae908b60dbc77885e10bd617dc03d4065803e2fcc600846b01f100b6004812902ca00245888003165633ec01689471ab609944b28d52805b000c5958b6317ae0b74032401f80062cac0048b1102060d1c00f8b47005a05c40b28ea306de01fc57480ad1c2e09042f085eb20a60a5467d8bd6805b399c5b1401f805a007c0679068803f0d1c20a8cfb18062f5c5b1809b00122c440018b2b0076075403a809917d20cbc00f402d97fe053c5608c01028a00b45f58f3117d2053c5608b6301660d1c0cf8cfb180601d65eb80091622000c595803b066a075404c402d96c602cc0018b2b068e002458880d5020600a41f88eaf0bf233ec0618bd6803f1e345f5401d817e0ee2004c01d0011002e3c68be88013002c004804717fd00265b1800b087e007c0048b4717fe057c560802d17f235740658003165601d41f58f4517d501d603a80b3004e000c59581050076341c71785f50bf2105c68a8cdd1d7607ec123843d1762016c674402d80ea02cc01380031656036c5fc8105007623ec09a8f5920c634b40bb83e507fe00b43028f0517d217f41af82f9026204bc2d9841b03ce09840da818f030900b65fc800316560fac36e8bea803f002c00f847517fd007e5ff8b630242000c595810502962d1c20a8741033e0c9c5f48bf3180600b42bc8bd703aa0b8416e80c917622f9c142822b1731002e5b18c0100161194235846917e62fe41a381210829002e07c801f001630040018b2b07e22fac0588b63020a026c01d80871e0a300c0ea857917ad02c6016802717d22b04798815f0941021e601833506722fa47988bf28017000c5958b63013634640054065850a2f9c2898b98803f000c4d48bf916c6000c59581050ace341c005cb470013052c5ff4003822e02c45888e0f16c6371c5fc8113003e000c032800915d239fc0058c96801300247078003003e371c04384a311f5021e6e38e0f00120314069849f04060ec403f808702c9034e00f800311f502c6707803f81362d8a00fce0f16c6002400f8c008007383c5b180091802000c00fc46b08d22fcc5ff8bf9023a067a001c0651c1e2d8c0018bf9023a007c6408e4d082a30c41a2834717d62fa45f98c03007e00b476980d3168e182468d81d3039203d200fc00317f23a547078b630136000c5fc811d00ca2fac01f80b117e60cac08b80fb01a62c4400f8177005218143058f050cb219c477f83ad17d20bbc07283188163000c5fc848700062fe408b8ed30161000e7078b6302260fec03280091802045c4e686dd17d60cb41f388470d061a2432c8671063a0c5c1768ec917e602ec00183ad01cb1344601409b8166026c56040e1890e2ffa069c11d1c1e2d8c0858ee716210196032836f1c1e002460080110ba6034c00f8bf31dda0dc45f540d3822e383c0328ed3090e05a2058ce0f02d1019608b836f1c1e2d8c0048c0101f211ac2348bf317f20d1c7518ed302c901564e6898d06862f641dc86dd072d01262458bfe801b05645604009809203f45eb8009168e015423f9061162204346af8beb007e3b845f9807300ca0034560406590b231045f44055809201540328ac1016e2fcc241820e80ab015456080658162012202ac0fd17ae2fe408a8009168e)))) (q (q (ReplayFast.packedGroup 6 0x166203dc43f0252232c12d8fb5055100ee01d86510b3605345654075886a16ac6b34073936616ac21a8da5111e16ac21a8da5000e0184163887306ba2272038c07111c6001c2d584351b4a26cc7fb85a11116233c0a888a080e33fdc497406f8a5e14ac528406d849614ac37e87010d3217046488fb1213d01ae1ae82c680cb0b4c73540599236326c49d405592ba2f4416f8ba480a70654006401d8a720072028c0250aae36b4029813d02960144012825500ae364a029cdad00a615e413d4053804a00ec6858613007603e201ec08913c500960128039854203c413d4025807207d4012829f009209ec15982b5035600f201cc06f00b6009473280391b590096029827b04fe049c0c081df004a15ec67f8c8b1f7d014e090805300a2020a029c57904f215d46458121068e33fc15a8537047a32841d8841480a30784390404f8cea19dc62a86ed1b4101262d780030af9011619b8090808708e47a1823a807f023c2d8403d829605aa01cc16b027a10f2016d039127100665f1893a802300ac50e40038b5e000c0088123005a00e414f806f0032126c02484628033048c2d7829f00de155c27c814502b635ec6478c6905b2006201cc02d0b5e00440918003209a35e43138e0f0aae08442ca848f09060c944a5842b046630846198b3d162e31145c98aea803316bc29b85551f0a010c00c9044805b16bc00883b10aae13ec27c8053005a3f24035822f008e41346ed8ec3182500b62d78011005a056c000402d8b5e0044091817b0762155c0f08c75145601140018039087e336c47f890311a624146a288f8802316bc01d83b507660584001802d007a16bc01d854b035a15240308011076a3dd404082cd027a3564157403d800616bc01d81ad005a15242a58cb71b22059a016c5af0076004421f81ad000600fc79d80fd0b5e08440ff846502122c6c0278b71163e03546958b67005a146401e404f8b5e311c2d7803b0732119431e80d71d6a013c59f8bc9184602e436e8d1907d630d2027c33b009e2c945db87bf0dba0fac5dd404f83a602e40278c24807f000c0ff80fd035a16bc62781ad007e074c0e781c916fe322c5ca403f835a04242d780110076119401f86a3009e3d140d686a3021211945998c1b188e336c64c404f8a761b740168b33095e1bdc70a403f82122dc45678b5315b20cec0578f0b19322da436e8b06800716bc001803b076a0ecc1d88161035a004401f8462800716bc08f815709a6055409f8153022e119429d81ff009e155c7ef84fb00a635e4218832704ea118c1b78b8517de2ff45fa8b29157e02dc1d681cf0005013e2d783b30762120c0b0803f04662fea026c3b30b5e03cc209857c809316bc2ab81e109f213ec024853704aa015c04e904d086206ac09d8143027e31a47c2404b882203ca024c5af076214d422b827700720d641ea8322807f047c0b980df007d010e2ca81df1ac216bc7778b5701a20ecc4c68e8d02c208240c4403f842210c201dc4a5008e128a01cc5af0e1100b64a58556805316142d3401f85ae20e200ec08b01090036287882e801700ac4974009800e21da001cf410cdd0006000803f000202a40068bf900062cac00589a907d62fac00e8ae91d9e3c34004401d800202ac06e400980020024560816d016e02d423d8bf301b22ec2005c001015200340018b2b00122c440818e3717fe27340a28159168e2b0405b80ab17e62ba42478343003900060068bf900062cac0048b1101aa002c0168ae9003e2fcc6ae8bff00020ff40a28159168e2b0405285f50bf234542f187bb07363bc2000c0031656002458880d5020603ac0068bf900062cac00f8bf3066e00245888103005200ec2f68cdd00e6000c595803b00122c440148103001a2fe400f8bf3066e17b466e800b17fe3574000800503a6300a00fc02d001611940068bf900062cac0048b110086007c5f58039005a2ba4005846500062cac0048b1101aa01240258b631eae179c5ad80748097002c2328039003e2fac19f8ee4803f00e40168ae9001611940068bf900062cac0048b11065a0fac3b68c01003e01261cc800d17f2002458889cd07ae0d0c5b68bff07722c240678c8717a6059201cc02d15d200345fc800316560024588836f007201245f583eb0cb50126016800b08ca00345fc8003165600245888383008730044d4846916c6033c02a8e368073002c0068bf900122c440018039165500b60068bf9001600b4600846717e603142348b63000626a45958009162203540818029007602942fa85f90bd2012466e8043139a03aa021c343008501260068bf900062cac0048b1101aa040c20280ea805b002c0068bf900122c440018b2b005a00e620084051c6d00b6005800d005a2fac0248bf31aba2ffc0a280c1168e01341b781591582012c01c800b001a2fe40048b1100062cac02180d5020600a401d85cb06160bb4203404d801a00240538e2d003601c456080cd00960c2a021c1c100e6048c021404b8182002c2329008809300345fc800316560fac062838708ca00340048b1100062cac71b8b39139900b60058465001a0e2c024802d1ab9012600584651e1a1f2c5608b4700920cfc797404997e61b7401cc00d00062cac0048b1102062fa44e6836300a100b6062833f0771002e0068bf9005a2fac19680091622002c0018b2b01aa) (q (ReplayFast.packedGroup 6 0x2428d8f270102225c00a801702a2235200bc00914e20194536401580122762009c00d002e003400880091186003400788d506ba0052008c00f11aa003c00680090076295c006805d002a002448c80090a56092c0ae400d802201cc0068013004f003c488401380260f147dd86950dfe111402f864680270f147dd86950dfe1114667400d80e600441e28013088a3eec34a86ff001a014c38988b119ca03bc037400d80e6004c22280110e9600240068027010203bc03780830d5500361e28fbb0d2219dc34986b50cc611142b78c9f060200347d481fd0f061362013c2d51161004e009802700fe02044d14027802201cc0298573078a160c013805d010222c44f68a7f1a86381c31c40279272004e005807300222284125851f069a0f140e1862d0c8a19e43498c53117215cc14a8e2105d606342348d090985004646a800f80e6004c02d800f0022099401580148023099400880811439004600a85831aca1a44132808114fe01744f6825b02c6293a007c05b04ca01cc00980150012003c0088027150201040d3402780e6004c008800700b6222c00a85831aca1a441e580330d2627141258026802301cc009805b001e09940088014801f018400a8009044201ac4e582c3011a003c6c0857305ee13cc038867480d7001c4ac824b010a26c2030c0150a3e110403083fd0ae628543724061802a0d346b286930386294a02dc05b00f201cc009801500c20204035407f80562682035c89107fa11042b1889a80c301cc009807900b600544c589a300830ff4220804080b70b240398013002a01e42208009007601fc640805b00c233cc0358b31068a3604043857b1e4e13d427b845d071a2b8451e8a211b2e2a02043c2c9001200ec13d81571afd01ae03c807f0592016c0308073002600541fe8441010e002401d845d13ce15ec16c806a810f00ec1648c8100b633cc030800908ba279c2bd8c871c122b840948b4080ff01cc0098015088201e41fe82c9001200ec22e8bf680f301cc0098015000e0024469808d1aca1a5c67889d712c2079c67689ba804f189434c8d5709d63f1a00ac0091239004e0398013004e005400488f9058e3764040891880df0204498401581020b1c00a83bd1ac9009e03982c70592002402d802711f201bc8474027858e11241e18dd9004e314c3a5869505a61bfc8098078804f0b2402d801780122462009c01300e611240038009004e0174163807f0112005c4cc83cb18a61a5437f900f12ed005e224800700123fbc1d186f9002e1a3c1258d65127d01fe163800900fe3764046407f858e0174224800920261bec37c86770d1e35940438a6e804f004c039844900fe40f400486fb0df219dc347808b0592016c16380271aca021a045c6f90d1e1124004808b12f101fe009807308920b4c62f86f90d1e01fc045c3cb18a60b1a044cc27133e250203fc44905a6317c37d8677001201fc28d85a91e4e0b1c043899680ff01fc22482d318be1bec33b800914de0b1c043cd7111f101fe00488f91bb20b1a009c073089216040038009002601fc12d82d313de317c37c8c65205e221468e83cb11f101fe039801300120b1c046800911f201e61a68d8b0a5e2322013c007110a009c4f54013858e331c1e183fd0892001c6ec80790ae6158c31a86e51b5e32f40098d9f110a0b7c1b0836309d6332203cc007001201e402e896b13f629ba03cc007001225244fd89e080eb15c42ac4061800e00ec030406b982a2ddc16f800480ab257402a82dd05c22ea2030cc8116e500b608d88b4801310e40044029878615bc0144009805a26cc004888f005a00ec07c89b300ea3e2c28d88bf1196233c6ec88c0805b26cc016806100d63e2a039c03b01f101ae01d80f90a36001c443888b10f2372c6ec807280c300b4004800710e500b60308009007600b403588a10eb203e42c28905117224bc48888e307860ff4130861c805b00ec49c802d00fe22d2004c03b0012001c4d9843900c2232c49c802d110e37045304009801201e4003888b0496021445c4079800e01ac169887f0fca21f2004c0091366233a004c03b001203e4285824b13662304224801707460b1a004c9b30011009e125850b0a56021c16981e70d360734714835d1c5639c417382e30d8e01e405981111922009c04b87df0859021e29588b11ef20b5437e869919220b1c01d852b0746279447d89b314ce29a452f4085852a065a041c52f197a0232040c007007616a46b0819d1c9a0d14475407f85ae368c7aa407b8b0231546e1860e80eb0b1c4e540718796160c62a8e891362334c4d7403b9fee00ec3b88071058e0042039c901117e0d7443e4071887601c42d585970a4601843b8803b1fee002c4188dcb157601cc44e40718ee23fdc01d84170b0e024c046834d0b5601c421f80470b2e0184291807500f60b4c1ae81e7148a263c787885680f727547f989ce80eb257c7f9895a80e300ec20b87711fee161c04985ab08764074626403b800e00ec7fb85ab1fa620c447c88971102230c46b8151122900ee53d803b0b5610d403881430b3500ee01d807080e72404443892b02a2232a038c4350b562c7201dc5ab086a2dd47fb843500e216ac163803b1fee01c40038073136601d422b807b087e04a41cc89df0b560014613824b05be221480286fd0df21a6463285411bf6) (ReplayFast.packedGroup 6 0x322c26584bf062600547f8804f0e6a08dc702400580a6003416a800f195e1bf400380130d3200f4029800d05aa003c65780070012004c125800500be1194006806500c201b2004c007001e004c1258053001a3da401382d50a5632bc37e869919220e6400f81f50012006c0218735071e3ce425f81bf003a0bd40d1810700460054006805305aa003c65786fd0d32001c0098f69004e092c295801f1f8e03e40238058808708bc702401b8a7212f426080150e6a02440214009803e014c00682d5001e32bc37e8007002600ac0fa824b0a1612d4268852b0d32324419c83991ed2009c37d867f00ca018401e85390012006c1a982f31b6a130402e8015034a3f1c1d380f900863e640488107072610fc02384570ea202540204043800a010c11e400980a6003416a800f195e1bf400380130d323da4013824b0a5632441cc86dd097a002400a8cb3000a010e5f6803f0561002626081a5001241aa01ec04f1fe20052007c007003e014c031800f004e00a437c868f003e00342a38ddd057601040288129002a019c37040339f42013a014c00d1d0214cc027807906aa00a2007c265001e075c0464029801a0b5400c8c5e801f01bc0fa8063001a00ac2978d3b048a003c01e8096800f00cc014801f0572009c29081f300a6003416a868100fe005403e804f0a6632b437d86311a7a010c7b08041000e36bc01d4043801a014c16a8533195a1bf4334834b01f20e6c050809f00b606cc00f81f3001d00ce006805305aa32bc38085c10df618ac00f82b9004e096414a852b160a00a429080011a760b9402f8245049e11947b5818d04da09ac2b98eea80530afc00fc053001a0b54032803305b2013465786fd0df21c04312869918ca17040a480490052007c00885211ba2003429580331d0a13c416a8caf0e02170403286fd0c4a1be46328699029201240f782450df618c43158261004e0a546fa8d3d036608ec021802b0a7201dc10f804f0ae606342178e3704d5007e00f800d00a60b540268caf0e02170401980650dfa189437c8c650d320524024802903de091437d86310c56098416c82c5004e0a5469e857104da06cc0c68d0f0131007e02680530066003400f8029048a0b5465787010b82019437e86250df2319434c814900921bec318826105b2000404d857700be0a4402a8465092e12642428be117be01145f2402980a60134019800d05aa32bc38085c100ca1bf431286f918ca1a640a480490df614ac69d80271ba2004402e802900750136029800d00661dfc32082d5009a0b8c14a802705b200ac2978f910092016c1628ba8809b0034029803304c20b5416c8245005614bc2d18f911d0a01240f18069011201346458295043a0b14013409b836609140f78d0f008637a204cc043043d003e7df800e809b013400740038006003a028c051001d0096012800e807f14ec01f403d807a003a047c53b011d025e1f6800e8127154c00740918a763df2046c595001d022e0d5800e80fb01f400740899f8a003a03cc9e3001d01d66b0800e80bf14ec02f406f8a6e003a034c51d001d018e28c800e80b709440074059857601e2025c13d00b100e615d8038805b129c03a400f9202003c04186e718fa1bb4392872700960a942b5857f005a22d46e481b704c207a40f589311b9e0f141e483c71eb9012e007856b0b1a1b9c034805b08ca012c0314069a06a003c2b5858d0dce018e49c8c550c8d016e07c800f127237ac48686e7190a315448c8cb91456013a02bc2df0dd1013616a86fb0e0218c42e0828b05c606cc1228cd88097296c49c404980de004a001c5af0002000c0ad81a8800716bc001805b009201a40318179009a015a024c00300b6012c024405b8b5e2f7400282e10ef62dd2001c5790005013e47a805b009e23947fa86e718aa2f52027c8f111ce239404480f911ea216c045805b009e13cc17b8d6111da164c477408b8116016a044c8e5114e016c04488f10ad63eb43738c551ef223d2045c56b11c9022647288e711a2016c2b586bf07861bb433b804907f636cc1ee8d4d11d9021e6728916810b1b9c62a8b0319ca22ca041cdeb1aaa23f46e686a7133a224c734887c81030aec000406f911621e443f887d0ad6321435f88810b4a1b9c037887b18fa03e481b8457086e21dc15b82d3099204a4155406f911621d427e808110e621f412c856d1bd61bbc37686e70de6137c331862b18aa1704037900f1d0231dc1e9846b09ba13a41b288788103222c43a85470fee21da03fc52103e607e40d08235031501462d780511eee07d40d58d7a80f304dc7b74029894e00a2039c56b009e0f7a038c68f0b7a1382037c2591d4101ae06b8d4b1f55016615d8432800f001c02c4019800e006201fc007007d019e0038c4a80cb001c3974061800e1caa02fc0070b610176003890e80b7001c4794053800e22da020c007123500ee00389028067001c466402b800e24ca013c007113d005e003843c802b001c4704013800e2222008c0071259003e0038936801b001c49d400980ce0c8a003c00d0012001c43e4009801a001c0048881004e0034003803b01f221e427e874a801b0034482800f001a0044009800911f20b4c00a8cf10e021d1a00ac2d303ce002447c82a70aca42844694013801202344e74011801a00ec47d400d801a003c00880130b52))) (q (ReplayFast.packedGroup 5 0x6347108005001a000c07c80830026002c0fa8fa10109004600280830dce315437686770dde1894024816f002200d42248cd709d614bc47f83c31c22015c03d82670401004e0008009001a001400180f9120a24446f583fd0dda19dc27982f700ea24bc6d988e280170004004800d000a000c07c80830dda19dc0098905001601d417b84f31221004e002800d000603e404186e718aa000400488dd201e22ac62e808680170004005891c8023001446a890b006223da006c005000200444508e490dda22e412c800c8023001400880150ada424a008c011002a00142b68c0a8023004c0028e490dce315416a82cf002222ac66988ac802310fc3c28010802b14ac00285070002004c37a856b1125004e00082d5111900460028001000e223c72486e718aa228c7bc88ce8003001c00088cf0022000400380051d8600bc6054011800e0004467800f9182003c3738c55000a000c07c8007089240f2007c005000e37ac45f4001801e001415d8001175e00442a3801311f215ac4b68c0a8027001415d80010022003c5d785070b1e14ac3738c55191234d2008c0050006003e007805f0101003e15d802501f2151c007801108ba2fec5f7846b16bd004601c82bb19ea36b415d80250116024c6ed400f800a00440098015002e0aec0078000802f001c00288c3006e22ea00ac01300220994003800501f2005446088c300e21a7c0108083117e1bb4373856b0cee33447088eab0d520d4403540158576000401f845d004a37740a581450aba15ec34e4013802210dc07c8547000a020c37885bf0dda19dc00388c1117622fc2b58c6f1ae213cc1d188c705ee01d2008c01102b6055c000857704f5004621f80070022012c21b88c101f211244674011800a06a400b400f811e000a006c0050afe24d448881631209001e002800d000e32d4488821b07862412003c8a9001a001c02482a5000a3b0c45c88ab190a302c4568069000a132429981ef0065003600480050ad615a400380491ba223f2004c0050ad63492003c005001203e41528ec317821be4003800d0ad633bc5be88aa801b001448288f705a611246dc4009800a002463380068013000c0024007800a24142b58cef11710016006805305aa00ec00a8005008200646d74005801e0014008803b00a6007c003805d078600241478026801f014c00f80050022001c01d805d002a0f0c0048027001a0b5407c874b0a8e0102004c00d0b021f9c01686f9009201a40144007801a014c16a8caf0dfa34dc0028011007600ac26686df00290016007800700260034295805305aa32bc37e869919220e6400f8f69004e1ad401580050366) (q (ReplayFast.packedGroup 1 0x3e40008893112a37ac1e183fd08921bb437380730cfe31541fa900f128d0026009800b000200240068005000603e404186ed0c5609340088063011a) (ReplayFast.packedGroup 0 0x6800700260004004800e8003004c00680050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21712 : (runProg 6 (evenMask 217) (s21712,get4 s21712 0) p21712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h96 h102 h106 h116 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4540,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1098 u30 30),(R (R Z5666 u102 102) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2247,(R (R Z7767 u30 30) u64 64),Z2247,Z2247⟩,Z3445⟩,⟨⟨(R u65 Z206 65),(R (R Z4913 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1346,(R Z5859 u127 127),Z1346,Z1346⟩,Z2488,Z3722⟩,⟨⟨Z546,(R (R (R Z5017 u15 15) u79 79) u106 106),Z546,Z546⟩,⟨Z1729,Z7038,Z1729,Z1729⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3886⟩,⟨⟨(R u1 Z823 1),(R (R Z5353 u102 102) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2007,(R Z7511 u64 64),Z2007,Z2007⟩,(R u57 (R u53 Z3116 53) 57),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4596 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R (R Z5704 u102 102) u127 127),Z1126,Z1126⟩,⟨(R Z2320 u46 46),(R Z7812 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3527⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R (R Z4951 u15 15) u79 79) u127 127),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u124 Z1436 124),(R Z6537 u30 30),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2504,Z3762⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5037 u15 15) u79 79) u115 115),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1814 u115 115),Z7231,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u117 Z2786 117),(R (R (R Z4101 u15 15) u79 79) u115 115)⟩,⟨⟨Z897,(R Z5407 u127 127),Z897,Z897⟩,⟨Z2042,(R Z7622 u64 64),Z2042,Z2042⟩,(R (R Z3232 u59 59) u64 64),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4648 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),(R (R Z5754 u106 106) u107 107),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2402,(R (R Z7839 u46 46) u64 64),Z2402,Z2402⟩,Z3614⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4970 u15 15) u79 79) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1535,(R (R Z6847 u30 30) u64 64),Z1535,Z1535⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z3803⟩,⟨⟨(R u78 Z680 78),Z5084,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1853 68),(R (R Z7289 u46 46) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2880 u64 64),(R Z4141 u102 102)⟩,⟨⟨Z970,(R (R Z5487 u91 91) u127 127),Z970,Z970⟩,⟨(R Z2082 u102 102),(R Z7674 u46 46),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3339,Z4406⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4703 u115 115),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R Z5798 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z3674⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1623 32),(R Z6978 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2724 53),Z3861⟩,⟨⟨(R u78 Z697 78),(R (R Z5156 u106 106) u127 127),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1936,(R Z7450 u30 30),Z1936,Z1936⟩,(R u57 Z2926 57),Z4182⟩,⟨⟨(R u68 Z1013 68),Z5560,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2160,(R Z7736 u30 30),Z2160,Z2160⟩,Z3385,(R Z4492 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4560 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,(R (R Z5673 u102 102) u107 107),Z1103,Z1103⟩,⟨Z2264,(R Z7781 u64 64),Z2264,Z2264⟩,Z3471⟩,⟨⟨(R u65 Z214 65),(R (R Z4919 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1358,(R Z6061 u30 30),Z1358,Z1358⟩,Z2492,Z3729⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5022 u15 15) u79 79) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1738,Z7083,Z1738,Z1738⟩,(R u53 Z2756 53),(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z5359 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2013,(R (R Z7530 u30 30) u64 64),Z2013,Z2013⟩,(R (R Z3179 u46 46) u64 64),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4616 u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1158 87),(R Z5718 u107 107),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2330,Z7820,Z2330,Z2330⟩,Z3563⟩,⟨⟨Z334,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z334,Z334⟩,⟨(R Z1470 u30 30),(R (R Z6553 u30 30) u46 46),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 (R u53 Z2518 53) 57),Z3778⟩,⟨⟨Z599,(R (R (R Z5042 u15 15) u79 79) u115 115),Z599,Z599⟩,⟨(R u4 Z1822 4),(R (R Z7253 u30 30) u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z911,(R (R Z5430 u91 91) u127 127),Z911,Z911⟩,⟨Z2052,(R Z7643 u30 30),Z2052,Z2052⟩,(R u124 Z3301 124),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4659,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u32 Z1196 32),(R (R Z5767 u106 106) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2407,(R Z7847 u64 64),Z2407,Z2407⟩,Z3620⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4974 u15 15) u79 79) u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u78 Z1545 78),(R Z6873 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2634 u59 59),Z3827⟩,⟨⟨(R u78 Z684 78),Z5107,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1871,(R Z7369 u64 64),Z1871,Z1871⟩,Z2895,(R Z4152 u106 106)⟩,⟨⟨(R u4 Z980 4),(R Z5525 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2093 57),(R (R Z7683 u46 46) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4714,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,Z5819,Z1302,Z1302⟩,Z2461,Z3684⟩,⟨⟨(R Z461 u14 14),(R (R Z5004 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7000 u30 30) u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2728 53),Z3874⟩,⟨⟨(R u78 Z701 78),Z5165,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1948 u46 46),(R Z7470 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2951 57),(R Z4188 u127 127)⟩,⟨⟨(R u53 Z1041 53),(R Z5571 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2196,(R (R Z7747 u30 30) u64 64),Z2196,Z2196⟩,Z3413,(R Z4500 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4573 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R (R Z5686 u102 102) u127 127),Z1115,Z1115⟩,⟨(R u124 Z2285 124),(R Z7791 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3485⟩,⟨⟨Z228,(R (R (R Z4940 u15 15) u79 79) u102 102),Z228,Z228⟩,⟨(R Z1367 u59 59),(R Z6309 u30 30),(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2496,Z3737⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5028 u15 15) u79 79) u107 107) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z7136 u30 30) u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2760 53),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z873,(R (R Z5381 u106 106) u127 127),Z873,Z873⟩,⟨Z2026,(R Z7556 u64 64),Z2026,Z2026⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4321 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4626,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1164 87),(R Z5731 u127 127),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7824,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3575⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,(R (R Z6567 u30 30) u64 64),Z1487,Z1487⟩,Z2573,Z3784⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5047 u15 15) u79 79) u115 115),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1831 4),(R Z7268 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2818 53),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z916,(R (R (R Z5453 u91 91) u102 102) u127 127),Z916,Z916⟩,⟨Z2064,(R (R Z7651 u30 30) u64 64),Z2064,Z2064⟩,(R (R Z3314 u96 96) u127 127),(R Z4376 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4672 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1212 87),(R (R Z5779 u106 106) u115 115),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2415,(R (R Z7852 u64 64) u116 116),Z2415,Z2415⟩,Z3635⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1554 32),Z6905,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2673,Z3831⟩,⟨⟨(R u78 Z688 78),(R Z5130 u102 102),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u53 Z1891 53),(R Z7424 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R Z2907 u116 116),Z4158⟩,⟨⟨(R u4 Z987 4),(R Z5543 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2140,(R Z7688 u30 30),Z2140,Z2140⟩,Z3372,(R (R Z4475 u102 102) u106 106)⟩⟩,⟨⟨⟨Z175,(R Z4732 u127 127),Z175,Z175⟩,⟨(R Z1313 u30 30),(R Z5827 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R Z2477 u46 46) u64 64),Z3692⟩,⟨⟨(R u78 Z478 78),(R (R Z5008 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1680,Z7024,Z1680,Z1680⟩,(R u53 Z2735 53),Z3878⟩,⟨⟨Z758,(R Z5177 u127 127),Z758,Z758⟩,⟨Z1982,(R Z7479 u46 46),Z1982,Z1982⟩,(R u57 Z2955 57),(R Z4267 u102 102)⟩,⟨⟨(R u117 Z1056 117),(R Z5586 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2207,(R Z7756 u30 30),Z2207,Z2207⟩,Z3420,(R (R Z4511 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4587 u106 106) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z5692 u102 102) u127 127),Z1121,Z1121⟩,⟨Z2308,Z7797,Z2308,Z2308⟩,Z3498⟩,⟨⟨Z251,(R (R Z4945 u15 15) u79 79),Z251,Z251⟩,⟨(R u32 Z1399 32),(R Z6489 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2500,Z3750⟩,⟨⟨(R u68 Z577 68),(R (R Z5032 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1788,(R (R Z7168 u46 46) u116 116),Z1788,Z1788⟩,(R u117 Z2780 117),(R (R (R Z4088 u15 15) u79 79) u107 107)⟩,⟨⟨Z887,Z5393,Z887,Z887⟩,⟨Z2030,(R (R Z7596 u30 30) u64 64),Z2030,Z2030⟩,(R (R Z3206 u122 122) u125 125),(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4633,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),(R Z5745 u115 115),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u78 Z2384 78),(R Z7831 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3593⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4965 u15 15) u79 79) u91 91) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1531,(R Z6789 u46 46),Z1531,Z1531⟩,Z2583,Z3794⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5053 u15 15) u79 79) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1837 4),Z7280,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 (R u87 Z2848 87) 117),(R Z4130 u91 91)⟩,⟨⟨Z941,(R (R Z5469 u91 91) u106 106),Z941,Z941⟩,⟨(R Z2078 u102 102),(R Z7666 u64 64),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3321,Z4396⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4686,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R Z5790 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2448 u107 107) u127 127),Z3642⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R Z6942 u46 46),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,(R Z2691 u60 60),Z3839⟩,⟨⟨(R u78 Z693 78),(R (R Z5137 u102 102) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u117 Z1914 117),(R Z7444 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2911 u116 116),Z4166⟩,⟨⟨(R u68 Z1002 68),(R Z5551 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2152,(R Z7708 u46 46),Z2152,Z2152⟩,Z3378,(R Z4488 u102 102)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5842 u127 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2483,Z3712⟩,⟨⟨Z517,(R (R (R Z5013 u15 15) u79 79) u106 106),Z517,Z517⟩,⟨Z1717,(R Z7031 u46 46),Z1717,Z1717⟩,(R u117 Z2741 117),Z3882⟩,⟨⟨(R u78 Z797 78),Z5332,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1995,(R Z7502 u30 30),Z1995,Z1995⟩,(R u124 (R u123 Z3088 123) 124),Z4284⟩,⟨⟨(R u117 Z1067 117),(R Z5661 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2215 u59 59),(R (R Z7762 u30 30) u64 64),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3427,(R Z4520 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5667 u102 102) u106 106) u115 115),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2249,(R (R (R Z7768 u30 30) u64 64) u116 116),Z2249,Z2249⟩,Z3446⟩,⟨⟨(R u65 Z207 65),(R (R Z4914 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1347,(R (R Z5868 u115 115) u127 127),Z1347,Z1347⟩,Z2489,Z3725⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1734,Z7048,Z1734,Z1734⟩,Z2753,(R Z3914 u91 91)⟩,⟨⟨(R u1 Z828 1),(R Z5355 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2008,Z7514,Z2008,Z2008⟩,(R u57 (R u53 Z3122 53) 57),(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4598 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z5707 u102 102) u127 127),Z1127,Z1127⟩,⟨Z2321,(R (R Z7813 u46 46) u116 116),Z2321,Z2321⟩,Z3530⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4952 u15 15) u79 79) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6541 u30 30),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2505,Z3763⟩,⟨⟨(R u68 Z589 68),(R (R Z5038 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1815 u107 107) u115 115),Z7232,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u117 Z2788 117),(R (R (R Z4104 u15 15) u79 79) u115 115)⟩,⟨⟨Z899,(R Z5414 u127 127),Z899,Z899⟩,⟨Z2044,(R Z7631 u64 64),Z2044,Z2044⟩,(R (R Z3233 u59 59) u64 64),(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4650,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),(R (R Z5755 u106 106) u107 107),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2403,(R Z7841 u64 64),Z2403,Z2403⟩,Z3615⟩,⟨⟨(R u68 Z366 68),(R (R Z4971 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u78 Z1536 78),(R Z6855 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R (R Z2611 u113 113) u122 122),Z3806⟩,⟨⟨(R u78 Z681 78),(R Z5087 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u68 Z1857 68),(R Z7291 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2881 u64 64),(R Z4142 u102 102)⟩,⟨⟨(R u4 Z973 4),(R (R Z5493 u91 91) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2086 57),Z7675,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341,Z4414⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4704 u115 115),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1250 57),(R (R Z5801 u107 107) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3675⟩,⟨⟨Z440,(R (R (R (R Z5001 u15 15) u79 79) u102 102) u127 127),Z440,Z440⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6979,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2725 53),Z3866⟩,⟨⟨(R u78 Z698 78),(R Z5157 u107 107),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1937,(R (R Z7452 u30 30) u64 64),Z1937,Z1937⟩,(R u57 Z2927 57),Z4184⟩,⟨⟨Z1023,(R Z5565 u127 127),Z1023,Z1023⟩,⟨(R Z2161 u46 46),(R (R Z7737 u30 30) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3386,(R (R Z4494 u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4564 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R Z5680 u102 102),Z1105,Z1105⟩,⟨(R Z2266 u60 60),(R Z7783 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3472⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4920 u15 15) u79 79) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1363 u59 59),(R Z6129 u30 30),(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2493,Z3732⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5023 u15 15) u79 79) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z7084,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u53 Z2757 53),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5362 u102 102) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z2021,(R Z7538 u64 64),Z2021,Z2021⟩,(R (R Z3180 u30 30) u64 64),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4620 u107 107) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1160 87),(R (R Z5724 u107 107) u127 127),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7821 u116 116),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3566⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z4957 u15 15) u79 79) u91 91) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u30 30),(R Z6557 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u57 (R u53 Z2524 53) 57),Z3780⟩,⟨⟨Z618,(R (R Z5043 u15 15) u79 79),Z618,Z618⟩,⟨(R u4 Z1825 4),(R (R Z7256 u30 30) u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53),(R (R Z4113 u15 15) u79 79)⟩,⟨⟨Z913,(R (R (R Z5444 u91 91) u102 102) u106 106),Z913,Z913⟩,⟨Z2053,(R Z7646 u30 30),Z2053,Z2053⟩,(R u124 Z3302 124),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4660,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1197 32),(R Z5770 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2409,(R (R Z7849 u46 46) u116 116),Z2409,Z2409⟩,Z3629⟩,⟨⟨(R u68 Z373 68),(R (R Z4975 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u78 Z1546 78),(R (R Z6880 u46 46) u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R Z2639 u59 59),Z3828⟩,⟨⟨(R u78 Z685 78),(R Z5114 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1874 53),(R Z7384 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2901,(R Z4153 u107 107)⟩,⟨⟨(R u4 Z982 4),(R (R Z5531 u102 102) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2095 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355,(R Z4469 u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4719 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1309 u30 30),(R Z5822 u127 127),(R Z1309 u30 30),(R Z1309 u30 30)⟩,Z2463,Z3689⟩,⟨⟨(R Z462 u14 14),(R (R Z5005 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z7018 u46 46),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u53 Z2729 53),Z3875⟩,⟨⟨(R u78 Z702 78),Z5168,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1949 u46 46),(R Z7473 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2952 57),(R Z4254 u91 91)⟩,⟨⟨(R u53 Z1043 53),Z5573,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2198,(R (R Z7753 u30 30) u64 64),Z2198,Z2198⟩,Z3415,(R Z4506 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4576 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R Z5687 u102 102),Z1116,Z1116⟩,⟨(R u124 Z2287 124),(R (R Z7793 u46 46) u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3488⟩,⟨⟨Z244,(R (R (R Z4942 u15 15) u79 79) u106 106),Z244,Z244⟩,⟨Z1394,(R Z6361 u30 30),Z1394,Z1394⟩,Z2497,Z3738⟩,⟨⟨(R u4 Z564 4),(R (R Z5029 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1765,(R Z7144 u64 64),Z1765,Z1765⟩,(R u53 Z2761 53),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨Z879,(R Z5383 u107 107),Z879,Z879⟩,⟨Z2027,(R Z7561 u46 46),Z2027,Z2027⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z4322 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4628,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1165 87),Z5732,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7827 u46 46),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3585⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z4961 u15 15) u79 79) u91 91) u115 115),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z6597 u64 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2576,Z3787⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z5049 u15 15) u79 79) u115 115),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),(R Z7274 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2820 53),(R (R (R Z4118 u15 15) u79 79) u127 127)⟩,⟨⟨Z917,(R (R Z5463 u91 91) u127 127),Z917,Z917⟩,⟨Z2073,(R Z7659 u64 64),Z2073,Z2073⟩,Z3317,Z4380⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4674 u115 115),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1215 87),(R (R Z5785 u106 106) u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,Z2418,Z3637⟩,⟨⟨Z387,(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),Z387,Z387⟩,⟨(R u32 Z1557 32),Z6914,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2678,Z3833⟩,⟨⟨(R u78 Z689 78),(R Z5131 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1909 117),(R Z7430 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2908 u116 116),Z4162⟩,⟨⟨(R u4 Z989 4),(R Z5544 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2145,(R Z7691 u30 30),Z2145,Z2145⟩,Z3373,(R (R Z4476 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4905 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1326,(R (R Z5831 u115 115) u127 127),Z1326,Z1326⟩,(R (R Z2478 u46 46) u64 64),Z3696⟩,⟨⟨(R Z490 u106 106),(R (R Z5010 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1689 65),(R Z7026 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3879⟩,⟨⟨(R u32 Z777 32),(R Z5189 u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1984,(R Z7482 u64 64),Z1984,Z1984⟩,(R u57 Z2956 57),(R Z4268 u102 102)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5653 u102 102) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2210 u59 59),(R (R Z7758 u30 30) u64 64),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3422,(R (R Z4512 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4588 u106 106) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R Z5694 u102 102),Z1123,Z1123⟩,⟨(R Z2316 u46 46),(R Z7799 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3501⟩,⟨⟨(R Z254 u14 14),(R (R Z4946 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1406 32),(R Z6491 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2501,Z3756⟩,⟨⟨(R u68 Z580 68),(R (R Z5034 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1789,(R (R Z7169 u46 46) u64 64),Z1789,Z1789⟩,(R u117 Z2781 117),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z888,(R Z5396 u127 127),Z888,Z888⟩,⟨Z2032,(R Z7604 u64 64),Z2032,Z2032⟩,(R (R Z3207 u122 122) u125 125),(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4634,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),(R (R Z5746 u115 115) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u78 Z2390 78),Z7834,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3595⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u78 Z1532 78),(R Z6825 u46 46),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2585,Z3795⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5056 u15 15) u79 79) u127 127),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1838 4),(R Z7282 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2859,(R Z4132 u91 91)⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5472 u91 91) u106 106) u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z2079 u102 102),(R Z7669 u46 46),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3323,Z4397⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4689 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R Z5792 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2449 u79 79) u107 107),Z3647⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1611 32),(R Z6945 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2692 u60 60),Z3840⟩,⟨⟨(R u78 Z694 78),(R (R Z5148 u106 106) u107 107),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1925,(R Z7447 u30 30),Z1925,Z1925⟩,(R u57 Z2916 57),(R Z4170 u115 115)⟩,⟨⟨(R u68 Z1004 68),(R Z5552 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2156,(R (R Z7728 u46 46) u116 116),Z2156,Z2156⟩,Z3380,(R Z4489 u102 102)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4910 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5849 u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2484,Z3713⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5014 u15 15) u79 79) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1718,(R (R Z7033 u46 46) u64 64),Z1718,Z1718⟩,(R u117 Z2744 117),Z3883⟩,⟨⟨(R u78 Z799 78),Z5336,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1998,Z7504,Z1998,Z1998⟩,(R u124 Z3097 124),Z4286⟩,⟨⟨Z1076,(R (R Z5662 u102 102) u127 127),Z1076,Z1076⟩,⟨Z2242,(R (R Z7763 u30 30) u46 46),Z2242,Z2242⟩,Z3430,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4552 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1101 u30 30),(R (R Z5668 u102 102) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,(R Z7775 u64 64),Z2253,Z2253⟩,Z3469⟩,⟨⟨(R u65 Z208 65),(R (R Z4915 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R Z5871 u127 127),Z1349,Z1349⟩,Z2490,Z3726⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1735,Z7077,Z1735,Z1735⟩,(R u53 Z2754 53),(R (R Z4052 u15 15) u79 79)⟩,⟨⟨Z833,(R Z5356 u102 102),Z833,Z833⟩,⟨Z2010,(R (R Z7527 u30 30) u46 46),Z2010,Z2010⟩,(R u57 (R u53 Z3123 53) 57),Z4297⟩⟩,⟨⟨⟨Z35,(R Z4600 u107 107),Z35,Z35⟩,⟨Z1128,(R (R Z5716 u106 106) u127 127),Z1128,Z1128⟩,⟨Z2323,(R (R Z7814 u46 46) u64 64),Z2323,Z2323⟩,Z3531⟩,⟨⟨(R u87 Z323 87),(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1447,(R Z6545 u30 30),Z1447,Z1447⟩,Z2506,Z3775⟩,⟨⟨(R u68 Z590 68),(R (R Z5040 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7234 u46 46),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R Z2805 u102 102),(R (R Z4105 u15 15) u79 79)⟩,⟨⟨Z905,(R (R Z5419 u91 91) u102 102),Z905,Z905⟩,⟨Z2045,(R Z7633 u30 30),Z2045,Z2045⟩,(R (R Z3234 u59 59) u64 64),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4652,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R (R Z5757 u106 106) u107 107),Z1182,Z1182⟩,⟨Z2404,(R Z7843 u46 46),Z2404,Z2404⟩,Z3617⟩,⟨⟨(R u68 Z367 68),(R (R Z4972 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u78 Z1543 78),(R Z6868 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2620,Z3823⟩,⟨⟨(R u78 Z682 78),(R (R Z5090 u91 91) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u68 Z1859 68),(R Z7342 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2883 u64 64),Z4148⟩,⟨⟨(R u4 Z976 4),(R (R Z5505 u91 91) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2089 57),(R Z7677 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,Z4416⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4707 u115 115) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,(R (R Z5806 u107 107) u127 127),Z1288,Z1288⟩,Z2454,Z3677⟩,⟨⟨Z450,(R (R (R Z5002 u15 15) u79 79) u106 106),Z450,Z450⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6981 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u53 Z2726 53),Z3868⟩,⟨⟨(R u78 Z699 78),(R Z5158 u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1945 u46 46),(R Z7460 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2928 57),(R Z4185 u127 127)⟩,⟨⟨(R u53 Z1030 53),Z5566,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2193,(R Z7738 u30 30),Z2193,Z2193⟩,Z3390,(R Z4497 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4568 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1113,(R Z5681 u102 102),Z1113,Z1113⟩,⟨(R Z2267 u60 60),(R Z7786 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3475⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1364 u59 59),(R Z6193 u30 30),(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2494,Z3733⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5025 u15 15) u79 79) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),Z7087,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2758 53),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z864,(R Z5376 u106 106),Z864,Z864⟩,⟨Z2024,(R Z7542 u46 46),Z2024,Z2024⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4624,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1161 87),Z5725,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7822 u64 64),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3568⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1472 u30 30),(R (R Z6561 u30 30) u116 116),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 (R u53 Z2525 53) 57),Z3782⟩,⟨⟨Z619,(R (R Z5045 u15 15) u79 79),Z619,Z619⟩,⟨(R u4 Z1827 4),(R Z7261 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2809 53),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨Z914,(R (R (R Z5449 u91 91) u102 102) u115 115),Z914,Z914⟩,⟨Z2055,(R (R Z7648 u30 30) u46 46),Z2055,Z2055⟩,Z3304,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4668,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1200 32),(R (R Z5773 u106 106) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2412,(R (R Z7850 u46 46) u64 64),Z2412,Z2412⟩,Z3632⟩,⟨⟨(R u68 Z377 68),(R (R Z4977 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1548 u96 96),(R Z6900 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2667,Z3829⟩,⟨⟨(R u78 Z686 78),(R Z5127 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u53 Z1879 53),(R Z7392 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2905,(R Z4154 u107 107)⟩,⟨⟨(R u4 Z984 4),(R Z5541 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2100 57),(R Z7686 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4720 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1310 u30 30),(R Z5823 u115 115),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2472,Z3690⟩,⟨⟨Z464,(R (R Z5006 u15 15) u79 79),Z464,Z464⟩,⟨Z1659,(R Z7021 u64 64),Z1659,Z1659⟩,(R u53 Z2731 53),Z3876⟩,⟨⟨(R u78 Z703 78),(R Z5171 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1950 u46 46),(R Z7475 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2953 57),Z4258⟩,⟨⟨(R Z1044 u23 23),(R Z5576 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2200,(R Z7754 u30 30),Z2200,Z2200⟩,Z3417,(R Z4508 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4584 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R (R Z5688 u102 102) u115 115),Z1118,Z1118⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z7795 u64 64),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3489⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4943 u15 15) u79 79) u107 107),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1395 32),(R Z6409 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2498,Z3739⟩,⟨⟨(R u4 Z566 4),(R (R Z5030 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,(R Z7148 u46 46),Z1782,Z1782⟩,(R u53 Z2762 53),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨Z882,Z5390,Z882,Z882⟩,⟨Z2028,(R Z7574 u46 46),Z2028,Z2028⟩,Z3200,(R (R Z4324 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4630 u115 115),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1169 87),(R Z5737 u127 127),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2377,(R (R Z7828 u46 46) u116 116),Z2377,Z2377⟩,Z3589⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6669 u64 64),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2581,Z3789⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),Z7275,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2835 117),(R (R (R Z4120 u15 15) u79 79) u127 127)⟩,⟨⟨Z919,(R (R (R Z5464 u91 91) u106 106) u107 107),Z919,Z919⟩,⟨Z2076,Z7661,Z2076,Z2076⟩,Z3318,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4676 u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1218 87),(R (R Z5788 u106 106) u127 127),(R u87 Z1218 87),(R u87 Z1218 87)⟩,(R Z2426 u15 15),Z3639⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4993 u15 15) u79 79) u102 102) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1560 32),(R Z6916 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2679,Z3835⟩,⟨⟨(R u78 Z690 78),(R (R Z5133 u102 102) u115 115),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u117 Z1911 117),(R Z7433 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2909,Z4164⟩,⟨⟨(R u4 Z990 4),(R Z5547 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2150,(R Z7694 u30 30),Z2150,Z2150⟩,Z3375,(R (R Z4477 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1328,(R Z5837 u127 127),Z1328,Z1328⟩,Z2481,Z3707⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5011 u15 15) u79 79) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1692 65),Z7028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3880⟩,⟨⟨(R u32 Z778 32),(R Z5192 u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1985,(R (R Z7485 u46 46) u64 64),Z1985,Z1985⟩,(R u124 (R u123 Z3084 123) 124),Z4272⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z5656 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2212 u59 59),(R (R Z7759 u30 30) u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3424,(R Z4516 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4589 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R (R Z5697 u102 102) u127 127),Z1124,Z1124⟩,⟨(R Z2318 u46 46),(R Z7801 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3521⟩,⟨⟨(R Z277 u102 102),(R (R Z4948 u15 15) u79 79),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1418 u60 60),(R Z6493 u30 30),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2502,Z3758⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5035 u15 15) u79 79) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1790,Z7197,Z1790,Z1790⟩,(R u117 Z2783 117),(R (R Z4095 u15 15) u79 79)⟩,⟨⟨Z894,(R Z5402 u127 127),Z894,Z894⟩,⟨Z2033,(R Z7608 u46 46),Z2033,Z2033⟩,(R Z3208 u125 125),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4636,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),(R Z5749 u127 127),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7836 u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3596⟩,⟨⟨(R u4 Z353 4),(R (R Z4968 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1533,(R Z6828 u64 64),Z1533,Z1533⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),Z3799⟩,⟨⟨(R u78 Z635 78),(R Z5076 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1848 68),(R Z7287 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2865,Z4134⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z2080 u102 102),Z7670,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3331,Z4398⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4692 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1244 57),(R (R Z5795 u107 107) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3651⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4997 u15 15) u79 79) u102 102) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1612 32),(R Z6958 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2721 53),Z3841⟩,⟨⟨(R u78 Z695 78),(R Z5150 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1928,(R Z7448 u30 30),Z1928,Z1928⟩,(R u57 Z2917 57),Z4173⟩,⟨⟨(R u68 Z1008 68),(R Z5553 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2157 u46 46),(R (R Z7729 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3382,(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5855 u115 115),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2485,Z3715⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z5015 u15 15) u79 79) u106 106),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1723,(R Z7035 u64 64),Z1723,Z1723⟩,(R u117 Z2745 117),Z3884⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5339 u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z2001,Z7507,Z2001,Z2001⟩,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4288⟩,⟨⟨Z1082,(R (R Z5664 u102 102) u106 106),Z1082,Z1082⟩,⟨Z2243,(R (R (R Z7764 u30 30) u46 46) u116 116),Z2243,Z2243⟩,Z3441,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4556 u106 106) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5671 u102 102) u106 106) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2255,(R Z7778 u46 46),Z2255,Z2255⟩,Z3470⟩,⟨⟨(R u65 Z212 65),(R (R Z4917 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1355,(R Z5989 u30 30),Z1355,Z1355⟩,Z2491,Z3727⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5021 u15 15) u79 79) u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,(R Z7078 u46 46),Z1736,Z1736⟩,(R u53 Z2755 53),(R (R Z4060 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),(R (R Z5358 u102 102) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2012,(R Z7528 u30 30),Z2012,Z2012⟩,Z3158,Z4298⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4608 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1157 87),(R Z5717 u107 107),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2325,(R Z7819 u46 46),Z2325,Z2325⟩,Z3534⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4955 u15 15) u79 79) u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1469 u30 30),(R Z6549 u30 30),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 (R u53 Z2512 53) 57),Z3776⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5041 u15 15) u79 79) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R Z7237 u64 64),Z1818,Z1818⟩,Z2806,(R (R Z4107 u15 15) u79 79)⟩,⟨⟨Z908,(R (R Z5421 u91 91) u106 106),Z908,Z908⟩,⟨Z2046,(R Z7642 u64 64),Z2046,Z2046⟩,(R Z3235 u64 64),(R (R Z4352 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4657,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1193 32),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2406,(R (R Z7845 u46 46) u64 64),Z2406,Z2406⟩,Z3619⟩,⟨⟨(R u68 Z371 68),(R (R Z4973 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1544,Z6871,Z1544,Z1544⟩,Z2623,Z3826⟩,⟨⟨(R u78 Z683 78),(R (R Z5101 u91 91) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1862 68),(R (R Z7361 u30 30) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2885 u64 64),(R Z4149 u106 106)⟩,⟨⟨(R u4 Z978 4),(R (R Z5508 u91 91) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2091 57),(R Z7681 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3352,(R Z4417 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4713,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1296,Z5817,Z1296,Z1296⟩,Z2459,Z3679⟩,⟨⟨Z456,(R (R (R Z5003 u15 15) u79 79) u107 107),Z456,Z456⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6991 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u53 Z2727 53),Z3873⟩,⟨⟨(R u78 Z700 78),(R (R Z5164 u107 107) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1946 u46 46),(R Z7464 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R u57 Z2929 57) u59 59),(R Z4187 u127 127)⟩,⟨⟨(R u53 Z1032 53),Z5568,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2194,(R (R Z7740 u30 30) u64 64),Z2194,Z2194⟩,Z3412,(R Z4498 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4572 u106 106) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5683 u102 102),Z1114,Z1114⟩,⟨(R Z2268 u60 60),(R Z7790 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3477⟩,⟨⟨Z225,(R (R Z4938 u15 15) u79 79),Z225,Z225⟩,⟨(R Z1366 u59 59),(R Z6253 u30 30),(R Z1366 u59 59),(R Z1366 u59 59)⟩,Z2495,Z3735⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5027 u15 15) u79 79) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7117 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2759 53),(R (R (R Z4076 u15 15) u79 79) u102 102)⟩,⟨⟨Z865,(R Z5378 u106 106),Z865,Z865⟩,⟨Z2025,(R Z7545 u64 64),Z2025,Z2025⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4625,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1163 87),Z5726,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2345 u125 125),(R Z7823 u46 46),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1481,(R (R Z6565 u30 30) u64 64),Z1481,Z1481⟩,Z2560,Z3783⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z5046 u15 15) u79 79) u127 127),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1828 4),(R Z7264 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2817 53),(R (R Z4115 u15 15) u79 79)⟩,⟨⟨Z915,(R (R Z5450 u91 91) u102 102),Z915,Z915⟩,⟨Z2056,(R Z7649 u30 30),Z2056,Z2056⟩,(R u124 Z3307 124),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4671 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1202 32),(R (R Z5778 u106 106) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2413,(R (R (R Z7851 u46 46) u64 64) u116 116),Z2413,Z2413⟩,Z3633⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4978 u15 15) u79 79) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1553,Z6902,Z1553,Z1553⟩,Z2672,Z3830⟩,⟨⟨(R u78 Z687 78),(R (R Z5128 u102 102) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u53 Z1885 53),(R (R Z7394 u46 46) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2906 u116 116),(R Z4156 u107 107)⟩,⟨⟨(R u4 Z986 4),(R (R Z5542 u106 106) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2102 57),(R (R Z7687 u64 64) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3359,(R (R Z4473 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4731 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1311 u30 30),Z5824,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R Z2475 u46 46) u64 64),Z3691⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5007 u15 15) u79 79) u115 115),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u1 Z1663 1),(R Z7023 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3877⟩,⟨⟨(R u78 Z704 78),Z5174,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1977,(R Z7478 u64 64),Z1977,Z1977⟩,(R u57 Z2954 57),(R Z4266 u102 102)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5580 u115 115) u127 127),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2202,(R (R Z7755 u30 30) u46 46),Z2202,Z2202⟩,Z3418,(R (R Z4509 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4585 u106 106) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R Z5689 u102 102),Z1119,Z1119⟩,⟨Z2295,(R (R Z7796 u64 64) u116 116),Z2295,Z2295⟩,Z3495⟩,⟨⟨(R Z250 u14 14),(R (R Z4944 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1396,(R Z6453 u30 30),Z1396,Z1396⟩,Z2499,Z3741⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5031 u15 15) u79 79) u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,(R Z7167 u46 46),Z1787,Z1787⟩,(R u53 Z2763 53),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨Z885,Z5391,Z885,Z885⟩,⟨Z2029,(R Z7577 u64 64),Z2029,Z2029⟩,(R (R Z3205 u122 122) u125 125),(R Z4328 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4632 u115 115),Z88,Z88⟩,⟨(R u87 Z1172 87),(R Z5742 u127 127),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u78 Z2378 78),(R (R Z7829 u46 46) u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3591⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6730 u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2582,Z3793⟩,⟨⟨(R u78 Z631 78),(R (R Z5052 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1836 4),(R Z7277 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u87 Z2836 87) 117),Z4126⟩,⟨⟨(R Z940 u23 23),(R (R Z5465 u91 91) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2077 u102 102),(R Z7663 u46 46),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3319,Z4392⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4678,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),(R Z5789 u107 107),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2429,Z3641⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z6931 u64 64),Z1566,Z1566⟩,(R Z2690 u60 60),Z3837⟩,⟨⟨(R u78 Z691 78),(R Z5134 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u117 Z1913 117),(R Z7434 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2910 u116 116),Z4165⟩,⟨⟨(R u68 Z999 68),(R (R Z5550 u106 106) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2151,(R (R Z7696 u30 30) u64 64),Z2151,Z2151⟩,Z3376,(R Z4487 u102 102)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4907 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1335 u89 89),Z5839,(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2482,Z3710⟩,⟨⟨(R Z515 u15 15),(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1712,(R Z7030 u64 64),Z1712,Z1712⟩,(R u117 Z2740 117),Z3881⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5323 u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1986,(R Z7487 u64 64),Z1986,Z1986⟩,(R u124 (R u123 Z3085 123) 124),(R Z4280 u107 107)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z5657 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2213 u59 59),(R Z7760 u30 30),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3425,(R Z4517 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4592 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R (R Z5701 u102 102) u115 115) u127 127),Z1125,Z1125⟩,⟨(R Z2319 u46 46),(R Z7806 u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3524⟩,⟨⟨Z281,(R (R Z4950 u15 15) u79 79),Z281,Z281⟩,⟨(R u124 Z1435 124),(R Z6533 u30 30),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2503,Z3759⟩,⟨⟨(R u68 Z586 68),(R (R Z5036 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1813 u107 107),(R Z7198 u46 46),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u117 Z2784 117),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨Z895,Z5404,Z895,Z895⟩,⟨Z2038,(R Z7617 u64 64),Z2038,Z2038⟩,(R (R Z3209 u122 122) u125 125),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4644,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5752 u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2401,(R Z7837 u46 46),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u78 Z1534 78),(R (R Z6844 u30 30) u46 46),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z3801⟩,⟨⟨(R u78 Z679 78),Z5080,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1851 68),(R (R Z7288 u46 46) u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,Z4136⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5481 u91 91),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z2081,(R Z7672 u64 64),Z2081,Z2081⟩,Z3337,Z4405⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4702 u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1245 57),(R Z5796 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2451 u79 79) u127 127),Z3671⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1614 32),(R Z6970 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2722 53),Z3854⟩,⟨⟨(R u78 Z696 78),(R Z5153 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1931,(R (R Z7449 u30 30) u46 46),Z1931,Z1931⟩,(R u57 Z2918 57),Z4174⟩,⟨⟨(R u68 Z1010 68),Z5559,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2159 u46 46),(R Z7735 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3384,(R Z4491 u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4912 u15 15) u79 79) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5856 u115 115) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2487,Z3719⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1726,(R (R Z7036 u64 64) u116 116),Z1726,Z1726⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨(R u1 Z814 1),(R Z5352 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2005,(R Z7508 u46 46),Z2005,Z2005⟩,(R u57 (R u53 Z3110 53) 57),Z4290⟩,⟨⟨(R Z1097 u30 30),(R (R Z5665 u102 102) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2244,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2244,Z2244⟩,Z3443,(R Z4536 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21712 ok21712)
