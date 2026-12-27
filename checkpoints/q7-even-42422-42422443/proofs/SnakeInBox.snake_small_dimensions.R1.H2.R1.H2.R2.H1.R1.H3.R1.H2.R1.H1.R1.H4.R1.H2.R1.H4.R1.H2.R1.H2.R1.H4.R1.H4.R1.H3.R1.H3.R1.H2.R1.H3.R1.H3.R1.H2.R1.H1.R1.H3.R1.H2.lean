import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 9298167915131978907694) (lf 3288670247) (lf 3288670247)) (node (lf 12175256455500754599946) (lf 1022421578413490188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 8117504219226196017166) (lf 16175177901) (lf 16175177901))) (node (node (lf 1646761) (lf 16107233392) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 123157785346106) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 1022435873004388378) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 7674638250666331865110) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 1135033558256893959) (lf 12013723795) (lf 12013723795)) (node (lf 12013854871) (lf 126458467762266) (lf 12013854871) (lf 12013854871)) (node (lf 104576584816600607743361050) (lf 1022435875420307518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 9298140892434703007788) (lf 14832279693) (lf 14832279693)) (node (lf 12416589985) (lf 9371954912317672259668) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 6051207674188580175886) (lf 843875) (lf 843875)) (node (lf 3227973) (lf 999920075904090168) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 11543814188) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 124804099702798) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 8117288049742616723476) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 131950455947342) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 8265105217603160948794) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419007622332438) (lf 1130524463487221792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 999907978994302998) (lf 2023655) (lf 2023655))) (node (node (lf 7822230218758660702340) (lf 7822230229749414133804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 131956831289446) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 1130524466708447312) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162391) (lf 7674674287159932289060) (lf 3162391) (lf 3162391))) (node (node (lf 4228046863) (lf 810743597149618222) (lf 4228046863) (lf 4228046863)) (node (lf 11953868501719538221060) (lf 1135024762163855446) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016421) (lf 6125039686479826386958) (lf 8121016421) (lf 8121016421)) (node (lf 3391829) (lf 999906882167013438) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1135006070466002996) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 1022418280415428628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974947) (lf 936830091722719252) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 117656804687958) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 1135009369001230394) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061472918) (lf 124805710315558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 999920073890824218) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 837764096744439852) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998013082) (lf 117655797940302) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144037465621479638) (lf 5903633720499123699724) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211559) (lf 855775192826740774) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 117659421818926) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1135026961187274842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605524254760) (lf 6494001589552452780046) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3539291) (lf 999920076843614278) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335897) (lf 1105998) (lf 335897) (lf 335897)) (node (lf 1062944631225090188) (lf 1135006070466183220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 1022424877619511318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056419) (lf 7969687076654419230742) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 1035951066443415557) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 14227898452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297449857048) (lf 124806918275128) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089213) (lf 999895885037305888) (lf 2089213) (lf 2089213))) (node (node (lf 6107389979) (lf 1135001672419491884) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1144046255204073550) (lf 1564859) (lf 1564859)) (node (lf 15101321433) (lf 855760899175579660) (lf 15101321433) (lf 15101321433)) (node (lf 3375413) (lf 999906881227489328) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 8043735274921919152174) (lf 1368103) (lf 1368103)) (node (lf 598085) (lf 9298240003512342544486) (lf 598085) (lf 598085)) (node (lf 2056431) (lf 7969822180245194080270) (lf 2056431) (lf 2056431)) (lf 3408241)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 9372026949020989390894) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 1022435872064864268) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 999920073085517838) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812045835) (lf 1106040) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 12483231802) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117540287063797563540) (lf 138003608715290) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 138554908508340) (lf 7674674279463350894614) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7748434236364146507923) (lf 1135039056553410672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 139652607492186) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 121510733439131) (lf 1022431477776384068) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 8117504229121800667168) (lf 3195149) (lf 3195149))) (node (node (lf 120957017735308) (lf 94566053871660) (lf 120957017735308) (lf 120957017735308)) (node (lf 104465954111648) (lf 1135023662652227668) (lf 104465954111648) (lf 104465954111648)) (node (lf 6778560549) (lf 7010438366023221690382) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 990896377800671292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 1080958477495304236) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 12080414772) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078722576) (lf 1022431474152505358) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722499121) (lf 7674584206371291693076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11610988683) (lf 963886877550231636) (lf 11610988683) (lf 11610988683)) (node (lf 11879702697) (lf 8855419042361449857082) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 1022413883442593828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 6493974574551758274586) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 8486313016404165951532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399027) (lf 16107110512) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305051) (lf 1130524467245318232) (lf 15101305051) (lf 15101305051)) (node (lf 3408159) (lf 990882084149493796) (lf 3408159) (lf 3408159))) (node (node (lf 1288063580033433614) (lf 9297969756748374245422) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 117111478853827) (lf 1008926170010091610) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584145481) (lf 7010483402019495477262) (lf 7584145481) (lf 7584145481)) (node (lf 3424599) (lf 999913479236878398) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 98964972798004) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 9298113875234985246772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 1022425976996937748) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 7674701299961603538964) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 117656804851798) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 14362001486) (lf 1532083) (lf 1532083)) (node (lf 48934106603593) (lf 1022435873809694758) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703836) (lf 7231862355198526914592) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805780631) (lf 117659287601196) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 119854821228622) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 6493974566855176880140) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7969930279830390702118) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 126455514972206) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8855473106447699329120) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 8117315068041846112270) (lf 909411) (lf 909411)) (node (lf 3440993) (lf 999920078051573848) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187975) (lf 14630469639) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 9298194940028278063156) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 1022438071759241238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 7010483406417541988374) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1135030259721961477) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 138552693194836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493385) (lf 1022435875017654328) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072817) (lf 999900283083882528) (lf 2072817) (lf 2072817))) (node (node (lf 14698111115) (lf 8855392013067104190508) (lf 14698111115) (lf 14698111115)) (node (lf 2089151) (lf 963886875201421396) (lf 2089151) (lf 2089151)) (node (lf 15101321377) (lf 999906878811570188) (lf 15101321377) (lf 15101321377)) (node (lf 3309881) (lf 8117540266714912718896) (lf 3309881) (lf 3309881))) (node (node (lf 88859811084653856798556166) (lf 9298113871936450363438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1144052852273938552) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 122055320633358) (lf 1859755) (lf 1859755)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 466985) (lf 102266661453876) (lf 466985) (lf 466985)) (node (lf 12322920481182758551566) (lf 1022398488803180558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 7674521155976508391444) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 16912539772) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1008908577555464250) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002018649834291348) (lf 1022418281220735008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 122055857504278) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 6862972516317008347180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989973884518550) (lf 15033368672) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 120410684874907) (lf 138003609059396) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 999920074293477408) (lf 3326221) (lf 3326221))) (node (node (lf 2214813711) (lf 9371981911925203976236) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 1080980466855444564) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 8117243010447808053262) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359055) (lf 972891874627551292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597603) (lf 94566053412871) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (node (lf 131956429430928) (lf 124809469083662) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194289) (lf 6789194534027151147028) (lf 16175194289) (lf 16175194289))) (node (node (lf 3154255887) (lf 1080980467727859796) (lf 3154255887) (lf 3154255887)) (node (lf 16174686381) (lf 8486511182484352008250) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 1022424878559035428) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 999887088541499418) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 9371756731943835041836) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 17046683768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 138003609256028) (lf 16980386013) (lf 16980386013)) (node (lf 3244321) (lf 8117423166527531106340) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455625232) (lf 7822257252446690033710) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 116561655931012) (lf 1035947767908565082) (lf 116561655931012) (lf 116561655931012)) (node (lf 8121098341) (lf 999887087736193038) (lf 8121098341) (lf 8121098341)) (node (lf 3277145) (lf 7674737355146901635140) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 12483338298) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9298140896832749518900) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 124809469132820) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 999907978860085268) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1080983766262743130) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 15435874382) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 124806381404208) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884832141374) (lf 6494001599448057430048) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416393365) (lf 131952938975276) (lf 12416393365) (lf 12416393365)) (node (lf 1423205656064114732) (lf 1135030259721961550) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332287299617) (lf 7010501415318493364236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 7674674293757002055728) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 139649654702126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 126451891093604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 7305703364793423233038) (lf 614443) (lf 614443)) (lf 3457381))) (node (node (node (lf 1187973) (lf 1089636) (lf 1187973) (lf 1187973)) (node (lf 91277957880799342247591950) (lf 9372026952319524274228) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 117112149942421) (lf 1022407285701640218) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 8117288050842128351254) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 131950321729636) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296204436) (lf 14362116182) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008925627905638552) (lf 124807857881148) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 990879885126238240) (lf 3293443) (lf 3293443))) (node (node (lf 10805797005) (lf 8265105209906579554348) (lf 10805797005) (lf 10805797005)) (node (lf 140200551866543) (lf 9371909876321398472788) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890896033) (lf 5903624714399380570126) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 936849882932019256) (lf 3506491) (lf 3506491))) (node (node (lf 11745435815) (lf 963865985822670894) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 999903580410855438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929029) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 8264979113515059462196) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412361) (lf 1022407284896333838) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 6789122476433113088020) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 119855827861582) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1135009369000886330) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1022425977802244128) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 8117423158830949711894) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 9371729710346070769708) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423310975000) (lf 16107044964) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9224362949183415074970) (lf 124809469542470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 7010555471708161441828) (lf 3227925) (lf 3227925))) (node (node (lf 4228128783) (lf 9372080991117006307372) (lf 4228128783) (lf 4228128783)) (node (lf 8338874188302428700867) (lf 1144030862041350228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 6789095451536813932558) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260753) (lf 122060286918716) (lf 3260753) (lf 3260753)))) (node (node (node (lf 303109) (lf 981880382318559239) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 98962758025268) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 1022405086275698708) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 7010591491709087449108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 783705509597364358) (lf 1135023663390621780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 102262635266106) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1022438072698765348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 122056125939738) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 7896044227642150830124) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 116556286296142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862871) (lf 639588116927201292) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227941) (lf 6789194543922755797030) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 837765196256067630) (lf 2617548835) (lf 2617548835)) (node (lf 47834057990211) (lf 1035947769116541018) (lf 47834057990211) (lf 47834057990211)) (node (lf 8120999977) (lf 7305649321597894688782) (lf 8120999977) (lf 8120999977)) (node (lf 3391835) (lf 999917877686108228) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335879) (lf 1008908577555300357) (lf 335879) (lf 335879)) (node (lf 792728653582860428) (lf 9371954894725486215220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 1022407285433204758) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 5903651740395191353366) (lf 2056439) (lf 2056439))) (node (node (lf 10805715087) (lf 1135026961925505114) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 17046683726) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 1022435874480783408) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783935) (lf 7010555469509138186272) (lf 17114783935) (lf 17114783935))) (node (node (lf 14564139161) (lf 981879282807193644) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 8053882958) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 999890386136907788) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 7674701315354766327856) (lf 3211569) (lf 3211569))) (node (node (lf 774711505958748292) (lf 1035923578652573742) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286983) (lf 1135039055815114852) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 999895883829346318) (lf 2056429) (lf 2056429)) (lf 3391851))) (node (node (node (lf 1384593) (lf 15436144742) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 12482887738) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771141) (lf 1022421579353014298) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566565) (lf 7674584207470803320854) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 8053882887) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 138552827412566) (lf 12819308695) (lf 12819308695)) (node (lf 1794139) (lf 15235530812) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8117423164328507850784) (lf 3547567) (lf 3547567))) (node (node (lf 14832328845) (lf 8265123224305089069100) (lf 14832328845) (lf 14832328845)) (node (lf 1564857) (lf 1008922871475208276) (lf 1564857) (lf 1564857)) (node (lf 15101272225) (lf 7969660050658608447502) (lf 15101272225) (lf 15101272225)) (node (lf 3309885) (lf 999903583229427768) (lf 3309885) (lf 3309885))) (node (node (lf 15503581351) (lf 8855419035764380090414) (lf 15503581351) (lf 15503581351)) (node (lf 5302214723) (lf 1022408384273760268) (lf 5302214723) (lf 5302214723)) (node (lf 7584194605) (lf 7969885230639977381902) (lf 7584194605) (lf 7584194605)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 1080959575597547566) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1022424876948422668) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 999913476015652878) (lf 16980484269) (lf 16980484269))) (node (node (lf 7379454317793767374980) (lf 983045) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 12483067962) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 1022438072027676698) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 999895884366217238) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161207443) (lf 1135033558995271782) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 131956025983066) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388194831515674) (lf 124809469476926) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 7969885240535582031904) (lf 3260681) (lf 3260681))) (node (node (lf 87971266199692) (lf 8855446056262632734764) (lf 87971266199692) (lf 87971266199692)) (node (lf 1515697) (lf 1035944469373681748) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 6493929531958414721038) (lf 1892579) (lf 1892579)) (node (lf 3260741) (lf 882809985133166652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 1008900880973791239) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192721) (lf 1022421578547707918) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 999887088138846228) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 9060679758) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914660876304) (lf 8855401027962940342330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 124809469231136) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 999913476552523798) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 7896017206044386557996) (lf 1237015) (lf 1237015)) (node (lf 1515689) (lf 15436021862) (lf 1515689) (lf 1515689)) (node (lf 68725718605909) (lf 124809469624400) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211543) (lf 8117396144929766834212) (lf 3211543) (lf 3211543))) (node (node (lf 1288063580436119574) (lf 8486313017503677579310) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 11953940559313576148996) (lf 8855473100950141190230) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040457) (lf 6493974567954688507918) (lf 6913040457) (lf 6913040457)) (node (lf 3424597) (lf 999907981678657598) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 12080021511) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 8265096207105371308084) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 124804502355988) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 990873288056471572) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 1035945571099918422) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1144016568390189114) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 6125057710773940551712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972959257) (lf 9371783753541599313964) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 1135024762163740750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940122) (lf 7010438364923710062604) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227943) (lf 8117423167627042734118) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 119858445107246) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1035951066443448416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 747675607495917582) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 8117540284307098763344) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598041) (lf 14228168788) (lf 598041) (lf 598041)) (node (lf 1062946280693858444) (lf 1144013269855141940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632852) (lf 1022425977131155478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056403) (lf 999883789738131478) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 1035951066443415559) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 126458065109076) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 1022424879901212728) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114734817) (lf 828750296393383968) (lf 17114734817) (lf 17114734817))) (node (node (lf 12550627475) (lf 7896161321232462676012) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 138546787582030) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 936825693676208140) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 7969930285327948841008) (lf 3424565) (lf 3424565))) (node (node (lf 56628003282983) (lf 8265096203806836424750) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 1135033558257041510) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 999900281875922958) (lf 1958091) (lf 1958091)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 335909) (lf 1135002771931463726) (lf 335909) (lf 335909)) (node (lf 44535523106831) (lf 1022438071088152588) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 5903633724897170210836) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 16912449541) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 1022407286104293408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 138547525812344) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 15033204832) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733373595) (lf 1022435875822960708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 999913477223612448) (lf 3244301) (lf 3244301))) (node (node (lf 120956615032972) (lf 8855473077860397006892) (lf 120956615032972) (lf 120956615032972)) (node (lf 4765294659) (lf 8855473099850629562452) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 122058541875260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 1080958476085460999) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 126455917625396) (lf 11611234467) (lf 11611234467)) (node (lf 131956429430984) (lf 1022435872199081998) (lf 131956429430984) (lf 131956429430984)) (node (lf 7583965233) (lf 8117306064141126238228) (lf 7583965233) (lf 7583965233))) (node (node (lf 11611021453) (lf 981901276059746388) (lf 11611021453) (lf 11611021453)) (node (lf 16174686383) (lf 981886981401952314) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 6789122479731647971354) (lf 1040507) (lf 1040507))) (node (node (lf 14429659287) (lf 8855247897879028072492) (lf 14429659287) (lf 14429659287)) (node (lf 34638710399003) (lf 138554572243056) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853205) (lf 124809469689944) (lf 14832853205) (lf 14832853205)) (node (lf 3490079) (lf 122056797028388) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 9371756733043346669614) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 1008926171352268890) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584145449) (lf 7674566188674247294990) (lf 7584145449) (lf 7584145449)) (node (lf 3490135) (lf 8117540274411494113342) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 8265105214304626065460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 1022431474555158548) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1135024762902249558) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 14630469710) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1022438072832983078) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 7674584212968361459744) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 119858310889516) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 123152013983822) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800657) (lf 7231844329804901122060) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522861) (lf 999913477626265638) (lf 3522861) (lf 3522861))) (node (node (lf 29140078370853) (lf 131953073193006) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 1144037459111116896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 999890386271125518) (lf 909387) (lf 909387)) (lf 3473761))) (node (node (node (lf 1253511) (lf 14630838362) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9371981916323250487348) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237843) (lf 124809469149206) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 7231844335302459260950) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1135030260460388448) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 139652204838996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622493337) (lf 1022438074040942648) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072801) (lf 855771894291857440) (lf 2072801) (lf 2072801))) (node (node (lf 14698373275) (lf 954857687056285740) (lf 14698373275) (lf 14698373275)) (node (lf 17114325167) (lf 8486466160781729382484) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 999917873928011788) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 999917876343930928) (lf 3359035) (lf 3359035))) (node (node (lf 10847144904496058220550) (lf 9371900848231422787630) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 124805308178464) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 7674701296663068655630) (lf 2056395) (lf 2056395)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 837768491972378676) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758518798) (lf 1022399588314824718) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449927727) (lf 999881590580625428) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 17046741118) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 102261292908602) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 124805307662368) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7231979443291280621590) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645284720644) (lf 95669054717996) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1022431477910601798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7010510435711887654948) (lf 3244303) (lf 3244303))) (node (node (lf 4228128795) (lf 9298239971626505338924) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 9298239993616737894484) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 999881590177972238) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457359) (lf 990906273405468732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (node (lf 1080987069898621072) (lf 138003608616974) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177937) (lf 792714902304587796) (lf 16175177937) (lf 16175177937))) (node (node (lf 3154239499) (lf 1080980466318344199) (lf 3154239499) (lf 3154239499)) (node (lf 16174686377) (lf 8855446063959214129210) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 1022425978070679588) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 7674638252865355120666) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 102266124582956) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 5903597691702104670220) (lf 16980353237) (lf 16980353237)) (node (lf 3277089) (lf 999903581887250468) (lf 3277089) (lf 3277089))) (node (node (lf 1319065) (lf 8264979110216524578862) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1080983764853358682) (lf 1630279) (lf 1630279)) (node (lf 7584129097) (lf 6493992582353198022670) (lf 7584129097) (lf 7584129097)) (node (lf 3293529) (lf 999907982081310788) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1008905279289163828) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 138003608666132) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 999913476418306068) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 119854821228549) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 16107044942) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1022424879364341808) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884832075838) (lf 7010510433512864399392) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563877013) (lf 11543707692) (lf 14563877013) (lf 14563877013)) (node (lf 1423205656064065580) (lf 1144037459110920270) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585320401323098192) (lf 7231862344203410636812) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506479) (lf 855780690384879664) (lf 3506479) (lf 3506479))) (node (node (lf 95119098552483) (lf 954858784151945262) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1135033558256894052) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 7674638246268285353998) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457383))) (node (node (node (lf 1384581) (lf 819207) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1135006070466347060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237829) (lf 1022408385213284378) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121131109) (lf 999887088273063958) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422740499) (lf 131948912345095) (lf 3422740499) (lf 3422740499)) (node (lf 12416606375) (lf 126458199326806) (lf 12416606375) (lf 12416606375)) (node (lf 977398781112287384) (lf 124808529051708) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326211) (lf 122056528592928) (lf 3326211) (lf 3326211))) (node (node (lf 14832378011) (lf 963864884968865836) (lf 14832378011) (lf 14832378011)) (node (lf 17114325167) (lf 8265123246295321624660) (lf 17114325167) (lf 17114325167)) (node (lf 15101304993) (lf 6124985643284297842702) (lf 15101304993) (lf 15101304993)) (node (lf 3522875) (lf 990893079265771576) (lf 3522875) (lf 3522875))) (node (node (lf 15503532199) (lf 8265123225404600696878) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 1022401787203895308) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 119855827861509) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 8855274923874838855732) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 1022408384407977998) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7231844334202947633172) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 123154362794062) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 8265096210403906191418) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617969311018801217558) (lf 1022431475360464928) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 17114783959) (lf 999903580947726358) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147957909) (lf 6862999537914772619308) (lf 12147957909) (lf 12147957909)) (node (lf 1405189058262794264) (lf 983140) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956382669815962) (lf 138003609075782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 999895885305741348) (lf 3277077) (lf 3277077))) (node (node (lf 1812127759) (lf 6862999539014284247086) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 7010456380421731205134) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 122060555386940) (lf 3342673) (lf 3342673)))) (node (node (node (lf 565253) (lf 1008901983103090734) (lf 565253) (lf 565253)) (node (lf 6862972516324592599178) (lf 1035926877187457076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 1022407285298987028) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 7674674278363839266836) (lf 974965) (lf 974965))) (node (node (lf 79174434898054) (lf 1144030862645379156) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959857203) (lf 1135009369001066554) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 124809469263908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 7969849208440028119066) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797333) (lf 8043618180232095678508) (lf 2214797333) (lf 2214797333)) (node (lf 102816351084699) (lf 1135023662652096590) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612375) (lf 7674485122781442850828) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 792724797909237798) (lf 3260709) (lf 3260709))) (node (node (lf 3422871587) (lf 9297996778346138517550) (lf 3422871587) (lf 3422871587)) (node (lf 56630151012419) (lf 9298194960918998990938) (lf 56630151012419) (lf 56630151012419)) (node (lf 8121098313) (lf 7674584203072756809742) (lf 8121098313) (lf 8121098313)) (node (lf 3440987) (lf 999920076709396548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 204817) (lf 102263507681338) (lf 204817) (lf 204817)) (node (lf 1062946280693907620) (lf 1035926877187637300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1022413882503069718) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 6493947550754970746902) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 1144034161180262490) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 117661971955796) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 1022438073504071728) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114718431) (lf 7674638256163890004000) (lf 17114718431) (lf 17114718431))) (node (node (lf 7969822190145161576596) (lf 1008900880974069804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 138546787418190) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 7010555458514021908492) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 7969849220534656024624) (lf 3244337) (lf 3244337))) (node (node (lf 810740302977712260) (lf 1080959575597367342) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 598087) (lf 1144046255204073572) (lf 598087) (lf 598087)) (node (lf 1941707) (lf 7010591488410552565774) (lf 1941707) (lf 1941707)) (lf 3457387))) (node (node (node (lf 1646737) (lf 16107044869) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 116560715481146) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311307415701) (lf 1022424877887946778) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 999889287296352278) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 1080990363466727526) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 139652339056726) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388745191374922) (lf 16846143548) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3383707) (lf 999903581618815008) (lf 3383707) (lf 3383707))) (node (node (lf 10805747853) (lf 981879283478380588) (lf 10805747853) (lf 10805747853)) (node (lf 12819243169) (lf 8486511196778003169364) (lf 12819243169) (lf 12819243169)) (node (lf 15101206689) (lf 999880490666328078) (lf 15101206689) (lf 15101206689)) (node (lf 3162431) (lf 8117504242315940200504) (lf 3162431) (lf 3162431))) (node (node (lf 8486285992611741450374) (lf 981880384332185646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 1022413881831981068) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 8117459183229922230286) (lf 8389501029) (lf 8389501029)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 335911) (lf 8855473078959908634670) (lf 335911) (lf 335911)) (node (lf 14698504331) (lf 1022425976460066828) (lf 14698504331) (lf 14698504331)) (node (lf 138554573168812) (lf 8117540248023215046670) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1138699) (lf 1089656) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 126456320278586) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704470204565) (lf 1130524463084568602) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 828744798835245078) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013756563) (lf 1135039055815114757) (lf 12013756563) (lf 12013756563)) (node (lf 16577454247) (lf 14630715482) (lf 16577454247) (lf 16577454247)) (node (lf 122610379350227) (lf 138003609010238) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 999907979665391648) (lf 3293449) (lf 3293449))) (node (node (lf 990879889287708812) (lf 9298167914032467279916) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1515681) (lf 1080980466318475348) (lf 1515681) (lf 1515681)) (node (lf 1859779) (lf 6789077437138304417806) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 936853181466918972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 94566926286892) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 119858847760436) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632502259728) (lf 1022424877082640398) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383))) (node (node (lf 1206988890464952324) (lf 138546787237895) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879702701) (lf 8265123232001670463546) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 138003608764448) (lf 119311441748119) (lf 119311441748119)) (node (lf 8120901689) (lf 999917874599100438) (lf 8120901689) (lf 8120901689))) (node (node (lf 5838675991) (lf 8043591158634331406380) (lf 5838675991) (lf 5838675991)) (node (lf 1515673) (lf 138553901154406) (lf 1515673) (lf 1515673)) (node (lf 68725987057749) (lf 138003609157712) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227927) (lf 855774093315112996) (lf 3227927) (lf 3227927))) (node (node (lf 1288063580436119566) (lf 8855247898978539700270) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 97926681115941660810297348) (lf 9298239994716249522262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040425) (lf 6789122473134578204686) (lf 6913040425) (lf 6913040425)) (node (lf 3490133) (lf 7969930293024530235454) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 954862086109429812) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 954862083760619572) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 1022421578950361108) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 122055723286548) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 1080981565829988359) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9372080998813587701818) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 6493992592248802672672) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5973155865) (lf 11543363628) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 119853479051342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010940118) (lf 999881590043754508) (lf 139653010940118) (lf 139653010940118)) (node (lf 3309863) (lf 999906880556400678) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 123156980039726) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 1080987063388242016) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 7305658328797149446158) (lf 893003) (lf 893003)) (node (lf 3375457) (lf 999917878491414608) (lf 3375457) (lf 3375457)))) (node (node (node (lf 598057) (lf 14228185172) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 1022431474689376278) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 6493974572352735019030) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 1022425979412856888) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089201) (lf 7674674284960909033504) (lf 2089201) (lf 2089201))) (node (node (lf 14698111123) (lf 8043735273822407524396) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 8043744303011894837332) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 122055186415628) (lf 15101321425) (lf 15101321425)) (node (lf 3227961) (lf 8117504237917893689392) (lf 3227961) (lf 3227961))) (node (node (lf 56628003266595) (lf 8855392014166615818286) (lf 56628003266595) (lf 56628003266595)) (node (lf 663625) (lf 9372081023002843512934) (lf 663625) (lf 663625)) (node (lf 1958059) (lf 855761998687207438) (lf 1958059) (lf 1958059)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 1144009971320422446) (lf 3825606697) (lf 3825606697)) (node (lf 43435743043599) (lf 124809469067276) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 6789077440436839301140) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 16912523388) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 139650460008506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 1022408385615937568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 999900282412793878) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836929063844724740) (lf 1144052852877934716) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675349635222) (lf 126458870415456) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066907) (lf 1022438074846249028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8117540257918819696672) (lf 3260685) (lf 3260685))) (node (node (lf 120957017686156) (lf 1035922480349102124) (lf 120957017686156) (lf 120957017686156)) (node (lf 5033730115) (lf 1035944470581657684) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7674521152677973508110) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 936856480001851452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 94566053412869) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 131953475846196) (lf 12550774955) (lf 12550774955)) (node (lf 123159329702032) (lf 1022438071222370318) (lf 123159329702032) (lf 123159329702032)) (node (lf 13577312605488510795824) (lf 6494001592850987663380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 1035944471588290644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686313) (lf 9298140900131284402234) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 124805576097828) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 14429642899) (lf 810742498980167724) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 139654083887216) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 138003609223256) (lf 16980353243) (lf 16980353243)) (node (lf 3178785) (lf 7674701308757696561188) (lf 3178785) (lf 3178785))) (node (node (lf 6509830169) (lf 102266258800686) (lf 6509830169) (lf 6509830169)) (node (lf 954873085387358340) (lf 9298167939321234718810) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121016393) (lf 7969714093854136991758) (lf 8121016393) (lf 8121016393)) (node (lf 3211609) (lf 999917877283455038) (lf 3211609) (lf 3211609)))) (node (node (node (lf 581639) (lf 1080962874132037639) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8265123228703135580212) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1022435872601735188) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8117423157731438084116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 1008926172358901850) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 15033172046) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 138003608813606) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884832141422) (lf 8117306070738196004896) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877015) (lf 123156845821996) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 1035951066443415630) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 7674566187574735667212) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359023) (lf 999917875672842278) (lf 3359023) (lf 3359023))) (node (node (lf 55528894341157) (lf 11677925422) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 9372081019704308629600) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 792711603769704462) (lf 909355) (lf 909355)) (lf 3490145))) (node (node (node (lf 1384583) (lf 15033491552) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 1080962874669400116) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530437) (lf 138003608682518) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 7674566193072293806102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 126452763508836) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 119861129461846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638600) (lf 138003608961080) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1974497) (lf 936836688792485920) (lf 1974497) (lf 1974497))) (node (node (lf 981886983751221386) (lf 9298113870836938735660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 8855401042256591503444) (lf 12819325103) (lf 12819325103)) (node (lf 15101305049) (lf 999920072951300108) (lf 15101305049) (lf 15101305049)) (node (lf 3391803) (lf 999920075367219248) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794660253702) (lf 8043744282121173909550) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 7969849201842958352398) (lf 2056363) (lf 2056363)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 7822257255745224917044) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 1022401787338113038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 7674539170375017906196) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 17046683655) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 1080966172667134010) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022421579755667488) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 7674701301061115166742) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 8855220876281263800364) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 1022435875957178438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 6789194542823244169252) (lf 3178773) (lf 3178773))) (node (node (lf 2214780943) (lf 9372026947921477763116) (lf 2214780943) (lf 2214780943)) (node (lf 13624729795) (lf 9372026969911710318676) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 5903651735997144842254) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490127) (lf 122059749982268) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 11678048302) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 981883680853704756) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898621072) (lf 1022399588717477908) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177905) (lf 7010555462912068419604) (lf 16175177905) (lf 16175177905))) (node (node (lf 5301985295) (lf 116557159006292) (lf 5301985295) (lf 5301985295)) (node (lf 16174686353) (lf 9298167921729048674362) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 1022431475628900388) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 999895884634652698) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 837764093925867564) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 963886874261880910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520916) (lf 6051171644292049518604) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178789) (lf 7674728330355460833316) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 837765194913890350) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 119854821310554) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584129065) (lf 738668408241160206) (lf 7584129065) (lf 7584129065)) (node (lf 3342681) (lf 7969930296323065118788) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 8855446060660679245876) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1022401787874983958) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 999917874464882708) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 119854821228551) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579221) (lf 983118) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 1022425978875985968) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 7674593220167616217120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 138550008840236) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 126450683117646) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098144) (lf 7674584201973245181964) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522863) (lf 936845484885508144) (lf 3522863) (lf 3522863))) (node (node (lf 99517413499043) (lf 1008901980485697582) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1144040757645852772) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 7969786151448175050766) (lf 1958125) (lf 1958125)) (lf 3211625))) (node (node (node (lf 1646725) (lf 1106020) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1144013269855305780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007239381) (lf 1022418280818081818) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121131093) (lf 6789140491931134230550) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570256915) (lf 131950455947364) (lf 5570256915) (lf 5570256915)) (node (lf 12416606359) (lf 131955757547606) (lf 12416606359) (lf 12416606359)) (node (lf 1008925627905540248) (lf 124809065988156) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 7674701306558673305632) (lf 3416479) (lf 3416479))) (node (node (lf 10403094669) (lf 963864886311043116) (lf 10403094669) (lf 10403094669)) (node (lf 12819308721) (lf 8855419056655101018196) (lf 12819308721) (lf 12819308721)) (node (lf 15101272273) (lf 6493920524759159963662) (lf 15101272273) (lf 15101272273)) (node (lf 3244349) (lf 122058139205688) (lf 3244349) (lf 3244349))) (node (node (lf 11745419427) (lf 981880382990008366) (lf 11745419427) (lf 11745419427)) (node (lf 972891882211819716) (lf 1022405085738827788) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584194661) (lf 7674728318260832927758) (lf 7584194661) (lf 7584194661)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 810742494416699399) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 9371783757939645825076) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412305) (lf 1022413881966198798) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 7674566191972782178324) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 9060515918) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 8855392020763685584954) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 1022435873407041568) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089207) (lf 999906879482658838) (lf 2089207) (lf 2089207))) (node (node (lf 14295441557) (lf 98967589650476) (lf 14295441557) (lf 14295441557)) (node (lf 11511308765289616048152) (lf 16912449636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 1022435876628267088) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 828752495416639524) (lf 3293461) (lf 3293461))) (node (node (lf 4228079639) (lf 98967723868206) (lf 4228079639) (lf 4228079639)) (node (lf 55531042021443) (lf 9298167937122211463254) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 999883789201260558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342675) (lf 7969876249829001691198) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155205) (lf 1135002771930857479) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1080962874132250676) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1022408384810631188) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8117396136133673811988) (lf 958547) (lf 958547))) (node (node (lf 95667176464518) (lf 981902375571374166) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959840803) (lf 9298239979323086733370) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571222) (lf 1022413883576811558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 999903581216161818) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3825410069) (lf 8264979109117012951084) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 117654455763022) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144037465621479638) (lf 5903624713299868942348) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309861) (lf 8117360117232259432486) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 11677581358) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 9298239996915272777818) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098281) (lf 8117306060842591354894) (lf 8121098281) (lf 8121098281)) (node (lf 3473755) (lf 7969930297422576746566) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335889) (lf 1080966174076698682) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 1080962874132430900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995510293) (lf 1022418280549646358) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 6789095455934860443670) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 123152013983749) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 119860995244116) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 124809469362224) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114587327) (lf 7969786161343779700768) (lf 17114587327) (lf 17114587327))) (node (node (lf 1269787) (lf 94564711514156) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1135033558256894030) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 7674638245168773726220) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 8117423173124600873008) (lf 3260721) (lf 3260721))) (node (node (lf 810742502000967812) (lf 95665565319214) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416069) (lf 138546787582052) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 7305739393590442262542) (lf 1941675) (lf 1941675)) (lf 3539307))) (node (node (node (lf 1384601) (lf 16107217008) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 117660227125306) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771093) (lf 1022425977399590938) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 999890386807996438) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 126452763656294) (lf 14161191059) (lf 14161191059)) (node (lf 16577405079) (lf 123159932829786) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388745191374874) (lf 1022424880303865918) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 14832378005) (lf 8855419034664868462636) (lf 14832378005) (lf 14832378005)) (node (lf 1564849) (lf 8855446078252865290324) (lf 1564849) (lf 1564849)) (node (lf 8302034753247350751392) (lf 5682272792713718054926) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3350935) (lf 999913478834225208) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 9298140893534214635566) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 1022418279878557708) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 999907978457432078) (lf 7315693613) (lf 7315693613)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 9298239972726016966702) (lf 3288670245) (lf 3288670245)) (node (lf 119860392116362) (lf 1022431474018287628) (lf 119860392116362) (lf 119860392116362)) (node (lf 1957999) (lf 999917874062229518) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 983047) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 131953878499386) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 124809469181978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 7010591492808599076886) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161240211) (lf 1135039056419192944) (lf 14161240211) (lf 14161240211)) (node (lf 855785096216887446) (lf 138553095848026) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610379350171) (lf 1022425980218163268) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7969930276531855818784) (lf 3326217) (lf 3326217))) (node (node (lf 120957017735316) (lf 9371954890327439704108) (lf 120957017735316) (lf 120957017735316)) (node (lf 1450145) (lf 116556286427220) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 675618013457858574) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 972881979022753852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 1035922479140667399) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 123157382692916) (lf 3959808043) (lf 3959808043)) (node (lf 12396716465226540187664) (lf 1022425976594284558) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 7010501419716539875348) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 138547525812302) (lf 9731940491) (lf 9731940491)) (node (lf 132503030849709) (lf 981886980059775034) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 1022408385884373028) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 999920073622388758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838659603) (lf 8264952087519248678956) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1022438076188426328) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326231) (lf 936838887815741476) (lf 3326231) (lf 3326231))) (node (node (lf 1288063580436086798) (lf 810743598491795502) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 11953940565910847266820) (lf 1144031961552978006) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8121098343) (lf 720654009731645454) (lf 8121098343) (lf 8121098343)) (node (lf 3408215) (lf 8117504245614475083838) (lf 3408215) (lf 3408215)))) (node (node (node (lf 122887) (lf 963869285364187188) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 8855392017465150701620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916739) (lf 1022424877485293588) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 7231979442191768993812) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 117656670634070) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 14227767374) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1022431475763118118) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 6789140497428692369440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893333) (lf 116559775957036) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1035947767908483150) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 6051252709085342334988) (lf 139652943790294) (lf 139652943790294)) (node (lf 3440941) (lf 999907980068044838) (lf 3440941) (lf 3440941))) (node (node (lf 8338730055520019054755) (lf 11677761582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1144037459110953056) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 7969741115451901263886) (lf 892971) (lf 892971)) (node (lf 3408225) (lf 999920077514702928) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605869320014184452) (lf 14362402902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1035926878395613236) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726246480931749908) (lf 1022435872735952918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 6789122477532624715798) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 1080987063388209159) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 828761849185206420) (lf 14228062292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441764505) (lf 1022431476971077688) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089185) (lf 7969822190140798730272) (lf 2089185) (lf 2089185))) (node (node (lf 12550627467) (lf 8265096202707324796972) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8265105231896812109908) (lf 1564847) (lf 1564847)) (node (lf 123710025113761) (lf 999903580276637708) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277113) (lf 999913478297354288) (lf 3277113) (lf 3277113))) (node (node (lf 10846892702916925472774) (lf 954858786567913518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 729161) (lf 1135039055815180400) (lf 729161) (lf 729161)) (node (lf 1859787) (lf 972855590743670798) (lf 1859787) (lf 1859787)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 401449) (lf 9372080992216517935150) (lf 401449) (lf 401449)) (node (lf 12322920481182758551622) (lf 138003608600588) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 7010438369321756573716) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 16912449543) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 981886979388588090) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002017000365523092) (lf 1022413883174158368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 936831191234347030) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 6641611587432091074604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974287171734) (lf 131956428636256) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245001371) (lf 124809469526084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 999917875270189088) (lf 3293453) (lf 3293453))) (node (node (lf 2214813719) (lf 9298194935630231552044) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 9298194957620464107604) (lf 13356277955) (lf 13356277955)) (node (lf 6912794663) (lf 7969669057857863204878) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 122058944577596) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 94566926450732) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 12080578612) (lf 11611234443) (lf 11611234443)) (node (lf 131955422724240) (lf 122055320952846) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175194321) (lf 7010510426915794632724) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 1080980466318344197) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 1008908577824047162) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1022421580024102948) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 7969714100451206758426) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 9297969755648862617644) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064487963) (lf 16912449656) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305045) (lf 124809469722716) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7969849213937586257956) (lf 3211553) (lf 3211553))) (node (node (lf 6509830161) (lf 837765193437495342) (lf 6509830161) (lf 6509830161)) (node (lf 116561454579844) (lf 9371954915616207143002) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121016361) (lf 8117288046444081840142) (lf 8121016361) (lf 8121016361)) (node (lf 3227993) (lf 999920076306743358) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1171591) (lf 98964972961844) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1022438071625023508) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 999903580813508628) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 819278) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1022418282294476848) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 999889287967440928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 11543543852) (lf 10805780629) (lf 10805780629)) (node (lf 1423171021246464044) (lf 1080987063388209230) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555735073) (lf 999887087601975308) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408175) (lf 828759092486406192) (lf 3408175) (lf 3408175))) (node (node (lf 88253503491431971867082756) (lf 138550143057966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1080990361923141732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 7010555459613533536270) (lf 811083) (lf 811083)) (lf 3514795))) (node (node (node (lf 1646727) (lf 819205) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 9298239976024551850036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 1022405086678351898) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 7969714098252183502870) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 126452897726564) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 123159664394326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8265118743802991411352) (lf 124807723647036) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 139654890127584) (lf 972865486348320800) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10805797013) (lf 9371900847131911159852) (lf 10805797013) (lf 10805797013)) (node (lf 17114325179) (lf 9298122900026426048596) (lf 17114325179) (lf 17114325179)) (node (lf 15101305041) (lf 5534689832924518449166) (lf 15101305041) (lf 15101305041)) (node (lf 3473723) (lf 855785088431390776) (lf 3473723) (lf 3473723))) (node (node (lf 11342766243) (lf 8855401021365870575662) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 8117423154432903200782) (lf 1663147) (lf 1663147)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 8043618184630142189620) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1022405085873045518) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 6493974571253223391252) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 17046757502) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 102262635085882) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 1022424878290599968) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 7969849206241004863510) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 783720901215895596) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119897) (lf 15435874404) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 1022438074980466758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 792723698397610020) (lf 3195157) (lf 3195157))) (node (node (lf 4228128791) (lf 1135001672419835948) (lf 4228128791) (lf 4228128791)) (node (lf 14161600707) (lf 1135023662652391508) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 6493947546356924235790) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 990910671452045372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 172037) (lf 95666571952174) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 1008905279020580916) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 1022401787740766228) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 7674638249566820237332) (lf 16174948529) (lf 16174948529))) (node (node (lf 81605370723237347941498886) (lf 116557293224020) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8855234388183685070992) (lf 9371954898024021098554) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 1022435873675477028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 7674674281662374150170) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 7822257251347178405932) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1080980466318344270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195735) (lf 6493893502061884063756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 999917875538624548) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 8855274920576303972398) (lf 1843361) (lf 1843361)) (node (lf 56630687899719) (lf 8855473103149164445786) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 7010501416418004992014) (lf 8121000009) (lf 8121000009)) (node (lf 3359067) (lf 999913479639531588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 139271) (lf 102263641718842) (lf 139271) (lf 139271)) (node (lf 130303739076749) (lf 9298167918430513791028) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076869) (lf 1022405086409916438) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 999920073488171028) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 119855828107354) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 16912449614) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332377) (lf 1022431476434206768) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783967) (lf 7969741125347505913888) (lf 17114783967) (lf 17114783967))) (node (node (lf 14563942553) (lf 139649520484396) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 131948912345166) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401323032608) (lf 999889286625263628) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178801) (lf 122057602334768) (lf 3178801) (lf 3178801))) (node (node (lf 6641602578041397330052) (lf 95664223141934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 131949449314404) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 8117360104038119899150) (lf 1941731) (lf 1941731)) (lf 3309929))) (node (node (node (lf 1253521) (lf 15436128358) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 9372080995515052818484) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237781) (lf 124804905009178) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121131061) (lf 738672806287671318) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 8926462052) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 14362280022) (lf 12819308711) (lf 12819308711)) (node (lf 1008925627771322520) (lf 124809334456380) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3514795) (lf 7969849211738563002400) (lf 3514795) (lf 3514795))) (node (node (lf 14832328853) (lf 9298122878036193493036) (lf 14832328853) (lf 14832328853)) (node (lf 12819308705) (lf 981901275053113428) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 7010429358823966933006) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277117) (lf 7969849224932702535736) (lf 3277117) (lf 3277117))) (node (node (lf 15503515811) (lf 8486484154289517969454) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1022407284762116108) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 999906878945787918) (lf 8389533805) (lf 8389533805)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 837764092583575559) (lf 1138823) (lf 1138823)) (node (lf 828759099802173604) (lf 12080234548) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 62127843434513) (lf 1022418280012775438) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 7969714097152671875092) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 126452897726542) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 954865383637680186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511405016791359471638) (lf 1022438072430329888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 7674737329858134196246) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295670933) (lf 810742496161595436) (lf 14295670933) (lf 14295670933)) (node (lf 1515701) (lf 17046683748) (lf 1515701) (lf 1515701)) (node (lf 53332555817045) (lf 1022438075651555408) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326229) (lf 7010591500505180471332) (lf 3326229) (lf 3326229))) (node (node (lf 4228079631) (lf 8043591159733843034158) (lf 4228079631) (lf 4228079631)) (node (lf 55531042054213) (lf 1080981565830103126) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145509) (lf 6051252710184853962766) (lf 7584145509) (lf 7584145509)) (node (lf 3375445) (lf 8117450202418946539582) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 98964100202548) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586579) (lf 1022413882368851988) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 855765297222090772) (lf 958515) (lf 958515))) (node (node (lf 95667109314694) (lf 1008923973335646294) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959840787) (lf 9372026955618059157562) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 1022418281623388198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 999913476820959258) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893717) (lf 8855274919476792344620) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 1035945568885194830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160269373654) (lf 6051198665889813790732) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162407) (lf 999895885439959078) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 116559910174766) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9372026973210245202010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196221107966115880) (lf 999889286759481358) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3490139) (lf 999917877820325958) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598033) (lf 102263507845178) (lf 598033) (lf 598033)) (node (lf 1062946280693907596) (lf 98964100382772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 124804636573718) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 7010456384819777716246) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 123152013983751) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 123159530176596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 138003608895536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9408965512754617893054) (lf 8117360113933724549152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3959644171) (lf 94566053691436) (lf 3959644171) (lf 3959644171)) (node (lf 1432213954964701230) (lf 1135039055815114830) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025179345) (lf 999895883695128588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 999903582692556848) (lf 3309873) (lf 3309873))) (node (node (lf 810742502202318980) (lf 1135002771931119662) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286981) (lf 1144052852273938532) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 7674674275065304383502) (lf 1958115) (lf 1958115)) (lf 3285391))) (node (node (node (lf 1646745) (lf 16107044871) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 119859250413626) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206597) (lf 1022431474957811738) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 7010555464011580047382) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 1135033558256893957) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 14630551642) (lf 12819259559) (lf 12819259559)) (node (lf 12765696388745191309338) (lf 1022431477373730878) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))) (node (node (lf 14832377997) (lf 981879284820557868) (lf 14832377997) (lf 14832377997)) (node (lf 1564833) (lf 9298167936022699835476) (lf 1564833) (lf 1564833)) (node (lf 827491) (lf 5903633721598635327502) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 999917876880801848) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 124803965485068) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 7969930266636251168782) (lf 8389500973) (lf 8389500973)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p28263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73412350e980aa12ea873c5870bd2076c12e50e588861232871c3ed07e20e62870d0bf005a03fc0fd8310a1bf3b3c71182db1dd14246036802303b539467298d7b081639427d1cdf11f52102c7d146fb8d521bea3ffd0910ffd1b3e35486cea07304f481c50dd9e2609a46db50db8cf217ec360c6a90d814366158822d04b91d263f287489fb30fec7ec5043877a3462361c6a90d853f9e1138fe69f07078414a826e8d9f1b0482186ce8f271f943c9476b8b123e0a37dc6fb0ed543561588262901b00f402090d48e9b20343a650cba196019a86bc0672196029286ac22d04c1434e30d85968f6f1edc40687c50aa5434616483088fa31f943e847018fda1c0403350afa15e019a858c0672162073a808c14b010509ee13d81fa8e431fe439047e98d6a1acc808464d90021fa432650b988b61c0e38180668e4b42e439247fb8f5a1c5e3fd8716a02314f468d47098e12404415150cf869224f24a1c9310692250a866c0670142432e85b86fe8f5f1ebc3f690c98e6206c2862c5212189431e290886ca18b148c56f50c3960e2c4c28f8ae8a1831d943ad50bf80a2014c18850bd8cfe1fae3fa87eb0c9942ee3f687aea1731fb439850b78ff61c2285ac0e3010542ce03381d121631cdc37f47038e06043c3ef871aa06b019c81a87b0a15f1c043f687968e731fb439c50ad83c20c32855c159010542a615a82b30105429e15390a58c3e0a3a851cfd90cf6171435f44918d6214cc7ea44898912195424850a1a0c214642f8845308a208bc11580328ee71dcc3bf87c0a00340043db47a98fea1ea23cac7cf0f29427e0728082a13b1dfc3b9509b854a0a2a84cc2a5051d1f4e3f287d29017158421546cf90161dac35586cf0c8a0cc284bc7c70aa9425680187fca1271abc0b084fea12320043e34791901a1e4281fc581207d423e349860f0d9941862f386670a3141763e6905c9fdf1adc1198fee9fa7036c05d46d3896e0c421a1c35d0c2e1aac3e686d285a31adc7e883431fa60b3c1689060a11b40d40334fd18d6e17bc11b82391fa1422e39887658fda1d923d9c7b30ed31f0c3b45089887a1272843c60920fd421630486cc8fb71f6c2e9505f8d6e19ac16782d120be146a841c4591f591bd637a87fe8df71bec3fe86c086831adc1198363068141fe35687cd20fe4172840c6570cd6122a83fc7b70d9a1bec31d87fd0d7d41f640687b6a0bb1ab427f84fd0b96417283dc6ab0da541e630a86d2a0ef0d8435b82c9067d41d605a8df08f9b1aa4405880f0df61bd43fe87b920e91bde37b87cca06f019c81b831ca0eb13fc27e85c50c7a1afa839c6b7068141c6341848aa0df131c24e44f1852a0e22276c4ed00fe13c2260c447089200ca25dc4c10cba12ea836c6ab0d26183c36745918b021642835c4e30af941a62c1858703f51efe37b87bea0cf1adc1a14ff78d56419435f87fd0df61edc4058ff6a0cb0fec30a86ab0c7618f4366843109f5418e40087b8a0c3101482fc403006510c621887b8a0bb190c366505b8b0a161c01950598d2a1b327f7c3631fdd415e3ff88010fc1415630490538d561b3a3aad04310151be637c8754867b0b2419e5051844e09ba827c5e50baa096a3ecc7d90ba540fe1de85908dab1b5481f826ea09b174c3de87e50fb50cf62f285e106c20cf2825c2b104b5412620d82750ba21042823c43909311b3635586cca08b1edc821c80d0ff91d463f28750a0831aac113835904ea1b5481fc7510fca204a81ec0bf017a009c03b812ea07703dc09050398636019c81bc767206b1f7c3815033859a19b4081830aa0630e3c1e6502f8086024405642f18082084c0de81da85cf0b9c32b82f0a05b112c28a40fb81fa03ec336502b85860cf27e6c6a3025d3c1e160830a9e071a847e64f019e023c0c1eb8f069e030f641f18f00a05300fc0a88082a04f160c2c985f0a04b06f40ec502386960cd2810c5850755406680c85f10d6a05b280fc2150426096a77ecefd07ae0f5477f4efd9e020f7477e501d87b60f8477e501b87ca0f8477f50198d6e08b42f840018022000422d83a09d8708041038ec2a02f08141058ec2a02b014c10b8082a027083418c450f8a1e17c2808c7fb0eb1403e2c186b30d3219b2806c17b05dd402e1bc83831db11cde3fd87368f131fe43c4476d867206a43b688010e514026354876b0ee21bec37b87fd0f7e13f427f863d0b8a1b1a803c357016a0692802c439098e1262801c80d0ed507be165832303de0c22800c80d0f8910c637a880e885710ac03d84309f9f3f3c28d4fe58afe19fc2fe8fe49fff131c2a94ffd8d4619b27fdc38903920a541234ff9823e061a7fbc6ab0c2a0fec366864309f53fd60b083389fe73f5c3e24ff18cfa17fc1a686c09fdf0b2419e4fe98d563fba19ac6ab1fd21bec3fe83350eda1bd44078fef8da21b4c31d85c30d810cd6199863f06693fb64078feb90021db27f4c6ab0ed6202c19986450da13f9e15d83309fcb07342c54335866a171c3604fe385923f8635b833c9fbf1aac3db87b90df61bd43fe880f0d7e170c3664fdd82c2089c27e864b06713f6e34686ab044a0aec1a3835b06621db437a880f0da11f6640087d89fb31ab421d852309f53f5e406880a9fab1a0c3644fd38a3219ac1a14fd18a323f3e228845300653f362c1862303f216727e5c69d0dbd) (ReplayFast.packedGroup 6 0x156c2a14bd797ae448a8c4c2cb03f52f5e5eb91b5150e058428e91890f7e201c8e191c5863e0b048bd51c3a3661b0c1a48a2c8fb70d5c11387daa3830d5c11387c1213a1f6a8dfc22904bd46f6114828ea37706ac1c451b982c20cda8dbc9b7069226925ebcbd722471b845954bd785920dbc28e8bd7236e1ff483e912323112f5e338867917ad46de35f8fe1045a46828dac6b90ab613e429a51b38cfa19c453651b1887613f28bdc11f22f51be61fd8619082910c621884fe8ba71be42e951af8d7e46b63aa86d0a3571a7c33645cf8b9e13ea8cfc67d0bfe467a8d4c08b006545c63129170a34f17fc35f51a586c646528c4d18909fd1276265849ca3470b0c83351a18bfe25428cfc34d0d8d4676161833ea3371f343684fcf8c323f3a8ccc23920e5465e0b083390ba2424a8cac2332055464e3cd86a6a32302d430c8272a31f063c0c98e96a31b1dd438c810ca317020403e84f6a0df10e4837518987f62b4a8c3c5ef04bd461659b83fb2125460e2ed8fd4a3031a1c08f848aa2ff0fa41d5517d875612228bdc68705d545e611b8fe0a1830c6486082a2a2ef0b0c175517586ca0cfa8b9c37d0dbd3a9675281951c0d45c61b586dea24b10e4892516f8e2e1bf28b6c07709ed45ae11282bb066d45a630186c8a2cf1a5426386d122cb3fcc2aa5163845a3f828b0c2c30cd9457e3be879b0fd6118c16a86a6a2bb0f9410890afa15e109a8adc68d0ce23f7a8acc5fb0cf21afa8abc095017d4556116902aa2a708dc11c84c0a2a3075412d5145887645128a7d1490aa945361c983aca2970d8c88a4fdf9fbe13ec2e285cb0d7e1d5436651458cf6148c3f18fdf09f6203c8a251498f8e1f1437a8fd70d7e170c36651479fae13ec8a2c5cb0d99450e1d98594a2831efc27e513f845a05ac833513d888a121a89dc7550d8144e60b582d08f4b1e94403513785760d2419950d9a1b2201a199c6c1212a0cca89ac6210d320fb42ca51338c421a642ca51318886121a897c8070d7d44b607f8fcca257418c27d51298742449e3c38066a24b132c24c512382ba0cfa890c64d101d447e04980b8a23b08b483350978fc6425a88dc7450dfd446604980be85431bfc3a282a0a22f4114363511584663f823f1d0630dea1f8a889c1290e421bca888c0931fa5443e04980baa21b1114289510b85760ce2884d0010aa9441e82286bea20b037405e510389aa147c2a950ff8322155a870c4a709e9436637b85529fff14947ff50d78432077a86ac43b21470fec27d50a1855e0ab4041504181aa40f637f87450545402e29b844b0a253fd611383389fcf036c05e4fdd8a461f8a7e7c2230f4520061c783ce8ff300d486b47f58d6a428236ac6ab0da91db6357876c8fe70d5c7ee47ed809e43fa3f2c2cd21c11f8e35490a28fbf1ad47e747dd8c2e41023edc6af1fe91f5e3578fe68f9f180486a47c38c02436213dc05304f51ed6028903c80030f7c00047a1870a402a086c0370219074601c81d0839f00e40e743a380760e8a1d0c03b07410e9601d83a4814300d405040a3806a028a052c035014904a60248128822300dc08840b7808e02da0f4c04b03d107ae02581ea83cf012c0f34113806e044a1d3c03b074d07b602581ec821f00dc08743c1809a0f021e1c04d07850efe02683be8da31aac368479990021e823c1c7df0f051cee3ef873a8e1b1f7c386475d8fbe1d723c0c7df0f311dfe3f687808e871fb43a147198fda1c623a5c77f0e951eae3e787aa8f4b1f3c3d2472b8f9e1caa3d1c7e50fb51e763f287e28f371fd43f947638fea1d8a3bec7f50f4511063be84408f0f1df43c3478f8efa1ed23c6c77d0f351dee3be878c8ef31f0c3eb475f8f861de23a2c7c30ebd1cfe3e187448e7b1f0c39e44018ff21002383c7f90ef51c163fc873e8ba71f742e944418f3a1102200c78f0801019e38380668dff1c1403346fd8dfe019a379c6fd00cd006637980188de31bc400c47b9901e20043dc8502a0f31aac83c43318d5e0cc219cc6af06710cce3578332866f1abc19b46bf8d521afa363c6a90d8d1b1635486c489ff1ab427f45038d5a140a27dc6ad09f513f635684fc8a031ab4280458b8afe162a877c05521dd43b602790eca1c716148714fd3809e3f4a869c58321a5429e11490a69f9b01447e64fd58d623f5281dc03f207540c602a9030a203185482c502d8d6a40b2815c6b720554096109902483f7014c0fd43cf80aa0f3a1e8c05507a10f3602a83cc879701541e546df8d661b7a7e5c6b31f95076602081d88a2f1ad428b45158d6a14521a2c6b70689146e35a851a8a271ad428945198d6a14620e3c587038d0e662c28398817f013c05f459d8b061672097c051025d02f602780bc8173013c05c40bb809e02ea056c03d0159048601f81208b37160c2cd45998b0616622cbc5830b2d16562c1859483af01040eb41df8082077a0edc04103b5077602081dc8757010c1d543af80860eba1d6c04307590ec602183b0867f1adc19f4ff18d523fc2364c6b10d9143c602790f0a123010484850618d6a4182834c05320d140860219020a1ff02e404a90fd812e17c287dc3cf0b0a0e5c33650f98cda042487a50f78bd208e411b866d089f11342278032a1eb17a42f3809d20b543ce0c68187011a02b2878c0dd21d943be1ca83cca1db025c05d50eb8bfa)) (q (ReplayFast.packedGroup 6 0x3152969c05120b603a497250918bd24b9c33386690ca6014c178905b05d60bec0844cc1a58e33446708c77188633bc10780d1256604ec07683e105a6043438d908d0096012466082fb18bd2e3696386690b0e194c189814105d6076c84882f1010201f40fe905b09ee03a45c68cd1188633bc6608cf5217303441f0804b21712e360a08313258e4ba416c92d525b630fc02583e701a240f431392d317194ba61a987750eca1c6418e810d0d4a3132961c0d725854b9e020803d04c14b968c68352a5c7032c970c089014148462c39210a5bf054c23b84f6a5bb03540638c28971b4b1c0a292d500962e346258c3f07ca0354315903c971b0b6467786a508b62e3296dcce919ea0b646264a6d8b061a9453652d985ba291296bd2d718860b5c61d52d785b20b6c65652d599820b6461e52d38ade25d2968ccf30aa233d2653c20b040a329a967c3e507c23422858c1b921614b2e96586fca59b032c0698c06a4471c5c91152cb8e2e044a964c481075d4b1e01b803b188d0b9617292b2a58b012c0238c1aa587022c05c529f8c564a7a960c20f040a32f2950c3ed25414afe6518d2b9a46154469552bd989a154462552bb9892125461a4ba38b622e8a5c8cc4508b633f25c6c58317222e1c2cf8b8ca5732b9c95bcae30b422b82536ca6714be167c53652b594ba168453252b38b0e4a525e4cceb0d4a349a5e1d2b3178616c45e452b38b42169c5e24761a0061d82958c589192d318e026804918c54abe068903c96d7160c5b585a116d14ab632d86670b0616141e684bea5571174522529ba552327c94d8c9ca5534aa42a8854f1a4d4aa668f854d1a394a9e64b845b19394a9621e84fca547161423983aca1cf01c403c80e101ca439a950c5830b0a129c1e7529f84d21d1294ec3ef07554a6e2a58c9aa51b00fc94648e787de25d2471ccab0b12338a46fc58311be238c2cf88e6a237446c14e529981c210b294bc7050de5410e32d86670b06014402a88e5098622fc821889aa52b086c0ed52939922322c16d8c38a5233464695849518d54a3e10a81faa51b03e4046905aa51705a40b28032a51318243469052a06b04140b647b3a06a136a18dc31b0f661372943c5d50bba0a3a071c0e3085923e6352858911f10c067e68300a077051c81d5285837a075a79dc26d1e7545e616486a106150b3e16791789eaf106c4de4d659aca3cac1208f56a50718dc1c4528181b2447a82fc66b20bd1f7e2f7823704721f7a8c9d1931021425e29084d5212d49fe3f786a69fbf1a5421e8fdea4fb44ec3664fdf8a423f7a93dc149025d143633585050a1a3f441a247b78f6e428a800d001220543fe20d83fb0c1617dc29086bf100a1ff4403879320fa1bdc20890ff09fd42ce10590b2a4f314ec36f505f8a36101482f5277889612e2864c70121913fde2918ff6a3a71adc8e9502d8a6e40b293ac1fb061149ce066829d014242dc3ac440f877a44044098793081d49c682284fca4df1acc34e926d858219b2935c225066149a6350866c8cbf197c1745267858e0454175526584c6097c0ea822f0065498e222852b2301498633e83490d81497e292867b0d7d259692f926112ca14844b652618a3e14944c0525f92ce25e42918984a4bb09b40f3525b8206040433652598c460a2a92bd2490de5495600a83a2a4a70434928c319249f1da438e523787aa0e2c08792370741493601883aaa497001405152498e0a079c923c26501711ebe0658035009203ac38140018002028a032c06500c201743d784daa48b0b9409047278ef61c9a921c04d00923a82920c6210dbd1d1637f8745053d42ce0258039037242cc0f487050e6a1bcc2d981d0a47f0e843c38710a47b01f427a523b81ca10d291cc07709e925d6070843292d7193c32e848a92c725ac26a84cf12c525ae4b584c712e948de3c3871ea46b055c27a50b3807216a42cf90b2a467020403c8432a4630f6c380522f8d42188c0fc8596a45b176c2f7825aa457180c187c6850d910c1e187865f060d48a623684790cd9482606b9208a44f0414336522581d6043a39ec1c103b5018e031805f00ca073c39e871d0e1e488e086800d0141488617e82f50cd90c06180866ca43f1ce438580a0a43b03b4087521b8e2e043a90cc08b01ae02ea90bc6690cb60c3290ad05324273fb419852118432076a907c687023e0bac177920d843607628cdc5212335482e33d85250d85482604580aca40f08040f552058b86414a901c6450661480606380c51db547fe06980c91b4547f610081eca3f734542c78cc88ef3116408745c18dfe1de42e051f98bfe19ec36051f79dbe3da42a88f64a3eb089c139480187d220028f9c1b9039d47c612881d892e717ec2ff897297af2f5c2839076a3df1adc1648ffca3db0ecc20951eb8872118a891c0d901792f5e5eb9122a3d3185c8295175833636a25ebcbd70a0e45d28f3c2c906154796105908c97af2f5c58151e38d2a414a8f0c6710d8545d61649174a3bf29545e281cd1305477634686d0a3b703fc09751d98c86172c27d51d78bf646ba8eac2232321474e164866ca3a31a348d751c78f821efc84e8815238d1b5630b86d4a39f0b241b08fe0a39b174419c51cb82c246c28e4c35d0da1471e1ad907b0da217343228338a36b0d748da51c386921f5a8dac61720f52f5e27c8bd72247) (ReplayFast.packedGroup 6 0x100c28953ad83aa071a88ec2c322394eae2018405251600cc08a8186a7530b9c9d3d22d04b205d428c45d387f6174c8c85393a2761ff42e69392a74b08a430085f0a74714a489c53a19fe21d548da50eb869a088c14b8ff121d64e7e3a58808a27744ec829539da4c242548e1526b85760d1c935530b82764c2a18dc1450635486e09f921aa5f7081497d50918bae4242929c13d24a543de35b90f6a1f7015487d47f38d5e1fca99ac205266949a68349268a6971a349a547af826a1eba207c615081d4e3634d938c87430f9c1d0537d827a4df285ac05121694dae18f936aa60704f49814cc183fe330297bc0db25ed4e6e09d810e8fc7148c3f1531782ae4c5a171c21b05c54e660a3931ca61b157c98653978aee038a873c5d721cd4b4e2eb92d2a48b054492251f1843247c2900c0c9240147fe06a91fea34317dc8d0427b842a09ea951c3f12545490634c9240a0630fa48185025808240929b9c1951bc50b1e16393728ff704fc3fd51bf854e46fa9cad09d10121b0a9c9d00306614e462e185c724294e3e05a861906ba414c40987510f2609d42e88414a71b188492084b70b391b4e78181f90da542ae10e90aaa71708640eb447188e212143365389810201ec12891f1005202b29c3c69f0b354e1602481390e0107460dc81d0816f004405b50fd846a0a1c87e538381ba443a3bcc0ed027e1de29c0c6010c710e860a286a509c1002e01d877f0e02002c1d0537f81b6447a9bec2db02251d76313842e8e671d74399537b81ba02e29bcc0e101594dde04d80990be14dd61c783aaa6e70b14019537181ba10b285ac1492169458635b9160a6df059c0b1905aa6db036c3f65057a0ae18b29b5c2c105d148e61f583cc852301ec91c4289852217941445369a0561a142ee86c8a6cf08a4152928704bd4d9640b907aa6c7145c28c844b0a894d8670384951bf94d7e164836122c54d7640287d10b154d6e2c283aca6b342147f98558a6af03648875355889614ec2895353863e3c1a9a8c65706154d3e1c38638a69b17dc930534b8ce249f2841d0831c9d3efe7038fc508163efa9a4c61b0b2948960999224a68f12dc0975345a16e4caa5b4c58916d14d0e11e81dca44f041c9135341810e4d0299ac26d26694d0606180a2a67f093c2f8533d8372079a99dc3ed01054ce602690c8a66f189c21553358b1e07b2999c08926594cc61f68157094e158c27a426381ba02ea12cc2590bba098a393c1290e4e0f0a934c02d03f60b34934521b89ba486c3d6532f871e0fa41d644ef87e213ba996c0cf01454cae04480a2877f0f5c1df53298a564c9e2228518a64b14ac29f5323a4b604ba990c3f325310f2e1f683caa63f1cbc0d8531d81ee04ba98dc32300394c662228514a62f0fcc2bb84f4a62b0e8400880a2a4630134918401d803a0084041401b8036007c0415223a16e488a927c13d05b2404c9278112a627496c97f40e387e6038a171c2e303b54c4609d921c8123023c04885f0a61f12ac983530d87e6053425584eea61700dc0d8872f0e621c5c3808007021d4a1610992848e0700dc3815309806e04fc1f18702a60f05348ed50c58886130a861c3f30aea10d257ed0c521862bf42928adca18b4314861427984f20a042f8530581c20244056530381da0b6c086530180ee01fc21652ff829a12ac09746ff8dfe4bf63b48318a5f7012c1ed858f0dfe4be639f81ea8ff7043c3fd84da820712cc081812ea5ef09f40fd8029017130f661e858f18914bd680f827b06154bce603855118114bc6680855119fd4bbe049905aa5db32042a88c7ea5a717a496952eb80a2014c90b47b788761eda96bd2d71956338416e8c40a5d3031461452d384c2484412f47778c56326a387cc39055b04fc64e409f8c06194c36485e9047a14c4156809f0e1e1ddc0c0825f17ea4b6c64d8b838c6e10aa3bbc2ad0e1e324c04f86030ca61b24298853318722e0c3bb82d305ba0b6464592b319212e0e2c283af0bd2160c11e817904be2fd496d8c9b0c6e48ec8f992d307e64a9c5c285a717054b6e06780a48eef1c3c0c180a9055a30e463780ed0c06194c6498669047a1ae4374835323e61dd43bb90b90e321d7417782eb021a0944848837900c2016c6478c8d192a099c14e470f8c06194c36485e902fe0e1c12f409f855a180c32986c90bd208f435c870f0ebe027c1a8826104be48441c382d325b50d460bc817f18dd027e3858719055a180c32986c90d72027c0bf8181192630e4076835119224b9616c813d02190d46649870f0ebe08f41bc83510656325204fc09f0e1e1d7c1568bf5070a4b9204fc70f0ebe180c2f4809f04be0e0c972c6030bd2097c130921105a6194c33482ad0d9208f435c82eb02fa4b6e1a98c92a5ab0fcc91d52d3963647ce2c191f316524b1e2cf8b22a3e716c45c6c5a116410ab61568b8ca173160c52d8a5f0b4e2972156c6690b06196c2c38383054a0ab41be927499830b748f94b8d8c06194c36485850a660ebc29885e925ce08f435c825f04b605e4054818121222e32628c143027631325c6cb8d19824b0485c8143026a04ec6268c3509da12ac62850b9a58e42e46208c47187a30fc95983e10096034416987010eea0d4a85cd2c725a60204036807d0436416c27b8ccf19c632fc07490b919d14b4e2c381db05a64b4c97280ed01d6))) (q (q (ReplayFast.packedGroup 6 0x1ea43cd8499093a4f440268125024e08442a283db0632494c3b3846308ca0df428e839b00760dfc7b0908d01a23c3a4bccaef290625e432f8b150d1a27544078367063e205439582c106aa271454086a30dea512c11386170d5214745668b0b016a15fc2fd8b4d0fb205741fb9362969b2d343ee49d586aa414c1b389d4969b42b40d44ab18c2a17fc9a54aa590061df423149b3a40a1afa32fc9792916197c5528b4d0d1a4c741ad835d154226cc21c84cb1562512298ed3a90cbf2a945a6868d0cea197c98e942d06b62a02558c8030ffa1ea47eb8ab0a85b132c22a8b4d09da520c2a28faca63b2a849c98a4a8cbf1474a418b4d12f24c7418f82c10c9e197c175945b285a0c1c02981bd28d14c7618f82c1169a25e4a4190bf26a60c24a16931d05ce01040ea94698a8a4ed218bc67509b20c5c35353b3a75e4ecc2894b4d92f2522c5a6546782d2101428d41f583ea3f4a5a6cb4d1501518630a86cc969b2a941ad8b4d27532a9434691ad28952d364bc8aa50cea14743468b4d27262a025a6ca270d46112c160831f26a642fc184812d1502048c18f868d06b62d344a693a902ba2b3436888150e56068c0d481ab016a0e2415289c4a75314642ed9467161616c40ea8b0f05624ea25a6c68d069617fc89d94610c1e18540fc8b4ca37b08449294baf8c02097a5cdc2a504be48648de4b5385621804853822928d12a96a418b1492f32a941b08aa5290625e4164867516a610ec291915b0a46458c4c385ff067e1afc0ae947f0ff92d4e22a84ed175e2e6c2658fef13e615041ae8fac92f32a94a4189788b23183c2c849798d4619d44bc843b0a46456c29182c922c619d44c385ff0d7e1ff483e8fd916a525e61649163175e25e434685ff1fc63fbc19f822113e6185c1ae913b20a60d344098a4d0ea20c7c18481e1280e09bc278c16f09e12ea61528388954b520c5d48aa4a7270d6c1a482bb27224e4c93051d786b247a25d4d4830cea521c5d4843b02c2456ca1287bf100e45645e34ba9975e2ea4346835b23ad52367f782cf03f5522e0b59076a63b0c7c98e5489842a44cc0fd548788aa2bf2a40c7b52901450e34884cb08721ea48a18498a90b08a431282a5051e0a2c90c81f103ea076c12c54838dca2c2c2d88b0ea9030d5c05a8deca3f30d2c8fc547fa0fa46c23ebc3490fad496611482a524b141168229424a8fb49049a984b7226551ee2fa87a2a8f3400c8dc5477830e0634046816ca5ef085497b547586ae4e7298ed40702364c749a95473a3421afaa38c653204a0ba2a37c22506ae0a5c8c8546d8b4e2c32a35c53b06e50b3616582cca8d3486412f43b187620fbc31c54678bde100c20292e700655196296922aa8c71a6c33654618d1a275489d545f889614ec28d545d8bde1462a2dc041007e0bba93cc69b24f1471e76c8e7f032a373a781c161238e13f22e7c7eb20c6173a558d08f09322ac41d98f02a81b4184a068518a8b31a84869540f842607ea4eac61713a94e560b091c7281d275630a89d48faf4e543eb4aa5954a2ad455b94578d1a45129d2c61f274951560b5919ca20f148c8838fd8a15b048c8565453816a381aa06c45108a650342f8437185860dc2a28c15d2849513e6f78e99032a3be2a26c3ef0761512e8ac8b0aa8932ad48ac8aae9ec7153c7b153d98836182c9ec51098a3e4424a2254478a3e44248d8500188364004a22437186e24452a22c51f21a90c86160811b06420baaa21c6210b294fd621c93f4a8830544090543f8d420c22a1ec5a1164d50ee35190f6a8730434a1bc7190f2d50d68229158a867148c58454318bce19b2a17c2c70cd950b608d931ca85710e49ff54298246078418841c78596071c0fa81bf0bc63f4aa13c03d007e0612a12c52323614f0e29193c297232e44680542386e627e2a10c6190f45507e8168af6a83b014c02a859ca83702040fd5419832213ec2e88272a82f06f41865415837a07eaa09c15d03515046076810c88cf00dc01d8466a7830dbc9e0540f82c24f829ffc58127fd1cfe39f86f0a81b08d41188032a817101420182c70066075417454098216118aa03d02505cd5016225866c859b0b3401954038d42166a9e8c67527a150060fc8308a7ff1a5c3f553fd8ea209bc9fdc1e10b2d4fe62d38bd2a75b0b149d653f78c421a642cb53f58996118a9f9c0f902414eb611593aca7e3176c2f78260a7df010401e8258a7db0cb43f543738c4a0dcc7e5449d8d2212729f5c5f5163900be017816ca7d3489c0b653e78d3e434a9f2c0df01594f8e0ea826087230e4420353739d2206546f44f6b9dd24dcc7464f619eda3dac22b8f60a7c310ec82fc3fb0a051f7e3ef905f20cd4f7e5f38bd997b216845f053dd8b622f8a9edc45d1c954f663ce862ca7af0e441d753d5831a037c87953d38a5240b29e8c69109961a9a9e7c15302414f162d893c4a79b01541e48032a797085c0fd53c9879212e2826d04d0a014f1e0a6812ea4b307e492c53c58b4e2f529e1c43b0a013f4e1458fd305254f067f185e51f954efe356843b0c9944ae3ef905f0689416682c843d2256203a7c1c61b0c723e0c869465f8c9e197a8a8c22b22a14ef616081d5038d4eee3118596a773446405f809520cd071e11881f5038d4ede29493b5a75e4a2c28a851708a64ece2028032a76307dc0e353af88a2) (ReplayFast.packedGroup 6 0xd54815459d84a20ffe18f8367179d0cfe19f84650dce2c7a19fd3d704a22c7c19f83ff0e9e1884327859d0a76280c59e91430dca200c5ab8b458bee497a2cec52509aa2a0c2a486210cae193c5a283690a7e1b4c37289f517660d5c2ce4a03a7ae1d3c26a8251163e1494310864f0a762bc48a187c90aa6106c3728b188e9f2c7c12884fb86d249021ffc4d527ae0b4c337909709f61ff483e83fe89f74f5c1288b1f09aa14943f187c70aa6425c0d5874f08760b4c337864f24be3f742e185f70f761df4231813b17b61b94a39925906d20c7c5668a03071207841ab9050867f4f5c58f833f0ffa497c2fb91bb27ae0cfc3fe85250cde1f143cf832709aa0b4c21d84630aaa154c09d8bda867f41f419f43ff8a4a10ec3f18fdd284a13ec3e3880307fe154c3be845f08c60f74076813b0e3f1c7c1d1433f89aa4f5c2928251163e188433786570c9e0d9419f86e522aa0574a3991b11006201c8dd91430dee154c20d8b4524f22cf298ec4d510061ff43be879b20060ce43258645057e118c8de86a6979f195c32794008df31ef43c986f885a30b442ae87de8c2707843ee45af8cae4ef22c8c35528a9094658b8251299e1bb42328bcf163e184c347931d09aa4f5c292868f05a619bc4098811102a1f4c3be879b0dee1a9c2d785ad0b2253549054591809a012c2c854d78c9e0c7c1b09077159a5234a65821502de0e22a6ac037007611a29ded13f129d4116822925ea0a30a548284bcf979e49563738464a41715542a9814101a61bfa8ddc6e517aa2eca8cac36528a942fe1b2902b0bca1b7a5edc43b0a4a482c8d38fdd069e1eec3ba877d0e321dfc231845f021a0f7492a4bd5a8aa1b7432b865502d6419c2f7851a84a346ec23286e704a246ec2328bd50dda169c5ed4251938e0d9c4e391bb08ca5354128919515050946a6b94d915fe4f5c40786f523f2195c32790bf04a214dc438894f277a4eda128c52904a15366346906d20a618545aa54d78d1a45149eb54d5938e46541ad8a82a377271c5e78b1f0a921a1437793d706ce0c7c8a782ab237553462fb86bf0ffa3f5c8424bcf89aa4f5c292866f29a21b945e785f70d7e201c37b855308362d52a69c4ab09d9534637294cf8b4e2c62a65d35f280d41661fd9058a7af1a1458e47cba9964f5c34287caa9974f5c9f8c685165d4f5e373851d0d0e1954a6594cf036e5154a6885130a2a2cc4442888915124f5c9d5815d06b63e84811845d12a6393c0ea93f0a9a3532c28e853704a306dc3278acd063e4d4ca639399031a0b9c1289406a99f169ca6785b1162d533e18f94cb0dce531c14a94550c9e16c458f8a830d1a18241ad905310262b34917875103c241444e354cb8a46532ca66c5b115fd532e2918b04972f16845c54b8997262e5c2d88b88a99327941b88a9ca98f06dc1c44bdd8b4e167c5ee514f8a4a19ec26a868d229d4fa61588baea3370bd41c4512f890e05f4246505da6ee4fa23e6c7cd20ba466c83d87bf0c76170c89754c5812605b2a61c6e50a85530610890c8a0b3185482c54bf8d2a4212a5ec41b0bee154c3ff86bea9771a3436654b98a424562a5bd07b0fc6203aa5ac63d0d7d42c60ff90b0a9670fc4021804f01b642aa8b7c13f01da45ba865d0cb25c552560758702a8e319a4a3853eb8d2a525292cc36724b116463498590a76317dc9f542e385964ec20e0c1c105c5495e0259256a2bf19dc8af54b18a6652be3018fd4a95b04ec38154ab8cba144aa54c5231605510e1f9842c93330d1c4cc4a5d8b4e168452e51ed8f8a440a24fc04d0092127a2cec2270b3945b659587cb8b622c723cac07b22d90cce2fb83328ea718842cb944303c20ecc13a84130f2a1d4a2cec60d083602d4a54855303c21f2c2ce879323d952a605a855304ea1d343e2471f8f0e1c7c0864b7396e6133c5b253f182ea4fc2220cfeb20c61102153c2a70c71529e20d862ca94b150c7d754a38bf6253aa50c521129526ce8a485528fdf1fc43f786f51fae26caa4fc52b263147360e7858a88834734281401988820062a4ec6af0c2e089c3d1549b88362b3aa4cc3f1091d525e1cd848e902f427440b87710f7e10f482985cb0a0545be8b78110a92b185482954938c2e524a841d0831f5d4eee34f93ba849b093412985f0a92718544ef544b8c3616621e3c69f0c360f1c2ca51d5852e47529c8d391227546ae2c191aaa84f05aca1382d12896062400f8069223a02b2a25c16b284e061c16880212895425619890950d8d52461d9859aa91f24f47f88a18a90f4f342ce54838a5a44e29fac67527e942663129098a8ff17dc35f546987de10caa25c06b0241512683e93c2a85b01dc15b5421901e418c9f08b50a75313dc25f539382d651748394b9b84522e6a4bcc979251146ae22591aaa6971a3484245cf8d5a1b3440885cf101d4c761ae90528ec30aec11281cd066e1d84170521586b649aa902c61b0d42450a856c3590c2e089c90a446588ca16c4585446588ca1ba45874f618fd61eec27d4b4da04a0c1a566c2c1063e0c224ead2790bc64d524bcc80f1fd649aa32fc3fb2841136621d8f0288cb119458941a38cea13643538141026e068a232c65f06c2520c2328b1515021a3433a9393144d12762f2825e88cb520c32f8b150d1a0b4c1aa867508aa25e42498439099613b436888110efa)) (q (ReplayFast.packedGroup 6 0x535435385b70b72482c026804b107a4e3c452424d86aa40ac8ce85e50bde05dc0b9824c85a303cc26a868d04a20b4c33786570bf61dac8a291af2292200c1aa835d0efa1e6ca2a82d0834f02c40d480f309aa1a3412882d30cde195c32a81a70bf61dac8a291af2292200c1aa835d0efa1e6c9c982d1a22a5354353883905a1069e0588685034e06a4365838d234a03cc26a85490cae0d8483b815d2772150ca2384019f5e0664704438d816246940d485490d961a144fe836106ba52920d4c0b10a921a14343851d0a4a2bf40d3c65702d622444468fd120cd02ce1d9938e816303cc12886870352203c37a81a70812436c05880b313620ffc2d08a8481671a1c1a580b3137e49644a340b381e6094434380b28163094407981a70d0e02c4059c5a115c502c607982510352204c0d38409101e1bd486d91590a4216c42dc85fb0fa215fc3438a7b06965274572822706ba03cc346825105a619bc327861b21a616540f083b30daa1f749c780b301620a8c3ad87570e72100400b838d239910260d386850d0e102424c8b8f0b36186c5c4459b81e61a3434286870c9e165c2ca81e107664e3c59d449981e6168412844098d0e1a140798251081216845c744098d0e1a141ff89e8834f06a440786f504a21dac0d380f304a216843428409245e273a204c6851649069e327868501e606a44088251101e1bd43b5868d0f3613542d885a108120d6c33786a70b7216dc40a872b0dee418c40987930ea2185c1138499288a02d413a804b03c2069c2cb8b24834f0c4c2a486cb0d0a0b4c32b864f0bc6069c47f8bbb24160c3428e812328264d8a0d3c3130d0a0b4c32b864f0c36166c48283b3061a482c20981230a9e069a24cc6850352094440786f50ed62b5a204c68d150a2af430d85970b2a48bc0f083b313764e3c54c41a981e61a3484786d1236a51841ad8a85245e26ba079c4991fde03cc204825127e206a486d4409a7e2094420480f321b61ff420fd0031fae0d6c20f44cd86aa4672079c0f3093312649f882510bf61024266925f0ffa3f5c41689b506b641ec83c861713b926d624c93f104a217ec92f81a98ffa3f5c0d440f389324fc412885fb099a497c3fe8fd7105a03cc0d4c1a9081103ce9f8834b099a12649f882510bf6497c3fe8fd701e6102484783ff131903ce07982ab0c3e194c3288601274a18e48788367214d174e30b85d2905b1a1c573849927e209442fd840924be1ff47eb907d0a4a46948da948b20ee27ec0ae91b088131024598476b8bf6497a392c4c723d5174e1ac907a899b1a1c57344c982ba0fdc28c449996221bb4079441fa0f61b442e69202881b50a425044098dca03ca0d2c43903490cb640991b4863b1dac79241a5898e117a079c68715ce1a1459780f304a22ca42fa81a524be2c420d2c31d165218243fe8fd720f60cb40d2432f86b62a22196c35b291606a68478a85236a0ffc4dc41a581e60c74594860904a217d42e9868517822eac0d2925e81e7174c0798b04834b1ff47eb907b0ba60c748da835b13f63fbc55540f3863a2ca49f8832d15aa03cc4e682510b3e48bc59140f38a9218248da835d016a204c40788150ea23fac395832f02ba05ac0d481a5026a2a248fa8ff5053603cc0d8872502510cbe294941e865b2b5430482510bea1aac2bf866f0d2a440421c927d1026204440a87eb0f3a1cac20f83bd1646220c442888927462a2419782bd06b60d2c19684c90f464964204840d09322732264d101102a1cac409879d0d2a182412885f50d5615fc4a0882d057a0d6c19687a307fe10242068917093318b40d487dd0536049497d441f84a2167c59182510bea2b5488088130fa219bc40786f522b220443d486950872126422b858b0992133425080490f261d44169841f245e27324bdc35b2045107e01c8609271e0d7405a91d52162107c20947bd8d2a45122e9c68715ce174c12885fb063a3fdc56a45d3863a09442bf86850cae2f9c5b185f5272a2b048d28a0b07f6182c355835d0f7a4f840ae911d20ce265c11082970ba51ef635587bd0f4608848e747f3901e1d9e304907a849b194c328864f063e2b341c482e7049a501a309c41b24be1ffc7ff431d8d0a2cbc343831d15cd17ce072842e863b2cc418e859d8dce2c4218ecb290b3a094459882d3160a221c44185fb24be201c37b85250a9210ac56a841b0aae3ffc2da859f0b6606bc0d68af71646423429d876724820c741bc8f7c8b3b2cc4128859d284a05740b08a8906ca46722d7c6a90afe148c32f880522b11676291943484a3094458d433fa0fa400c3f942518d0e2b84128859d138d0b4610884d50a4a154c1f2920a84a30cfc34693d705a2119426a852504a2193c30b85af20a6204c40788150ea21bd437b925f0b8e17cc2fb8553082e3e0c58c45af86ba0cfa168c33f0d1a0b443fe8fd723920b443fe8fd70b3a0cfc34693d70c260d542d789b528aa45144fa46138d1a414c30a89d68b5f0d6c19f42d1867e1674128864f05a216bc30982d127ae2a0c8fc894e8c271a344e38acf016a46d440887a912f6184c541497b90e221d49d693b70a6e2bc421c84cb292212622d7d3d7067e1a342d742d1a7ae0cfc346865705a244fc2d7d14515fd0b4633793d7067e1a3434391450b5e469c28e8aff02d6509c43a887105a116be2d7897a8e9f) (ReplayFast.packedGroup 6 0xe3428f84d508761df422f839f08c613c484b87e30ffa04ec3e3907d220646c406980ed021a1c6c3c085b1084d0e3607981a709aa10ec337851f08121df4231810b05a21a3c32280b10d0a195c3278b43071a2d748d892410f821b4c84e89df063e2b34a6587db153110260d3851f04a21a143dd8803288a46c43b5838d82ba05848ce8a9885a3069c28f843b09f203cc26a80b104a21a14169866f0cae193c3be879b08be119c353839f0b4216e4189830b071a197ca22907d0f8a15241689133248212dc29f438d8cae193c079866f034e13543cd86a706260c2c12885a10d5a15fc21d87eb0a3e1df423180ef0b6202c434282d3071a2d0c5ae812b025a44cc9a39240871b135421d851f08c604f43f187c728721262168c9012415069e1c6882d06e20b440d382510d0e1f2c5be8a9d0a4245643fe907d23090e3641680b10d0e0e343728b74871b02c4372882d016203cc128868706d20e345b692790c422e5a1c6c64f016220b434383690cae0c7c1858b37071a03cc204837104a2124c26784ed0b422e2c1ff948113c91ca60b091b90c9613f2204c37108110e360d3838c86e31b9c05843658fb6192c28141a982c20fec803872920c63fac281864b1fe9069e0d38bd50161069e05886e70d0a1a1c3e58b8903521f2c0588371064e1a1c33783652056455411081a72992278c87f89d2834f09442fd86ad0afe1a1c337882d16fa25a429091a7034e2012416c0f30b6209423e5c6e501611be605a86f921a91e8e30091be8e9f057483b472b9fb22b62378c1bf0475197e2fd91068163094407985a10162133459345af8d22449227dc5292015133605884fb01e6094426685398b622cb2266c61b09f602c42668a8d0d0e2bac07983ff13a20d5c3428b33044e094432786ed08ca1dac402875115b202d430c93fb04e913ee07984fb24aa1a1c27d86e715bd13ee34384fb01e609442d886e515c913ee33785390a4a03cc26a82510ed6200c3be94d5100e1bdc3fe907d0c42133432791430aaa154c0d781ad09f616dc2d885b90b5e42bc7ec865e8b5f21a48e5885289f713ec29d8ac90836166e3728af48a7303cc3428538899b1a1426680b1166603cc29cc6e522d9133605886850d0e195426685390b361b9c57e459b8caa1bc229cc51d15d6166ca1944cd86c202c42668ad9016213343438aeb04a2515458483fb09e246743fe815d2891133612885af099a0d948ac87fd20fa1caca1244cd86ca16bc31084cd01e6094434286870c9e49048ac8803228651545768539034614d47d584a7226516be34385af232a2b722d7c2510d0e0d948ac87fd20fa16ba266c2510d0e0d5426691590ffa41f4a2a8add0b5f16bc395c15d233916be27f859187f62b1a266c35501e6094432785910b5e1884920915910061ff4403914320fa1bdc266815d284a2bb429c846503462b2c2a9841b0cbf1b9458145af81622c243a780b104a217ec110823313a216bc56c44f18a464562125c24b019a091a24cc5b70d4a154c2aa80d3084d093683e91468347135423240b18cbe12640d180f304a21a1405885b1157902c624c80f30d1a1a1439584f10162093424c80f304a2203c83190d50b621a145af40b18cbe02c2395d34b0da20d748d28a06816312640d180f3016213c423282510d0a16c4395424d893203cc34687cb049a1b343428fef2925093624c87cb1fde195428e859b0d0a1e8c12689fc8f471264409880f20c61f2c7f78685105a20e412885fd09e210ec24c86ab0afe1a14281815d23460884a4987a2905b13c421d8499101e418c3e58685105a1a1441cc3fb15ad20b6281815d223a25523e5c49903461a14545472b957a241c48493a31779126639581a30932535c54247578c364f9c2ca80b383c202ca395c0f304a2068c05884f108ca0ffc395948b0b621bb4543472b89e203cc346914501621194128872b22b21ff47eb934b0dda1d5a395c4f101e61a348a280b108ca1cac37687cb0eaf068c4fc824d15511cae27880f30d1a45140d1836114fd1bc628e859b82d651748d141a3834603cc346825106b6166c8d690da8b37166c07980b109e2119412886850b621bc43768a068de303cc12885b10d0a0ffc3768bd88b37197c1ac81a301e61a3430b9053101e1bd412890db0b62166a36ac1410362422c18c465f81e602c427886ed08c9068e07980b109e2119437681a301e61a1412885b11655166e3428b2a83470d6c07984f101621194376859b01e613c434682510b62451458180f309e219bc34682510bf646bc2d8831f0a3a02c423282d30caa068c11389cb054a0d9ca6341a395a6185443f887b0d1a1b4440a872b101e3fac408879b102617ec355857f0f460fdc1fe83f90a32402c0ae8af503460ce49e882bf057a16e497e86f08b3703cc27882510b620d2c05884650dda2542278c68704a203cc27885b115c913c605886ed08131a1c56f438d8d0e29ea126c35d049906a63438adc834f197c59b40b18162069c0d485490d0a1a1c28e8afd10c6219489c41a98162069c0d482d18d0a1a1c574424d81e61a34327935f06c241dc18f8acd239e0784a03822109e21b520d4c0f30d1a0944343866f0bf645648d787fd06ba3f5ca3091a513a5069e0d480b1034e469416880f30d1a1354128868505a619bc12686d1102220543be879b0dee)))) (q (q (q (ReplayFast.packedGroup 6 0x41a42ef85e920160dda030c5df0bd2018410b82fb05ee402c8348c6119fa0dde1478197033a325c9ab8c7a86eb0e0464b41ed879a341a030ccc306ea018468741e7863e4aca030c2f919fa1d040f38061027604fc64b8d0b26624bfc6838027266a163c61281ed01b2491a0f3c2f919fa1d0401b858706ee08145ed900703ce06e465880412566086c0ec915519de3ff461280c701860eda7fec0510b0616144828c7b06562a142c78d070e4712dc1e841e7a4ba079c612826501790ede60191f119a50dde10280c100962f6c37e43759986012c3a08723006e196c33486610b06194c6308311026603ac094849306ea334c100837700f603047fe90fb0dfa30946838269076e47f21bbd02306ee30940ca8c969ffb196c33486610b06194c03d80c101ba43ec7fe86fca0470ddc64b818f221e31ea805c21d05ee41a417d827d19fa31840d08c24a00f012c10286fc9ffb34241eb8d0697b70f4c5ed83db1fef2d0c6834fdd8cd2194c17592109fb315e46854fd1818a034460e4b978bd2175c5cb4abd807e2af27c1c58316522f745f14c3d8b42167c59449b5936a063c0c88c12958b09049394a77a5e232524dacc570336305a4ccc03f0b0e161404980f9006525a61129094834f19a42c38653034e0ba417591f11369250e4a18ac5133229da3d6c669034e194c4b44111a3f613843d68717022230f2769ced31a252f9e5f38c989eef0f9c1f28d1c9e53161494e4ed38b1e331a62ac5850a560eba5f3c58f19192f862fd867926ba45625edc3e107ce342a5eac5830b0a0f325e7c243048a32a25e5cc031812116c5f74bc1a54e30e2531ca6319b12bb62f4866915d908662c38218943b323c11f8c92928728744a14bbb8bd2175c8254a1d869a0d2c50e4bb78b0a0eba53fca7f17992eae5fa8c8f0482322a5d3c25f03b12e961348c8c9747315460a819518dd2e5e0548260971f322c64882d719252e2610a906897034b5c1a6817b195a33441208bfe96db336c65c824118152d7e104820d19512d5e1cd848c968f32fc2c78ce483e307c410f4b438b06161425783ce967714945754b37966e2c7a4efc47b13bd2cde2c1943d16612bb69b7906695c7196c33485830b0e0c2c13d9216958f4ac46454abd82f605bc87a4aa3a5a2324a54cc6690ca60baa53fcb090a422c52501c5870b0a280a36ac0d10da929d60a190c885bf0aec1a482de94c730fc22d8cd2940f175c329817f0d9101d603a806f0cb6199c33486610ca605f40b990f894074a2c83049df87e24d6a4e9c65b0cd209fc13e8308936b03dc87a4219843207623bbc777191d26c665c85891a1926be33385850ca60fc424583ae9323325c6018c7b019604ec8654969a4ce02a482d4909a51e0c22483ccb30b12341a482c0ff25dd240616c82db1e5123fe1f98432914b229458848c594ea298c2d08a6a914b11945c04869852e2642431c465162100c601881f70799214e346851f0cea068c126927e907b0b347fe4839887a456a416c64f0caa1e8a40bcfc71c12102c7e047db88961a8c26147cb80d601bc27a84f70d36110c3d147c18c2a52ea3ddc6210d3250723d1c05100aa130a3c0c6a3059619b23b6c05508961ad433691ab0b0a416c03a83cc8e270d6c8e48fed1fe91bee02a933a8df3517c2f192788da702d43b646cf8296476a2c5c8110ec6204c3a487d10bfa089415d83470cfe073412382df04960b842c583e1041e40e2347c15d208902de03387010ef61c4c05b83c08d0f0d2c11283590c2e1262323d07d0c8e428a342c0b103aa4daa32fc0b9223e46622e6c2691da511060c88df0867310f440b84410672203c2e690528c8b0fac1e746118c7e1b02204c6970811101605886b50bce1014a17451b8d6a50c428d44ffa0c21ad428a8519080610142a282cd0d3a19b2278c57f28f5133637d8336893f0ac43d1836702f60e2224cc6cf093218fc9094499a0a618ec36744678bee1b021cec2290739109e058926e8813184481f43ff8c1e41fa1cfc3fb09fd0e76312909a86e3023401942d18d6a5012128c1a31796131c5d341a78162010401f82ec81e70da49a940b184a203cc0d380b1073a0b4c337837105a10e7612880f30b421a142668b24871b16c48998bd886e310e434884cb0ed6149440188070efa1ea43cd86f70b6e535424f93d10b72482a058c0f3034e02c4168c37108c902c605886e5073e1a1c2a482d1071a0e7427680f3034e135412882d30cde193c1ff85250ed6200c403877d0dee16dca6a831f159a4d4c9cc94cb0b6216e446289ef1546482c1ab8f7687ff03cc12886850b622e921cfc2d1071a0e7407982510f960ffc2d080f3174609421cec39f073a03cc12886850f9616842d88be0873f0e7405880f304a21a1431092790b621b945de439d8162193ca3e825101e6069c3b588070dee168429280b109aa0b4c337864f08120e7c7e585e30c3a42fc542842728be05741ce85b114090e761ab839c884f16c45db439f8a76154c5a3841b073d1026a3585b1073f1b945db439d844e149498e438d86d202c2168c0b106d2069c07984d5071a4424a22907d0f8a440c069841b087619bc28f84090efa118c09d82510cbe117c1ce839f05a21a3c23384270df201341e187890b721bca213c0b10d0a1b9418f8be1179e281a1c6c409034e03cc12882d30cde) (ReplayFast.packedGroup 6 0x341c3918c60876f207464b83b702ba20740aa8188903b06dc03147ad960e0584545415580c6156c6874063801e311c68788e500c6342c3d684b71a0e01341ec881d02ee05f40c08c7b19de325c6018143006a032c0aa92e30e161c041088ce305ca233e17d8ca6903b003c62387ad01ee051c47280630ef200fc33386531a1a121c5018bda8f5b239403187790cce175c3298c610f5a2074686848717851de632d866700a2015425f406391ca343c2558c610ef2018c0298cc311ca343c2558c610f5a34349508d07001e311c2f386670bae160c329816f0a321b242c788ce80c7239468784ab18c21eb4686800f188e175c329881d19a6047c4c88c9702f6300c9698cef0d92018c67ec955294225324c8c8e51a1e12ac4c84cd391ca343c2558c61103a1eb46868cb18bae194c5e14bdb8bae04841878afc97ab175c32986c891cb003c623939918c21eb4472906102de1de2472c53f1a1d233e46788e50a42240a5e1c6c915f9264639b8c608f5b003c3d68c46903b003c623803f14061eb60be87798e6e325a3bac04f23511d9631b923a8e83054c1f984f48e6f003c623818f032a31ec18c8c248c8b160c5e144df81ee416a1e7c0f725fd0dde1bc87ac8633013c4cc41ed8b0616143224155847a018e122824319620864669406189b6068c26f400f801e0184671810b041a08246698fdd1961003e0078d0900c2338c09e806318c203ac0aa810d03da03545718cd283db03ac0248d0900c2338c09e80370b06161438a871b0e4242341e983d71a0e0f3c249812880c7003c684806119c604f401b805103da0c6438d837700c6309402386fd0e6e1d0465882db2606043463d80e90026073c1b8899118050dc62c38585007a0dc23a0c00f1a120ddc0f6806100c6309408586690ca60bac030810b1fba334c0238ce3027a00dc2c382f103ba330c11e929e80c70c6438d805100c2338c09e8741196201044828c7b01da018c086474186321c6c3a08cd3001e34241bb81ed00a20184671813d006e0b6c981810d18f6001c00989050dfa00f439b8c030482073a3a0c06119c6042c7ee8cb1260631ec4e9937e86ef03540698cd3070e325a18cc00f1a121cec18c80d501921d046698c2519860dd610a835384fa41a218cc00f1a1207b40308ce3027a00dc2ef85d7211a013402580471a0e330c612831901020fb48348d0b04fa1a9466986390c562ca218cc037001e34240f6806119c604f4846804d17aa341a0f6c3d307c60f5c7fb8d0a801f01840078c7b01da338c0aa91bc8113022406680a082ab01840318ce2801f0184671806300c2042c3348653001e300c0aa8cb105da33bc9698245123905560078061021617a42eb85871fba0c6412f81dc801f003c0b88c96801f003c0628778801f01846718211001e018e16c8cee801f0184671813d02aa0dd467e81b103da1c2c3ba875b06ee0df4030810b0cd2194c1768cb119c604f43338cd30eca003c60181791a1a123c677823f06a61494490400f806e09040509223103a003c03186fc8ecb17a42eb825a86ef018408585871fba334c18c81dd05e208f48738cc3053a0994134911f18490c66030810b153107b6030831919c505560308ce30e62055465881ed05a60dda0f6c06119c6042c7ee8cd3041a04f401b85830b0e16140ed8081246207b21bbc06119c6042c0aa8cb11fba334c106873106331d9409e831882ab1cc43b2813d04120b6c18c406186ee05540308c9706f233f41bac1990ef101861ba8cd302aa0ddc03090b702e233bc6018243019a02840438779a70630921bac15500c21c5c2c38375180600f404691f1196233bc16e8171192e04ec08680e901d6416c0288c6086eb018485b83750ef2309404380a1047a08644c88cb08ef30dd43bc80611ffa32c41c08c970276488c4c8c24519dd0dd606583748ef30b4c9598990843b09fc88f4155843a325c03090b718f6055460187790702334a3bcc0cd17b64b8210ecc7b02763f620aacc7b0ef2087466981551fb333bc07680610e2e043416982dd256632c20aac15506ee038401e80610e6e04fc0998d0b18c20fcc80a90b51986086c6588cef047e330210ec377007a03b40308717043a3f64086813f0266342c63083f321693f662c391f1132332c416e8cee8ef3325c63d83b7a4320644612437780c21cdc01b83771986012c3a083b719a608043bc8c9702763f641328269184a4b0c811877906ee330c1db8cd30402012c967803718062f6c4c85023876e334c1bb8cc3006e012c03087370e8208043bc8c9702763f641348c2504ca44627eccd090c564b3c1504779876e334c030873706ee330c3a08717216e042c33386532046300c0b88c7b140e05fc686848f20c21de47ec8afca04702945edc587047a09049068cb0876f018439b837719861d0485b83b7184a408c6018087014208f410c8bdb1961408e2c391f119620ddc66180610e6e1c5c67782dd198208f49f2808d18f603b4086813b06e90ede030873706ee330c3a08ffd076d402e16e810c9ffb013c10e8061216e161c02092b303b247c4169823d1806488c970813318f6241463043b780c21cdc1bb8cc319620edc6018bdb99de091466043b7a4120edc67747419a12161c06a80c9019e334c6128c0323e248246778cb1076f08f4660437785ee33f417d8c61042e)) (q (ReplayFast.packedGroup 6 0x199c2c292d306e346041d740d98cce19a42c3865323020ba49ad808103b102be2b1817b0542199c2f485d70b0e0e1c12f80af03b20774040918126b502be1c381b70cb6194c2eb85630d9205ec0a78043009e280c06c85df0cd20ba41a883ef010607f41b886df015e1bba1b8d4c308650d462ef85d70c7203c2150c0d913be02ec04580930315061664086a518e904b605b800f1e52177c2eb858702fa40840408387070a2a6431c81db021b4b5c078c583025901d605b8075001e0a8421292a31e5230ac60885df0cd2175c3298387070a30841758639183e0b6453640b7801e01d460b8f29016e322c1058039009e010c2ef85e90bae160c64d83e5021a277c64e8185191e1ddc31c80f101aa0d449c28c5701ee416c0458bab04ba262c17d858522fe2f9a1a8c0d513be32743cb82ad193e152c21442ad8b0a4b220c2c10d1936013c02185870b0a06140678bf5011600cc07b838315c5061605b8375021a323402589df193a326c1f28c8b041600e42c28185211a1ec41c18c91075e115424083a10a96327a0c2c9df193a05141c18c90821b326c1f28c39021a2fd40678185055a04f409f8c9129663272156c0b719160dd464681b90096082c01c85850dfa1c5c1568c6f077e4872156c375191a036c0499256830b326c0868bf5019e30e41f280b71916082c01c804f0086177c2f485d70eee18e45d5825d105606144828c570b0a0efc1bd418590562fd461c8c6f25c21c2c0c2870125460ab2086cc390b0a043409f85a51939043602785850b0e010c045803301d230e464d80b71916082c1a880d5191e0dd464681b906e2043438d873b039e08f4904437187064a4a06bcc8b06ea32340dc80e90116035c61c924919261c54805435186a2013c2c285870086022c01980e91872326c1f280b71916082c1a9c3af08aa1c0a1a8c585009a45fc64c40b786a202dc2b140f199221a9407840b786a202dc6488f290b0e277c18c8c9d0d4a03c48f8818886a302dc6488f290b0a4a8c64e86a501e24b247ee40f18bbe175c3bb8639165102de7948c9b07ca161c2c2821b25660b940ec82d3187200dc3888c9d027e158c05b91f1075e0eac647845507d20d4406a820f193201348b740b7806e08f41f285e90bae2fd412f80cf2446401c1a98c8c815f02ec05e808504ca1b942a18c0d19762b1466e4075801e01d405b800f01e24d6c1f78081015e003c15085df0bae0e149a785830b0e2a640ed92d7025b42e461e8a650b62299a078c00f015e03c4150858320620dc433386530e22122c2ae817318aa05fc29f85832062199c32d84bf0ef202bc021812d21e91c462c285a587e20eaa078cf29001d02de2c190311932102c0784075801e160c05b80752062326203ac00f0b0a4a7403a43cf85b2044a03ac00f015e0a8403a817f0ac50bb65ad895d06962a4a03ac0af076e312417680c9008e010c2c28c05010e0eac2b1806f01020fc468a813f00ea05cc87a8c7d15da03a41d784550a664874388871b047a1c3405042ed8b0603be8188d12816f02bc00780ef01e202dc150c17d084902de79483b30bbe02bc2f4858306fe33fc05b82a11da6331c149826d13b10a8617d81a118c902de67f8c4b006e0f6c2ef80af008e17a46738211027a0bb466b828f25ba09ac05b82a10b3e275a176cce7189619a42c186531fba32d417682db147628e42d08a3e878316141dfc455075d0dee099949486ef067c1bd8c0081e3161494e8c9a81df0ecc023800f0cb6199c2c180c907ae0ddc1e78c9f254632745db8455090203bc61c8c57097e04fc24a9495167a169459f40ef879e003c1bb8c9f07664a8c64e858301de2d545f382fb19221a945ac40ef801e0ddc1e78c9f090230e42998455254632745f580c9008e160c0778b5d0b422d8a077c13f006e0f5c33c915917c2200c105930900ce005407880ef0ef60f049ff83be879f0f3c007481d9a4e1254634473786961b1a1e7c5e7015e032402380430bd219a42eb85870b0a194c1e78425254605cc0be809d20ce0ebc1d5853300de020403a803301d21c44969873704bd1c4622a86690b0e0764907881d0e2232b465b85652612233c96b47118e2233d41059308903b2fbc6218c3b048a15943c6c961069224d239bc38105d50f3e0bf873686ef0ecc05783d7001e14741e7842506ed1cde0bd85628e230b742b2ca1314820d2c48f45638cce161432983af07560fc424544258b0a0ebc1d5806f135e045c55e437798de0ddc064858517ea0eac04380a307e21c4464e878d0a9610921bbc51d0086175c2c385850ca6018c62b86c906ee229c94581a11946325432d86670dba150c2a38561097d0dde0318c5702ea30e406485870b0a158c94583770a46148491294370849158e2c1805317ce227a1bbcc9300c6315c44c936f151e0d2c1a481a112b228d41bb8c94879f147433385e702ba14642f4866920ce29e40b08aca876f160c81843719a46102c68c41558292476a031c05101fe0dc2007cd0f076e31ec0078c2502aa018c2b1930f192e0654630400f879e3184027800f188e26642b243cf801e311c0aa83cf1a1d1c8e1f68b428acb31ec40e818f192d05560aa80630aca343a0aacd0b103a325c0aa80630a92003c62385830b0a34242be83e301a60edc63d831902ea309460193410e221e34212840b0e6e) (ReplayFast.packedGroup 6 0x31490c81a7184e0e2c076858723e230642c4803d00be0304028814d0106085460d858f071a1e141d28455261a30c21c6c1b900ba4be21a9c05305ef42ac57141a78b06161491c40ef84fe02e2076c38d24323f42007c1fd041e082c0774003801e1c4400140af87ae423203ac27f258500360898717263d000e2c1858701da000c0fe8075001a083c10281d919b233248f8837505ee4d9c0fd4075800603b40078f2900ea161c2c2820f0416069c1d783ab08aa0fa410e82f705f602bc8f88cd718b633542a8849500c908762c392c123e2329a0d3c003041603b40fe820f070603be2f485d70b0e2e9c65440af995e065c62c401581b60872006c20b196d000e00780af0b0a4b2400180ef1a2a003403a800f1e5234740698c51189a00dc91883a0801b000c00780af1e523ddc03a85831a560054604800d10024cbc25b84550902319c3d792bc801b03b4189801506a6000c604800f1e523ddc1568075001e02bc7948d1d01a616141d784550902314495e86fd216e1c0c00680a2802b01d400780af1e52000c68e80d301da3ddc2c292c918a24af41d783ab08aa0fa415683c102f24bb2001c0ed001e3ca403a80030aa20054068838319ad005603a80030aa203b400780af1e523ddc07782ad028616141db80370dfa019c38b877b075e11540d383c125da00540bc8c06802b344c9cd87af002a31941e182fb1da5137625f853e876f01d4001800f015e3ca42c292c9257904469a286fc800703b400780af1e523ddc07782ad00ea050c1898585075e0eac22a848100fe0edc00183530f66124c08892bb23b630dc0c982f91889044622a930a800702bc0078f291eee03bc1db8585075601bc1d7848108aa03b403a81430086160c0bc852f0a662bb49858c371886137400188e910b2237447083490656168408882f7188913761568a74876f003c794807501a603441df92cd19ae4b0c152920887431cc40d8807486a700dc01c80350b4a2fba156c79705f6318a0d3c49300ea050c0078f291a26013424a8c650296476c63f83c10ac6312a077c3b7001d03b600780af034e03bc03a83a11e523ddc2c282ad08aa12040768ce919ce2ff4620855101a600dc1d583e919ca01343d986fd092a1c5c62e931100c631d2076c0af001e0ab42408455034e03bc03a83a11e523ddc297835309ba34746268c0901a605e438180ed1901137633486530d4a2c442a892bd19e60bac16c8a2e86a7003c2c280af07560fa47948075009a3454689855106a50f060768702855b2edc00741a78cb617a433485d70b06161c0fe820f0422082c1028ccf195632fc0ed81d91fba014c1ba92f502ee069a077c00f1e520ab40778075019600d41d08f77076e4ce467242ad81de003c0578585055a0d4c9648c4c86a71a941a9800e855b03bc03a83a1001e02bc7948f77076e0ab43528353976e14bc58842ad86a63452077c0750742003c7948f770b0634ac15692bd01de33a410883531a2a200499784b708aa1ebc6334353842201d40658035001e161c02692310dfa1c2c38b8bb708aa4e6c089937d001a0b4c65b9343014103be03a800f015e3ca415692bd1a561524065803507423ddc2a88ce70d4a0844077850706a6344c02680670f1e0f0426e8645892614fa1a9c075001e160c400932f096e11543d78c6481df01d40078f290196160c97680ef01da16140268352855b003c15680ae8b4b2fdc1728bfc8acb08441058ce705ca32d22b1c493092a4e6463244df80a2137a14ec1b10e660a72057c00f1e5202ba212d2d303b90e3606880cb17f50dc60a1813518cd02de0c78bf2815f01d400792a91eee1cec1b880af077e02dc6158c19084a191205bc075001e1cec1b885630086199c2c280b7028604d45ea8d1d196e319c028902107d20ebc68a9181081633d457682ed143e07343c640b780ea003c39d8371015e0efc05b8f770aca0e34105820f070632a21c6c00f0e760dc41c6804700ea4aa4864438d80720e342d2817518e119160a180390c89158e0218585075e0eac2b1806f022e2e5c82d4797809a012c66240d9903a345a057c00f0b0a0ebc02780750356003c02186670ca6122c08b8319015e416a05bc00f0e760dc405b80d88e77020481043718cce161c2c2837103b5036603a83bf07423ddc954800f01b2307c60c821100724324212c04d076e309a06cc42500ea0efc1d08f770aca036439d879718e20b5c63b47979eee01d41d083bf084a4aa42b2873b008e05d42d294c08e77011c63a8cab041605d401c86fd17fa42dc9a043a1828606160a08ce881b3011c2128075077e194c7bb92a9001e010c2f485d70b0a15940c281750d92098406c83ab00de0fa49b785a50742191610590c8874332d465983a11959169601c803517ed15960c88074885307f48348ca6830b011c63a818518e2084401c9036884b158c00743bf81a64ba21d0c40b0ac90e3601b8039187502de0079021016e26ba150cb7b0b422de2096cb1108ca290a05bc00f0b0a0ebc18c80750356013c2c28587001e010c08b8033015f022c0c44075801e160c05b8075025a0e14818804f0542158c0bd83a10bae194c36480431406177c2c1858701b207741c381b706fe02bc81083ef0c721bbc1df8f8317b20e349fc43bf836e160c5c083bf165226342cf8988877f2f24a5086448743))) (q (q (ReplayFast.packedGroup 6 0x487c0258e7d248600246368c6b016e08f41298e911cf60b5c0e740b784fa4bdc2c9936c811740ec237847d0cd901d610686d480bb3edc2058fb28027018c001839b0cce19a42c386530026017462b817f02f605c46348c35091e042462f845d01da304c0638c5b23e23164806858925b1017e352831a80bb004c03185e70cce17a433485d70b0e194c02e817b02ea06046378c9f0d921464649906700be47c40458c9b0192305c0768117022a02dc545832b00ea325205bc0b707062e3a05bca250a462882045c063002601740bd805f02ea03bc2c391f100060e6c0bd8ac70cd205d42f490671926175c32981810d92160c1ba80ed034e2f9c08a8a8514b60d245e9405f802601740ba806302f619a42f490670cce179c0c085190bae194c3648c9f0006196c64780c701aa305c64d80ed022e04540458457193a017c2eb86530d92327c2f4825b1916287417b89648117324c2f485d70116096c6458a1d124225b41a489368117196c334805f85ca0bc4186405d8026018c001839b0cce194c02e817102f230e464f848f08ba017c64780c72432305a02fc063192630e40098003073619a42c3865323e2322c177808a80bb004c03186670cd2042407680ef0cce19a4084805d0026179c0bf8a070a32017c06481ed0aee02dc0cd8c82816f000c1cd86530cce123c57e405f8cd217a483386670bce05fc28c80030736194c2478a0701da161c6088c2d00be47c460e92dd0aee2bf202fc00301da05fc616845d1842281c01e86690b0e1614329900d04f6306202ec013007a000c1cd86670bd219a42c385850ca6123402f91f100ba035c084827f140e403483380b7185630446108c1908b609ee16e8845142a2924019834b0152251a05bc6690026017c02e80d704fe199c0bf86530b0e47c480680030736123406481ed016e313465b8cf51a4e162416e92aa83db066c63f40b78b0e004c8f8866700060e6c329848d04f607b405b8c4f18764aec22b8b68816f000c1cd845b016e33c4659890725b102de07580b684ff018c077c9b518dd035e2c391f10cce000c1cd8653091a018c3348171193a30e46458c9305de116c045c2dd158e291202ec587002647c4031805b00ba199c33480ed021205c406b405f80c6017c6478c9d187203540758c9b034e02dc64c405f8026179c333866902fe05c45038519021203b402f808b1856125413f408b892603240638cd719b207b424a8cd480bf017c077827f0192031c66b827b011509fe60e8c2704fe4b72077c66700be196c1d984bf0116031c60880eb016e30aa076c03d0b0e16143ba40b780b6000c22d92368117199c001839b0ca6123466c8c3f14c6336c07587fb16de14845b2401380c6016c001839b0cce194c04580cd01da03bc13d81ed002633546478c5b19b2125489780b702fa30fc53180eb246d02de00180b719b5004e571808b0186018c00983750702305a009cae301de03b413d81ed00c6016c02f805d00060d4c1c08c9d191a2f9c64c838b092a0f0c393878b00264be21a9cae300c60e0462b427b8cb6199c13d84be81df03bc04540ed811603b4077c0cf00c6326c066838719ad03b69cb83f301da022c06680630182323c31b843281db022c03180ed01de15dc17bc55f194503be06780630af2326a076c08b019e018c32d866701da12fc25e81a70ad2326a076c08b019a030c03180030736199c32980ef05ee0ddc1a98c570ace15c494880ed18d10dde2c18c9d185633642b38375252247ec5794353819a030c03185830af6305c6478c9906ea12545f38af285ef03bc04580cf00c6326c6328d131a3a125417b855d1a450bde68e80030736199c3298d1f01db121c05bc45715b5022e5f8808b180a03b4606806317ea03042b38c0701922fb488780b717e509fe0f6827b87d64ab2077c5830b0a0f42076c08b180a018c5fa80030736179c333865301da05f40b78c0b0a3232c424392a1181903b60458c050b0616141e8866700060e6c329808b180a3034950848d17e2018c5fa865b0cd2175c32980b717e605cc60586c915fa05940b4876c816f03040ce819b18022fb40d38c07017a035413f8bfa8117022c5f880b7180e03545fd8bef01d6018c5fa805d07023f745fe92d724a502de0318bf50116017c5f88bef01d60ecc001839b0cb6199c32993971796302424684bf092a2dac90d408b8116301c06a8bfb00c60e1c5fa408b80c62fd40458bed018e2fec0b7837717e5022e0318bf507660304606804f007e196c333856702fa10b450183f309b9018e06580c500c64b345f6808b17e24e0c05b408b8196018c07692cd018a2fb41ba8bf9034e30142c780ef009e241404540ef8006160c02088ed0b122fda045c0cb00c62fcc03180cb01da03145f692cd0116064c600408b84fe4412031c0ed01a6030403183bf009e022c1ba8cf3198e09ec17b8c7f01de064c67f42f78b0e47c465a928d1896330411e80ac84f7034c031858701da47c465a83bf06ea331c0dc808b00ba0304924873480c7161c07680c50b06486417b827b18460d4c031819318290d4e611819718250bde062921905ee069c613800301da161c8f88c190b12306c2c783831856160c60f86a517a10bde0629219034e309c00180ed0b0e47c460c8589007a03042c183f3071a0d4c60d858f11de0bda1c6c3f30006) (ReplayFast.packedGroup 6 0x43ca3d7c03121e91e3e01890a08f1b00c43fa478b806242a2260c03109811e16018905a8f0300c480a4033806200ca041c03101051dee121903c8eeb090c11f8d34880f090c11f8d548137026c20347718cce525c001476d8d66518a3b1c6250c4207ea3b0c03107e6427a3aac54910a502be02680ae86731a5419c41a986ae06a23a9c67b220d137602684dc8e6f17fc39b473b8bc6165a39ac5870f0117f61a385fc81e71a74079439d86d60e72114c36b04510c8605883208e6702c48bb472981624582393c0b126d51c46058926685df02c417742eb81620baa344c0b10d11002602480088d331a643a946d58326506233fc36b290919ce06593148cbb068c5b9461386ba41d22fec67f0ec115de33e87d6845308a484c407380161c2c0518005002201ca057c0d3015d143637a8feb057649842e3833080db00c40b5850d2255007e4368861003e106c440802390ea015402988890b42512c43c401f90c2007c05a8576803f0094027806f003e0eac6fa401f809e380c2a2801f10ea013c614802300da025c0ed85891b7515c602980510ae116963278655097d15de2bb88348ad3050c0a086a68abb0dfc183401f8a86225c2ae88cd1136410c1fd85690ac6169483c880f20c6007c02a8051032a0086750840b1d45007e4668021003e013c0288d93031e3674281816d086e10f445f882d23dd169602780510b2706640cb8d928ad30154029804f070e0dfc7d1828906ba20ea2aec56900a601442ae804f00a2226445385211c123a9c0ca81a11e220dfc7d745698dd215a42bdc8a3114216c444e457780a6013c0288367060e0e0c144456980a601442aec55d0ad2158c2b8c37f070a0c1a2b4c04f00a2153c2b3ce03032a3a8a2b1c055009e3c2c6d8840b1e09157e2a58f0a8abb015402788168a4f2d143aa94be890702c4241903a8a03052c08192208113090c04444dd87b60e32088c035022112662c4845b148912061038267267911a61ee803b01a6050437e44618d46150c25c445d860e462418543e98d1a1a4c5dc43d18ce219ec5bb43bf87e61d921dbc0cb26550ebe13582691e850b866eb8dc904ce37ba16fc5f904460a5c123424b868e089415d81cd0cfe17f440288030ffa1f443a4876320063f94123824b05be0b8419b83e1041a04f41e042e981620ba21d0c135028236121c6c03923c90dee234863d08c10dde3b8909d0f7e202428085c50d890c76301825904be06fc0ed428380620144808426f8cf6148c88b93c280e700ec1ee912880e3368c1368ed080bb35d4716826d1c6900c6018887d063a2212021c5f728e901060cc81a11cc900fe34e836f21a100c63728031112500f602e8df680630e8401e8b2911ee00c42cf88fc80630ddc01f803d0062213c30192e7045a217ca5888b505760e341ac88f70cfe15fc1d08b290bca08849f782950c2e1aac0209055102620449fe87eb0d3e10e4463404186ee00fc01e860325ce08b442f838d06b20e8459485e504424fbc14a86170d164ff44098766807f20841c683a1007e00f414b8b28807f00c401e884f007a20bc1c683a1007a23dc038828300e60adc01f8041039a389478b82d91e2a0de41bd403d86ee09bc01e8603101900f6137803d00860c762d88870808701c41d0828300e60adc018838d008223c4425882906c207341bd403d84de0e84018838d007a0104021829527de0ebc478884b10520d840e6835d063a090c6a843af852a4fbc1c68297076d09be018838d075e09bc14a829727de0eda1d7c68d06ee0e841c6803f007a23c442e884b0afe19cc1ac82bb074a47a41a3880f10523faca588ff5116205749df818b0a5a2342137c37700620e3430b83af0c064b9c11085e50b62216c1ac928910261d4413781e10b4e23b43508596875f0ebc1dbc5b110490ebe1c685b110b621241ac897886ef0ddc44643a5857642b21d0c3770dd222321bdc35d1e310dde1c6835d06ee0dec3f9438d850620ca1bbc283007a01041bb803110fa20cc420882107420d641c643a190e217ec1418833007a01049ce838d8f8621421bbc03106ed0e061a5849886ef21047f887fd1fae0a0c442837710650dee7f586f500620a0c419884106ea3fc4428935f10410dde34691c886eb0d648e143539c46394c2a88e54863701241bd42f786b63c92143c4450a4e1462141c871110a48bc2d0887684ff0124889427d8afe42f213dc2431e3509562fb86c484a7424c2e8872883db066c73941cf8cd6123a077c64f0cba123a06bcead22ea39a205cc5f70c2502de2ff8968812f1a8c05882c105a101661ad82bb06924e42018c0b10582516a004d24300b2012c73e8009204a39ec2c48872801300c49218601012e0fac0048ea2812f00c430080471b26025c75180dd085d025e01886010013002443f40599d3a015e1f493748063011c6c9804b1cfa490c6368c6b00ae01ec0188283050e17c491790ee8063011c6c9805700f201ec0258e7d248631b4018804722ae364a018c03103f6409c04b80be80af011c6c9804b1cfa490c636805700b10026004862b1d05016605c802b0052025404b902728360f3202bc0471b26012c73e8c6d18d643f405d4009809639f40238d9318d631b492180b70c4e012c73e80471b2609f410a80db056e00241c18e8c801309546a280471b2608f4002805700b2)) (q (ReplayFast.packedGroup 6 0x385a38ec4170c5629b2211d01b063639b202dc05b00e708441058ec680b7105c80d807300b6108c5bd4073882e406c5478ac50e3a0c6c0398e6a96f7351c76480cf00e5108e06784231a9616245854b7380a608540414b6f96de39d416e8e8496df0b6416d8e7696d7376c0cb8d8496d3189c51fc95d16210f3e1e792c2874f0e9c385477f947e360c53381970dba373a1d3c77f074d2d9618d8b59008e35fa5aec31b16b2011c6c64b59806e4b2a5aace61032e3aea520c62714822d0ea368b10967f00a459ec02d02d92bb610186fe958b04f409d81331ccd11a60ca819908d23a1a2dac01b02d916ae2de85b50b562f42547ce1d203638647058d3d1c3604dc5474937926a24dc0cc81971af92af60cd8e80951f08440394a35946a032c0698d5c946b35240678eda818728d46d180c31a9129d653a8a8f019e03246994a8f9a9a030c6d54a758196034c0628d3a94db3b6c73283e50635299e0ca8dd894cb050409a8e0c94c73db42a78f668db31acc09786d90d3a40ca524d1712585291690091ff1ba529064ae85b129351da63b48f631ed11da62a8854d1ec902863b480a11add13766c084dd1b1528fe02081951cfd28d606580c51a6d285e41083988bc317847084a159eae2712509c0c71b55281e302884e94070cac45a46d98d6604bc36c925a93af39240cb8e10935f253c2d8859f1319029612080a49333011c6c54991848222fa43ec0c7019a34ca3f4c1951c251da60ca81991c1d003609d800c8e3b35046a5866387c20c6a1ebc1b5086a51a41eb45e19c2a067472440a1832e35da002d0b7000a02822ecc26704d635ca1ebc3f309190f3e1c4836b0ddd02be09e92510225005600a83cf0d6a1ac42a48d2518a615442a78d2d132234c200ac3cf015e152400a8d250aa234b41e0837918da065c682401599da0f3c05785491a4a15446968015078231b200accfb05b204ec43e8197032a063c38e8d05186632243b480152026337a1e7c9d719490f061f684af029a13d2057c0af1406275c35a86b10a9232946928d1b0a9e01341eb8d3107820e0c676814104220f3a1e0cd251a360f5c02686630cb2337c2ec8ced02b213dc96f84f518a6130c09d83c104020bec66645d99a360f5c02686b50d6208340a083cf8a6a0f06069845508ee11cc6298d11078201cc6448179181d02be2f086b30bb21ac42a489af1406152405784e5133102be2a489d714060e0c1f887e9194a3494688854f007634c46768141042202bc38d838319da13b422a847719f60f3c6294a0393ae329469285511a59266650186b50d622662501c6b50d6214d24ebc549070e275a4efc2130105275e35985e10bb21ac44d7c6390ddd266e191808293332bf4698499188ee14d24c4c20f0422081479c496d85b20b7478f4469808e350c7498e95010e084499690b708d11d7ea08832b0e3a1d7c1a7482d859220b23aac43b0ea925a64318b7c90bb10ec42e495d9652106c56a49598d3e12fa218c431297524de72f8ead032a366a49ac935033e064c0ce8d7e926b035c0c8818f1b1107b63ba81ed031e364a3baceb103da36c2308c7751b9a34dc1228db28b9f04f438145c98b92173a198c34b044a17fc3088330924302c42c186a124d90e0611283808d0f17fc3434911837e075a482c0e107de10b247ec69b0dbe189488c48f7a4b649ea0f6c19103d923c603e942c91df1d448ea48ed9b2e3aa40ca8e5a91d30ef432687a7208d23966d58ed504d23b6a470c359138d13861f184e091bb1b2c2a18fa291a301440298306919f1f142aa48a7880e229a13dcd6504f608fc1228d5e84f709ec6ab48c7848a22fe2c4894e856f01ec04082b6916b2a1c458ca81083629e2453cf270482358a3bac7751b6a090469c42a9807600e401a8d5285174a140ef82a9051515ae2b594429147398c0ca8d9c9143204483645c18b120f842e04285850a43c42f8489f86ba244244ec35d1335226e7928f6f05b638fa44cc35b06691f361ad81610f990b1616281d8880b100c20247ff8aae1ffc36244878cda121c1cd800291271774248462386c241dc18f936902ee1cca29cce4505b63caa1b6c6ad20990d061a08fd485270a4c3708b1e85271b841498b30868317748e742938dd21b8429c41eb8c4608cc1b681f906823f4c0498292802f005c0f5488d924a0d2c50b427d857609f2442d499091521f607592e48a1b0d2428648778a5a45a22e5c0d30d4e15a48ae45c98b9617247b04871a47e4cb242fc053037a203242ed1410c75216e31d86d120f61efc8ec485985820ba2277c15308f613ba31dc81520f620543b3863b0c2a2b4a31dc6e9102a477431d907b0c2a2d8a31dc81523ba201c29090790da241ec31d85c30d7e2d8a429c10b06260baa428c2132829213e04880ac909707cca2c484981be0ada1bdc03b006e068c1bd44df8a561fea240c03900964a5c24040318062137a422c03115d921060188a02880b00c420246fb80621bea41ec031107913fe01884fe907700c4a4347df80621f7a41ac03129050b3601882cc906700c49d9482f80625032416c031287520a601893b6904b00c4a05482180624f3240ec03127a9203601893b4901300c49d1480180624eaa163c031058d1fee01891388feb00c494547f3806249923ebc03122a5113e018844e8f8700c487b47b18062) (ReplayFast.packedGroup 6 0x471402d808f85e20c1a03ec1db0e7a2e3a033c3571429016e31381cf1016016c0ac8383039e158409486db0dae1b7403e86b308aa189c0338209011e14cc295847708ea09640c191330c0a16a405380930a7e44647f7821720ba03a414c8c630b562d0c31581ad0e06275a053c08f08e6073c2b0805b02b21b5c36d807d08ee060c23584750a660e0c36e80e7014e13d498d82f2811f01f402d81590706073c2b086db0dae1b74047818d0312045c370827909ca14ec17991191fde5312179c3830dae1b74073878106460c44164801b042d09e6237847d02b20a4427a910f014f020435980a705e619b42f485ba814f01bc31382590c0a0c4433482c926ee0b340538403005d082602d8383039e1b5c03e86b308aa082423b847508d611cc3bb846d05e619b2104c05b0706073c2b0807d011e0564094913308aa1f92047c47b0319019e39085b280b7073c36e85610c4e1c540e786dd00fa016c23d847702a6062451a808f0712158409491330b521b7422a9111055216ac104871d1796019c380878708d21c2c6fa86731a7508261048469074108261048999219211a42a78d90841301248648469032e153c6f7408f80fa073c02d847b08ee062451a856102a604a422a8efd011e02868998a40811f3bfc6a68ee51cda1dfc77282091d95016e0e786dd0ac201f48e28183031a11cc51a805b0a66115404784a7264a0632047c3890d66189c899808f01b64dfc87682a50c0a043413c408f811e11a41088b6a811f299423480a1011e29b426e871a80b7115402d8a8f1dca08442114a358182443c53a4999809a2662047c0a1009203ac047471d809a012474f439d944e106c50f42178a7605b20e7c07d073a073c38e86e7070628d423b818308d611d423b862724821acc22a869d06e63f2c2ef842b0cda0bcc2368721148216a44eb9119042d11b680b846c94c7380c0cc8fa8946b0964313924108aa10ac3f28a411686298c45389ae931b16c44c647e58c4e10ac2d98a411db6353476580111dfd1c761bc839c88db16cc38e846c873b1b9c1ce477f826e002a390c0d1146916ce51a80d5019a35321cec07d06d20e742d9847708e60e241df872124820e2422a8b43035e16a452089d72222085a390c45500b63c2a2d9c62706d216cc38ad2d50711198e01b8039006a34fa2d9c3690b660e22017c02b005d16ce1b4839d00fa16cc0c6847b08d2198c8888e028cc749045a1854f1f5e065c75345b3a482290478543cda48229021cec07d073a11dc0c1439d80fa062217fd3f705fe403a1c6c62b16f90c6e5638bab129d0a66001825917f633444638ca8839f11ec239818c80fb471414c86dd0dae1f9403e81c183820bc4188412987da4382047cb430b5202840d6870280fb189c37382990fca05645db838300fa023c05581290f020f4c2729135243248b436e86e708aa073c0ba8ac5126a028410bc13b148216ac5ae831b0cc60b7474741cfa65214fa094c08f05321b7436b807d073a4b0c0e780d6814f01bc1f683110cd60e64166408f8c4e1b9c14c86dd0fca2edc1c186db0dc201f43598455241216cc10b8605011e03040538291092649e42539133079a52340ba816d01d22b14050877f0276043c38a871b0e4204a45338047033229042d4838d1e592b165208ac4879b0f3414c408fa41202b4427808f0b770a3c83445b385321b5c36e807d079a073e0ba8179039e0c421e6d209079916a62d985bb0b522f4259ec81d07111f9614c86dd0fca1b5c03e817502f2108249bd2c301ad1dc632987708fcb486414c83cd8dba035e49b80d6853301f41e6817502f202340779171039e0a641bc92410dbe17942f18fe11792144c0b683230fc92b160518e1d1db6083c211429980fa0f340ba81790532159e07784218616073e32b81ce8533189c5ec8298879f2cf411d42998c4e1b9c370837d079e0a642b38f0a85330f340bc807d02ea189c37386e106fa0f3c0779171238a115450a82990c560e9a14ccf6b23fe388c7798ee1158a0b6414c8a2708422d925e4c449088a51da1e6c3cd06f22f225ecc0e1218518a631488b1142a0a5c4aa947512392f2690c8bc8979704d40a08e8897871a7422e43cd879a2f0a084c1090f090f361be83cd054a4b0c5e4c9370ee90f3631386e1079a2f0e1b48388879b1b9c1be93e5248200ac5e184e50d360f348624bc381be18145e182b711e213d25e1c6b30c4a45c432d884e976f0fcc4ba4ba78d3a29225becebf031e3a8a5b7c62b1dbd29b69128b6e8e3b1c742114a458076034c5be493581a2291206bc0d7126a36540d08e5888db29b470e40a38146291203ec6e700f90a760c781971d790296068829c80fb0e6c001847907e211b4239847b0d660294054818706d201f427a869b13aa489c8f7816c80fb0fc4052836900fa05641c482a5249a015c89981fb060d2dbe5b7811294271a6c9208a1294cb04ec5324a678c563632509d03109850e9e5338e82814b0e6c001847908da11cc23d86b3014a01a405382910d36061c91383a713aa474c0b643a78d360e6c001876d0dba130c1c782cc814b11cc23d87b081470354509401187c216241d380a48017002c5d3803b0e021c2c051801122512e9e385924a972f4ddc0194b8f8b0e19b25c0c2f113112df61ee90c896f708fc4a746639cf2198c79a4a6d8c56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178634f883a8b9f340c6438193194516fe6828193191101068e380411b06065c6d1440188023c422dac5b513c627a429089e08b771b1433d8aa48987453499784c2849f2e0412745b58b6a147c29289fc8b6b27cc2918a008b670f942df446b818a03446eb405b80b611aa2d5c0d3018a380a2d4ce091e220654753455da2d2482227fc34d068e2a2a26ece431c7a0b5c71544a78bea17e44a7446988d23c42236c0dd223d11ae9638b1a850b0a143f643a7874e3b82061c46d0185095e12b8ee0871b0e34235449d8006432452283d51a250e361c68e3105ae3892247c9b5174511ce5d28c1688db034443e40a3926a028a1ebc06f00d613d2170c8ed05c206440c78d8285c3368c0cd8e6483e307c417083d71eb911a6760818f1d4d10ce73881a11b5d0e4600883908843023405644038a0e14d2173c2eb058b0b1417343d784da3cf2084c6690cce04221d7c2c705d50e4637384ec871b11ac16e82d91e290bfe0ea803285f301244cc42f380de01ac279428980f601dc2794261871a095a0dec1bd0ec5095e741818f1d69093e108820f04163c5211acb6f1e11087e040923c842b407464885cf187107c61d782e0839f099c1358da08353050481b40a18bae17a41304095a9362c2a047c5db230d022e2ea849c80b716c42d38b16803b06fc0ee401180b60e1402d857902ae189c04584030886004423b847502fe0f5c1c3837f036a007410a84e5238a087c22a8a4103e100768e2808e8023016c1bf840300b600740b7817b022e11ec045857903564714313821501420e1c37081b511fe41dc10f821513aa1a6c35984550c4e18145208011035218948b884a7039e02ec87680950be211a400141cf85120a3c02985ef046208d41d041a9817a0bfc453894f035216c417c40a18cfe073a00ec05b0af2100c2728157011606d41bf8387238a028410a801d049e062c90c821f0c4e06d4219845501ce11b2127c6270866055c8e2845502e207c410fd285060d07c6073830700a6020c0fe82f3114e24a42d3892c803b016c04580a1238a0074942855c803b100c02d81570af2022c27280a1003a41dc201805b02ae15e404584e506fe028400e818b243206d437083870ee21acc10f8625250e213a00ec1b506fe1b841c3869b060227540f8801c842b085489941f183e2087e8e2839d116218a450a846b06ae25b471a401d803a16d2050c05b0af2022c201838706fe028423989d50ee21a6c221821f031602a412b824f08421acc50983910db617c210fc1b50d3605c48879367043e1082239c62709ca06d4219815708aa09640738171243211b62f0830700a6020c0fe80af1d12377c0cd8eb6814306d42728157014229043dd89df27ed028634d904f0dbe129c050421f888611e410f81ce88d73c5c7a782db1c6511a665a88c7180d119e1a589288807016c2bc837f246a44d4040806f0116100c0be847d08de05bc5e1837309fe14fa201d235226a0204201852b084714fc1b98bc2880748d41f88566811f023c12c43cd946228942908a2686030dbc8f342ff9d662af46e9421fa2660bfc10ac4a72481082612b933e839f2f0c183821504260962008cd631e4e3e347aa80cd0021022e02d8579011612ac97f81010d664cc489986d70dba0c24013802d0db60a4491a8081070e07ec05d81ce83df189c52e85b114b5073e255930f00a20a3c94385e90bde4c4c23a882f0a7d022e028805b0af21acc1bf81b5078207bc25891710dbe02f42f285e30bbe073c23a81730115073e359805b0af20f041bf81ef036a12c48b880bd0dbe17942f185df041201440ab84e50106189c21986e1070e073a0d4c9130352247a104c44300a211f423d816f02f60e6404e883c839f07bc25886df0bca17540fe924102ae471422a82090cae29041848213203e039c0e782f28413275436f85df0886490435991c524b6123c180839b23a6087c52081c91f2a08242d883cd0b4e296a1e6c677079a2abc5538a9321fe2aea104cb110806082452f827917c1100e1e68627150a30f455c43cd8692085a0d4c297123606a449242f985f20d3414b8a0a85f3265c1a4894085e738dc7aa8f5105b202ba0f7d23524f6020434e8fcb005a04043b18308811711ac239817f0cda0e6404e82cc80b7016c37382f303de016c8e286b305ea1a7417c8fcb0bca178c2ef808b079a061c23a846b24410f3617a80ff0d9e110c3b6847526aa473ca3b43a1806613041cc432387c20f6c7d841ef80b607bc2b082f389564c3c9cc853f0a56061a13cc521160907be1b4805b238a09e437382f3096213940a68051064607740f781de85e7053427a808103b600b4097427986d2016c13c84770dce0bcc25883cd0c4e10ac1d08a4914c63c2a1d0c62708563c2c53188fd03110bce02d8279022e4f1a13cc62705e614bc21582f300b611d40a682790cb61a6c36c427985e614cc9d8852f0a3a471436f860704f20e741c482950c5a1f8437a8a3128fe45643388a5e84f30bcc29792411482039e13c80e71c820b6c79342f380b6053402882f309ca2cf4191c78f07110bce983818684f3039c16c82d71c51085e5ee93dd17a5082653985b114c1073e0e78297129e16c449641cf934216c44d341c18cfa119a073cf211c760b747b840a7809a012c0238dc480b7471402d80a70d3a0da40e040a786d2) (ReplayFast.packedGroup 6 0x239649f88e5069a433a49fca5714320d2c49348e5930a0d1c55a48a790c6209454d834b12cd227e34688a6899b19f415d84cc91334f6c7ce480191321da65bf8a9b0692290a003c93f0abe001c374842a8e3304e438c465d8cba2dda38cc1451ccd1abe0a081351d1518be13582671b8d001e31780072732061a2a5cca10a963482332d2190e3918be0038189243218ba32cceb1033a39ca317c007127e1c722a5c5511a51144632c86650615098e3b488010a9e152c6d682691dad043e07f836128ed03f66df8e7b032a3b3a003c007127e157c1f5818d021e03f40b3826305fd03f649f80070abe0fac0c680f901fa531449f80070abe0fac087818d05ff4e642d4410f800e24fc2af83eb031a0bfc07e8afd19fa047c2888167273218bc12186af04c6043a357c37d06c611b41d3462f9a9e15346b5451194ca2a2c1a38a30800f03f400388e4821f290435789d6800f10ac07e88e50562227c07e862f127e043c57e8905000d043e0c680f90a21001e1588627047a05d47b68f111f923eec72b820f028603441f3803b08b60a8c81e875b000e1c64087493f81fa14f2317d35f01fa1504317889f15fa0ac43008627047a51347c08d311eda3c447e48fbb0282083451a80d107ce00ec004903c913f03f444f88e4926b0d647fa489f885603f444f88e58a7a157a44fc0fd05621804472822d04be05d444f448b9792122a472c2b10c5e217a44fca5f0319217e300802f149212240ba80f904be08bc0b64775a3064c9a3b4c76923ee1dd476d480191ca1da42a68f4904d237fa3bac54b1db9103e3ba8b2c81fb03f4207478f927e0d3450d41f983f20c1a3c3c78f0f0d05960b28a6d0a96153477a478d87b63ef239ec0b124d91abe41d854d032e06646c740fd81fa10aa319c29713d514460c6924504b1101670281991e190fbe59d8b3287d703842104137826e39ba1d8c175091103f63fd80fc851b1bc411d81c505d107de34684d51365074e1f783eb073103f607e840e837f17fca51416594da3e942a78ef681fb07dc0b281890d6a277c9808601056218bc3c680fd22a2200207ec187024203f44f04165881e074c0b281f70d6a06fc2a282ff0c6e18cc31789df031a491413d8963076235ac7dc88c71e6d06fe20b81d302d205940fb86e90d6a151498093af101a18dc31789df031a048416382e910be06fc49a851121e21014146868b12421cf4357889f2572205437b880f0dea497c7ff8972913f1b3484786150c2e276239eca011639144e192899a83a7103c0e982b10c5e18042a282ff101a4544115825b04be217c94c83eb0b32144a357c25116763f22289c9e90d5d074e158862f082e18040b4816503ee1ba435a8545101a4544115901904b60fdc28881d30e7a1a2433686a114ba280452241f783ee18dc207c5450abd07de4f1816902ca498c53084450dd21514289855f101a17bc8789301025e07dc1b390a483ef1114289855f05fe250c87885a914ca26ec0fb83791df615347d641f785fe250c2af8a65275e0b342228513260a105c1fb93af253a44f4327830d204a07dc13d898f12ee103c4b0489d93760d6c44e834d113d29b67d58fa70aa23be24ddc35b1375299e33891d093770d744dd4a6594c628441a6893294c70d241a5891c931f2a144c78a691fb62f8a530c2b10a8a111428985150abe023c0ba8a5f920a122252ecbe917be16845f249e993d20d2454285a11511292694e8638948b2d6c5d0840f17a5280659785a1164927a651785a114551abe51483491505157e2af89e884fb1abc13e4447888e280217fc2ff1f35290677d8fad0a9a3eba51ad399125a061a128c25116e2133c2638b9894273fac37a833094033e5c77885511f2527a64f48f1093fb3b7c11f8ecc93bf18bc4ef4447888e15342a78f908b83082c2e049f3845600ca4f4cfc70aa23f224f1c44513c3151428a455f93c2157c78749e18a9a153c7e249df8c6603844274449a0ca3f7a223ceef0a963bb217fcef30a9a3e62046d181023e3fe43358449088e0634177808d05fd275e6d881a11ce524d63178934936f153c7d749b5a2ca1f024d3cf671e96099c7d4478f86b61e3a2ecc5d91c5e09a46bb499985b6090448e499795ce147c58245c98a3e17224a0d26b1fda47722e4c43b0b9124d631985f0925b2cfc01780ff172d247e4e18521139d246e72e8d99032a3aaa47ec161175921f65e68a5910fa261a42ec5ff10b923b655a893d15622a42453c6d1101e3fac37a88a711da1434198892691db295c9358984914f523c55a48a387e618e243ec6710bfe0aec42ec225099920f65378521149d20ee41d8197032a37ba41dce9903323642417c3e1000515de1ab8576904b218c5bf480b8a5a21023f6d09d26c91f9635586932242423a3dbc51f0f6d1f3612687c48f1f0d744db4787957e0d5c50447818a3e2ef23bfc52116e90a061408fe68eeb2c5420d8ad880371394273801a8ec717dc84347578bee415c12a47219622119456f471d83da228c3ba45bf8b7e329238acb51179a184c500470b859a0c2a381c84115f91b669b98ef28abb1a0c2ae46d78a3e21720f6c15d03d91a6629087cc86470f9419143018d3a0c020e8c1ff03a10efe2ba83be837b084c0de46738c1a4ff2314c6190d31181e34f87568223032c08840598cfa0162302c0b11049)) (q (ReplayFast.packedGroup 6 0x258e9798bf4927f305c6148551185524f62c3920c926b018c64d80d5191d246e027848e87ab0f5400148ed800600ec37e90c9216e326c637933317e91196649814319e90dc62328b5f040e32aa09cc37102710616476818519391c3e628870e91fb000c1cd8bc091f3322c64988c717e90a9e2ef85d7054d23b60a28143192111965af8cce8273327409c8c56886b01bc034843485432c4423282a091bb13b400348d19e0e216418386a1281d233e7f380d689671a8c39e84b31e0d1c2e23b84ec8cbb1974385450f8d6a143a45fc91b117e36940cd8e66917f06440c78d848e2b1c5418548b5860e45e40fd426384c607c2080c14902011c6636e838887ab0f541ef8d148d5f139c0ad41378e321abc09b8ee68c3b18742a148398d460c32080c12f005a040493a482590722092239c473191d09ce30b8272916708441058f1c915f110c25f48a79e563e3c13d88be9073099c41c46519e823d4c1348de4891b1a8c22e40918d0a123432880908fa31f447cc41ff9d863b440ff8ec4914b193c32a84bc913f0f941f383e11f691ece02680470f6637e46dc88f91be51c660a18718827b04f40a08e1e90bf25b471382d71c7120e61358dc28f6701340238ddc87c70f8c3d948259e763732406c39d1459200695a8b288903080424047338e6643523f4c8b3115e1d123f2c24d119d1f4e564841b15e91976263865c8fa33e542a88ef28f03084437f477f8d1a19c4a68477b8f36172a319cb950c6625ba3bac67128fd1da62ff8fce88130ef4402840910051cce3df88150f8109262fc829704460922206c5810fc9085e10b93de872b10e413e409b872a026a204c7d30f5210342044715a7960c42243c65b090d14e67f68934888314e47ba426d84d609b479f40cb8882032c77d470b966a13545a0470991a21c2a342c6530cce2d5c00145fd8bfa14943c0466584360c1a243c6530cd2199c243465d9672133c59a46598436075a1e7c10f0cb1026604c83ce8cb32b6c26a8af68bfb1dfc5c945db98de15760cf8c16833b0b64576408d811a3abc77b819d1cdd145e106877a89c30334106849584861c24044448b8bb6178c31c44418196196213bc2771121101616082ea84ef149443241c3838609dc11d4363880a3eaa14ec29d0326110214ecebd03323672065c0cb05390d06155937e853b0a74731433981164e0217fc5dd0bca18e2087c4cf098e2b9a065c193031e3a6a046d18f16a900be3f48d7a800f00bc00386690ca6199c330865b090e175c364854115fa34ba017c841000f001c0178b11011a11941a08ade811b00bc2a28007011a06240c38b1108ca4e6456f855d0e3902360038b1108ca2b7c0468007005e258c065810b02ba2c443748339162a17f49a5880f1fd616c4557894f242a294a065c6e928ee041c0829071116a25ca046c007005e258c3748545011a1dd428b89730bb60c3a046c007005e258c58884650dd205743e8926312d216c45bc402f805e41dc01787fb0a8a001c0468fc91e22050c0b3810f02ea35b406581b10e5e42dc9cc8ea71ada3c447cd82ff032e3ebc1b1937f26f63db47e3824325b50c5611693e8821f3fbc0c692c30b52043c200408d805e1fec18a808d023e2bf2046c02f062a4e643fd8545000e023453f83cd129a2c4c1a68ef31d22065c7c5836327422712234cdf11d36065477d4315805e1514003818d091611a47cc8ef31c8a11649af831507d63e5218ac14301a60f8c00681b126161cbc3988717217648942708e91062a1b3c7ba448b805e0c7c3994469805e1fec04684691fde001c4b2848b16fe2f345ce8695175a05742da94212391122e1a68a4d0a46290a234c007005e02340c685452102452c961816709124de43fd8a7f079a27141ae805706c2237438a834d12b502369af802f8a8a0234779802f1d7211a40c3408d805e023400388e51ff2229a046c02f030e1514046848b1d723bcc234d399031e3a42046c545005e02340c38ff915fa11a2245c02f030e15142458469a73211a2245c0070a8a00bc0468a81079a0d2447e885e811b06240c39319101a1a1481d8664805f023401788010a8a001c19c8afd114e3e6a19cc0b1023e122a046c007005e20042a288e51f3629fc54083cd05762a040ae835b066a0ce2017c8010a8a001c017808d15fa3f2458888a510c6209432e883916cd00be4008545000e00bc57e8f9b1f921da444f88ed28ee395c07f845b1d4e3eec24a932f1f8100be400802f0ddd23b607c94c505fd217e53f8a81079a0aec1ad8349067100be59f802f0562217c827808b03b605d4040917c916b0c7c175480190021bba44fcb9d15420d24525487d916a289c1a48b12900305742a2800710fa200458888a508ca2dfc54d897b12cd200640086851019200658888a508ca2dfc4008a9a90fb05742a28007127a498c58888e510fa239444f88ec927b44342f185db275e0ac40478175149212223e8cb1112e61a0c245913d02160e6c2fe893f2696204c3e8893d0b62294c4a7897986b625e22fecab314aa260c2fe8bc492e72c442328a9b114a0d6c4b9493d927a28647f28aae92e72c442328a9b114a25a44b389791485258e5888465295e2b7a219c83b0866513a4b0c31f169a21624a1c635071124fe55b898714b217f45e3487d90fa2ada44fc35b113d0ce65d683391739) (ReplayFast.packedGroup 6 0x1432d85df00fb45cc3774005800600ec2f485d700fa097c4b480ad03ce0a644b68987129e0f8400780db0b12189c5fb8c3b054604ec3ac8005255d01f604480310cb6199c33486610ca604b4175824f01c202b403e82f1047a027c04081790152146c29a878502121a140748723105e1e5c086862713090436417868508aa000c1cd86ef12ea004449a896f04290386329812d0cd20224018865b0bbe199c2eb81790a36043431c80e10dd214d42b58684825b02240bc83790b9d044633486530cce022432d81790a3600c429a4089811200c45c18089070e02243348111013e14cc10c812d05d21ba4086903b15c5043633482e902190446044812d01e206040bb81112422086438882af054a02f43d7411180620224422812d01e205dc0c0866905d20df4088870b25be054c23b84ab00f6048401380bb091d044605088f90cd20ba414788b302210a3e4728963065629da078cfdd15324b5c1be865b0cd203c41558b890611098601393e4825b0e0c044c031025a022210bc5d70bbe18e410b421d8bae177c31c82e5042f0a64239809d930e036a044c09d02fa022206dc583129e30f44c6898a8113027401885df0bce175c0bb80890e164b7c23b88a30a6a517c3774089813a06044b485e90bae097c0bb88450062161c10b81a707aa02240c280db0c4e08740ee81d9022a02049b887ae843b17a42eb825f000600ec1cd829906e225b44c3894f207a01344834089806202740c0884502ee085c0d383d512d217a42eb825f000600ec17282ad03ce0a64107896d130e087431382a3207a1d640a190b719020224604421d806210aa10bc5df0bae18e406d85d70bbe18e42f4825f05ca079c14c8473041e261c37786dd043a085c0a18c811a3a280c680421d8b0620ac41385a71061085e7bb8969000600ec37e88ed216e2a8c4b18bcf12cd079e2f485d704b6000c1cd8972813b00c404e812d8a5a085a04ec09d0bd2175c0bf825f0cd202b4177829912da261c1c292d7123902b6334858710ce077204ec09d006202b42eb85df0c72228c94c821d030502b601880db03ce00c404e85e90bae096c0568183053211cc4c386ef080600444a840ad82f217a42eb825b013a00c406d8159025a12ac1489209015a009c4c7412d82f24824247409d806217a433485d70b0e211404e817f04be04b41c282eb03ba4b5c37480f0825b17a42eb825f03561a1428e86690b06161c1c282eb03ba4b5c096829912da0d4420b85570f8a3f5c07886e5166e423c542846714d1027604e852d0062085e3708542813b00c404e80db042e087628394c2842f175c2ef8031013a036c31c81a707aa000c1cd866905d6093c38786850b0e060c1c48217241207743d992d7043a327461c849919150876031848f000600ec1cd858306061bfc4718b4714b5085e018809d01b6060c2eb85df0c7219a417585871776076c040929881b71c64377409d8d0a00c4201870f0062060c1bc80db034e0f54156842b042e24f4959823d01520b4c8489219258202746498c390ebe31ba10bc5e90bae096c90490a508520274637855d19290276387800300760e6c03186fd013a1c5c6228c7917224c4206dc31f0062175c0c183790bd24acc12d868524121c8453b809d8bb6064c0cc8c14806315bc2b681b7013a036c0bb8217070600c4571411191f211944dd88730221085e06d884502ee027429785310a92098410b8bf5192631bc3bb8c8f09c2324210bc1850bd2175c12f89351eee06c439790b7076e085ca38898911da012c5fc8cbd011231ca10bc1850bae177c31c85e904be24d47bb85830b0e40ec0ee824f043a23b410b80f1080e0d2440f42618bae17a412f854900060e6c17282990636083c2ad82610e4e40ea130c5d70bbe18e449a8261043b3ddc09c88ed23e623ca06dc09d0cd2036c1c182eb1fba4b4c2ad86ed118e11ca06dc5e90cd2175c2c3825f01b60bac0ee855b118e266206dc5d70bbe18e42f4825f127a11cc2ad88c6813b19a42c38181013a47c417786ed014b0e0c086409d8a6206040bc88450a9219a42c386e70dda2cdc04e9209014a0bac0ee810c814b1fa42ef85e90cd20de449e828f13360bbc44e409d926a060438781791eee000c01d85e90bae08f4054825b2122087406d92c304ca027486480a5009632f23afc75f1929036e49a870f1eee000c01d80db258a4322433c93d05d51fa66498c7703223082239c5831376016c58c40db88e6027638786851eee1ddc47e87e9191d00c62f385e90062027406d89d3017909de44890c710d502de1a580b681b31de402a805110ce21b413b80d893bf4a4443349d9918e33e24ccc66905d64b4c6688c43195a2ffc4cc8ce0918f000c60688c7197509762f485d704ba2db44a749bb8006162465649b38422081465f411180062ffc63b83e102210ede5ff83b718ed266e64a8c23032231e24c8c5e90bae096c001839b19ee336c65c89b116f506a6001803b193e06a4675496f800600ec031896f295a40f461f4407853225b43158406931f04bc2474987847e090c5fb4985800600ec6518cdd255e25be09d814118810cae976896f06560914499497b98ca1544633497399162b1c50e894e9237014448d48f9814223e4001496f996e154465a496d80062ffc4c88cac92d3018c64780cd17e9259e97092db18fd))) (q (q (ReplayFast.packedGroup 6 0x147413b828515d109de071852f04ee10ec28e87e322b6203c8da8fef139909de28e8ae50efe2b9a071c531166614bc28e80e315d609dc596428b85162b92147ca8b09b22ba2145ca7b02c21d8a137c1610cf60aec1a486c704de1ff42e89478850b2cbc3998ad684ef51fc3fe907d0e55097e30494b684bb0c7c12742518cf619e45c340038006143a127c00309650876001873c8433000c496421780064c8a10ac00305090826001820883cf000c50341d9800623da0d4c003109d069e00185008323000c910418580061db204bc003012d055e00182d0828b000c9bb413d800611c209cc00326d904c60018728825b000c8e941198006109a08bc003245103ee00180fa8223000c2f8410d800619b2084c5ff12ad03c6113910a81db0fa48e489f913f6169c4fb40e984024aba071c6710cf62e62070c0d307c5036e001912d2645036610082071e2502b61ad835d1371022636891b523ba0222017c02f1c4502967528f0e814348bc542409f941a0d5c561409d841e446a044c69513e10216042829d1d62067c6d84085853a3bea03ec31f0809018e1a484cc808b152412840318a421122009c1450279003e00e828a8017247c4e240058bfe0e02001c6530bae0014005800f00de01ac03e801309ee1dc4001816f0d920112009c0050bae194c364800f0cc20014243807d01b1003e005800f00fa038c009800b0bbe175c9a74013800a2f540028841000601f4005858715fa1dc408f817b25a6211467e81dd079a13fc239400f800a2f54001800510821984243807d15f9000e00580050062189c001816f02f6003c641400380fa000c00280310016055c2ef85d70ee213dc1c388a280070014005800302de05ec64180310c4e003e1c38005181633dc66d800f00c5000e3308005090e000c6938c4f08b6004a031c0cd0929002e044800a808b418413b400b810a01f40028587008a1dc408f800b00c6109447c4063810a002c03e8045000a1dc408f8117108202742eb85870ca61b24422818925a633f41e6831903ba276427f92ff1842065462f400b813a01f4990807d010a01140028771023e11542ef85d7013e00c405086390706484447c800307c2018c2a78565180e339c0a0800a813f161c2c2800500fa02140228771022e00cc08f88410bae194c94680ed01521b24422809f19fa029464984ff079902962a78c7f032230a204fc58703ba194c00285d70d9223944dd8b0a808b160c02282a0810b001404e809f0ee2161c2c28085077e029408b811f0066264405481dc814b001460580850006027404f877107c2327c031807d0076336c05282e519d605040568079042623fc66586270096145c67b40ad800a1dc42eb85870b0a076c0ec81190fe502960028003073626c412e40858006001404e809f0ee20f8422a839b0bae161c2c286531a3e045c08f8033010a34bc9508d17071621c460580ed01521b2467b8845185a077420589b105d90286588858316161684586409f800a327c031809d00fa000c27687952316124c04f80830df60fcc68b8d2f009a0e2ca698c69026a000c00283e1193e018c2ef85d70b0e00c431c80a503b24e24050823d054e302c1728b8913661fe2052c00307c2001401d839b136232e41d1820b224d028600293890319027e001800507c200ec098815302b205346278ceb18d203ac108827e813b01f42c18661000a121c150809d008b027c00285830026147c0508841008902864058996813f0014381409d800a01f42c18661090e0a8494d8c9f1a4e069c68b804d0286018c00183e10076196c33380310026016c1e7863708b6068c25f8cdb189e1704107903b19720b4c17281a88113160c44488790b4221d203ec6ed0063160c02d8030808b2c042d08afe8063160c00dcb19187a2c82009c583257100160028013070a4baa009c00500d601bc018801b002614cc27b401b800a00c4034806f085a175c2ef80050062004c03792df003618e41c180f0803701ac03784f70dde00444404013800a00c4009801b0dca10d200dc031000a01f43bc801b0a0e14f200dc91b0009004e2eb85df000a004c31c838325d5004e002804f00a2006c009838301e205dc247401380a204e402a801300a60114027800300764b043bb849d12f6065449f407d80aa014432d86670b061e8c1eb9291119223042d088c28063001402a80510cb6199c297855b0f460bcc4ef401b8b0623d461e88fa800b0224002801b030200c404f821913b100c6044865b003600c42ef807d0cd2194c33380890cb600140bb851b02fa060401880a10a6a047c969407d8c6e01f200dc00502fa006c04f8005011200c4299818102ee02943748587013a48cc0ec40a592d2000c1cd85df0bae161c31c92cf043a085c0ec81fd23164afc0c288df11d9027614c809d19f1006e00d8005011200c432d86670bd219a42eb85870ca605dc12f851b014a07749078534814b17a42eb825f13b1028633486530cce022432d800502ee146c42280310a6a11dc08f92bf11ca33e200dc181000b006c1c38004803702242f485d70036097c0568299118e25b200dc17f000b006c0448005014a3f7405089d8814b0e0c002401b800a0294374800502f2036c05280df02221a1490493e5004e0acc00d93c7091d02962c391f10cd20bbc05240db800a0ac40188089013e) (ReplayFast.packedGroup 6 0x840128571007a4f0442b403d80a2013c01e836908d100f61ab8373106d00960108055009e00943e58fbe804b0084012805500a2131425d81f8804b21b402a804f0f963efc2678888804321840128021007a0bcc44b403d912e008443082af007a06ac00f831b098a147443689b5111100f60128861007a147402780510c2a0fec44481ed086100f600f8021885200940cd886107f60154029804f00a200f4157831b084a13142b68579102e148c45d8819116e19c434687c10042158c408880f0b5604d40c7879b20c61a9c281843f270e22b42d6840b04063d1a01ec02510c201540278051004200f444b419b90c201540278051121a00840dd88b908760cd40cd804f00aa014401083fb063615e448585630f82063c3dc4335884e23aa0ddc04f00aa0144430890d004206ec19a88cb0d46431219ac90d05e7416428e801e837710940cdc8cb007b0fec02a804f00a2440421e880f20c6140c0f6819b0af24d82012c42910c20154029804f00a200f446c81bb086a14ac88680250bc615e42718563119600840ca8dfd0b320ef448141bb90c20eb446588b900d60154027806f121613cc2658fbe807b0154028803d03760bcc3ed88aa85e70c6c27182f2837700f42248865037610d446641bb90c200f422488650d520154029804f00a20cd446d881b117a440434a8811004204940db85630b56065446b8c2f1b9637f4338849725f606ec3f543358a5e4c640b5885510c20cd4407889706b641e219ac861112e14bc98c816b004a21542bc910d07ee057402a804f102e0d6c19a85630a1a16ac423800d023e3942012c52f26320094037857d02de45f219ad10110221a54027805500a2008430a86a90af221542b1835b066a065435d86bd185e37f43ec849727d911262a4886505e710d4435403d90c2115401e8549084d00f6436886110d614a41d6845505e600f21d6c05500a21f6a01ec055009e205c22a802500de3efc22b83ad007910d6295801e88531bac374857b10da01540298427092217542cc805b1101102e029804f0b1e372c2058f4a884f0154028806b00de13dc25d804f1f7e109c45b84cf1151109e0d184c711911096271831a883f436436243cd8c16529a1d7c96b079a1222163c0b1058e0432117c0b1045e073c07d83ae880f1a04a1543e38c2e478a18cc615016a0c621e1c0bf0c2503a605a8619232203a413a401787b6163c00b83c284ff14ec1c84203840609fa1f0c1890906060a1ebc153273203dc81d8fcd094a08721eac46f02190f3602b84b8877f04ac35184e7097900860108d92876f15447bf43a58d4a3dea1d1c223052e19ca1cac14502d90e2e08e86ae87030adc2f9437189d613a43c5436582c20fec1b243518b4e167c55c432d865a22341a6834912750cb65568981068e2942142c6a90ed1091e2ff8285273e091a195c0b1105a473a18dc05121d10c66208879306590c0e9cc807c85df06f439342e9868e0e92168d169129d0a46299827d05221b845754291855e14cc2988721021e189c2968291160a28fc3db8ad4852314cc29887210a5a09f414890010b622b3a148c6e1161109f6157869505d209f428e85310a5a218c37482d1210a205414882eda99a2c12168c4c708721a54594887f10f62c0c33a82ec84fb0ba422a86cb0dd20c0c440827d05de28b213ec6e906062c642bf888105d20abc13e84cb0872115434a86cb0d561bac43188dd03560c64168915f0a3e0b9218cc7c9102215548ee851f06b60b92181c2e9055e09f42d888750dd6132c34a85b108aa1b2c43188dd0356526c9ac427d855e0ba437484550d9622245948b1b05de09f4544948b1fde41dc58289cd02ba1bac1ae86d710c50bbe03e86eb245623741bf939912c109f621c8695145e09f4408835b20a90bb682c8291054209343fb85cb23d90ba615782e905da0bbca5891c509221ba44a88a2d0bba473c7ed8a8685df0abc17686e915c90bb617485b115c216c4a5891c50922253c51485dd239e2a0c02d8941245e2382174c69515ce221c4418683296214cc8e286c90dd2254c51785dd16522c6c8e790850b162a22172ca87110220d45814291898e147c14842d195ca0e5458c41f98dce07e2157c2d1055e2bd2168c6ed03f1038e071857c83f307e415786e915e90abe57b85b115e10a8e44991ce83f307e45118af905462bec1568a7d26be25247f793a113810ab61ad82a78692107c28687fd101e3fa2151c1f914462be43728af5054629f402189c115ee169c9178af284a7148412942a3a91614fc9e041f983f22bec2cd8af715de47141e78af915de2b6c2928671297a2b220fccaf915de07e44e091b5101e1bd415191c515b50a8e3b58af083f30c7c03e8367273207e45798af70b422bc2150c43b0fc90a7618f849f00f90a66221810c85231efc37b87ab254a15540c79088851f106c565428b863e2342142c5ff0d81073e11789f280e3073c03842778cae0c22076c5fb15fd038e37385310a52038c58380e30a522c0c13b80e30ab614a4297851d07a251fc3fe8fd7050a14741e8947f0ffa3f5ca5f8fef239e41dc11b823902c600cc145835d13da1a8c076844f27910a2ea3f87fd1fae4a2483c8b48850b4d2c3b3835b155509de07185291611038e298852f0a3a038c13b828f051610ec781915b151109de071852f0a62)) (q (ReplayFast.packedGroup 6 0x4e640fc903a818f06e401c82010096031c10590b30eb61d1439c874303a2168c0f4420b8416031c13490b3053d0a5685b87d48523110c1d7422f8bda08ba137c52304dd088618380d3a25a0c22027c2a30236013c3758862809f034c14986230442013c7f780d3052a0a4a027c549034619d434686090d5610ec28f94bb0b92013c15085b1102620444078649057218ac3a8906322be452c8d886d51341088614980d30c120884366880f20c62c1428f874f2361088614980d30d1608841f48fef05224d7c19e89fb102625fc1ae83a284433fbc28f82930c82190c304935f20ee473c253815d04421b5c1b683fb06ba2772069c6e90586152417e82930d562ca4346867509aa2c0c21d85c90eaa147c39982a1049a013c15c831302821e7c069837b08be118c1ee810b05aa0844175884d215d0b0e15182c285fb0a8c08d42e58472059c839412da39e1a840c7812c852b4d7c19e85b10d1a27d44a7835d2392204c2d382950d420e8a14ac5b117610a469a591b51fde27ea12dd21506b61fb20e7c75321fe073c54f421b8896519c00f41cf8cfa19c48e28a2e833714bc83541818a72174a0bec4390b021a5c47440a98c9e4d42012c1cf004a180c18780a90302066c0be81770d620c7c14881f9026a009c152837d049e3f9c042419b84564f8a054c07d039d009e01580270152066a0e7d35f00b506ee0f78a2e80b7016c37081cf1612009402d86e1039e52c417291690cae195437582950c4e103c2158a3303760d541bc837f06fa109410d82f11072048c81d818702ba2a3456c822705761b4a10dd3a701cd06ee012805b0dc2073c30194b105860a5437582e522d2193c32b862714660994215840f0caa0bf418c821b06220e0c12c825b245a02ac961822b0a32102c0dd83c521c6169417d82628623195c327830b2076039a10dc05b0dc2073c14a86eb004a0b948b4864f0caa195c31383190856103c178821b07060c2210dc2f122d2195c32794b1058609941c4821b252a0c7401692c304c6269c97f831086330e141c3831905e20c2218cc259245a05c428c42fd884a15141c293af28ce14540aa8708852b016c3708b31004a1b8402d85a705290b962968b08852b274492c8b26839f52c408d81cf0dc2016c59841cf8dc2016c01294b10586400456c405b839e2a240e7805b0dd62c14a58872106b6058436b811a80b7180ca588025039e14b443b86550586189c5178b1b0bea18243558a8904fa0d6c83d895d1026203c3ce8feb00b618b414a82e509e2132488542e58442089c12d89cd05e24eea0e7c1cf05ca2a0c51482bb004a1bac43b86550a5a1a3404a8acf00b649644e3871309920c62172c5b10049073e0e782e5299a0092172d4b105ca284421d82c30a3e3c0a172c43b0cea1a3401286090d5652c437582c3034652ec2e4851f102219248af4025a9620094161c6eb0e41085e7d489b71df5084e1098664842b147c5124209858202c49cc821705fa0baa029c0531dd10096374802483f31a8c10e4025a962046c3708b19165215240d181f9047a21fc596887b16060b94346835b28ca1b445168ad30b6e16e461e881310222c843a8879b24b20c5c4e5822701d24644820802483f31b840e7935f0a3e10ec5968f03150d073ea58811a837b037410a4185863e2b3418386a3273104c61ad80048237020c57385b115c1020e57392b715ca020c08d86e515d628840c289bf02622b820c2c6e915d20ab40f58a7a82631b945758ae714421ba41ae86170a921a3457480590bf6299c53d851d03da2bf2041cae501061ba45744083837a020c53d813115d6025c56e8699023504c60418a7b016206f434f8ae10dc60b0456f86b9030a055c21b8add15fa058493894b8810706f457380830dca2baa041c69f01620b0c0ab8add026210dc041868d234640ac0ae83550da2203c83185910a0506f656d86e515d62b9c0de86b50d22186c490831f0862114c2288a7b06b61b444078feb0dea0cc44a387270562073c5d781f9041106f656d8add0d722b9c0de8aeb0dc62b7c2768afd0a7e14d41e78fc8837b19c47ef811b8dda2b7a08ccf030c960d6c8cb40f380fa1c9c07981190852046c08181bd0dbd0a2e7f780db81621adc8e7907706c20cac190823701b60a2a218c36106560c7c03e939922f110be18180f288531a7456642c78ab615bc2b9856d01c503ee07d9440803f007c163422f803e08ba1b8c01f06e1109e00f84de8657007c19540e3803e038a0e7c01f039d109600f88dc800f007c003440b803e144a10cc01f04310e8600f83a080db007c03643b7803e1d821d6c01f10690cd600f87de859b007c166431b803e20ca179c01f1059080e00f882883f3007c30241f7803e20220f6c01f0ff506ee00f87f48337007c3f9418f803e1f5a09ac01f089d020e00f87c280df007c3c5406b803e1302034c01f205100ce00f803280ab007c0414053876e3df2028cfad0aa23ea2011c41b0ffd007e011801e809f1f342a9403d8cf614940fb40258ab23fcc8da401f803e01a4037842e804323bc409401f911200f4012801f11021ae437787bb0b4e21e200fc02500421b9400f806b00aa014403785430a8a14ac28286a3275100f64488021004a1b8400f852d0a850096012803d0b4e222201ec6ed1101009643c805500a6500a010c0210dce) (ReplayFast.packedGroup 6 0x1e217eca890dca0bf4543433995120bf62d88a82838f0d9c0e3421f87c2529200dc1b7003505ee1f78b14829f2c3c58185210609006e0bd816f070e0dfc277814f09ea087c98b84ed023e006c2a283d705fe0ce483981df04f60bf449982a10692247200dc391226a1b9400d428192fa260c2908280827714841b640e18a5e063201bc13b006e038221ec23322ad0f261e48958874736a46f585511bd9003e00783a283f3003c0fc42a3801e0a8a196c00f065910d600785fc8863003c44e43ef801e0fba214c00f11c9103e007883c8813003c2da4403801e33f2005c00f00150fee007840283cf003c0f343e9801e1eb21f2c00f22d90f860078afc87bb003c4b243d7801e1bba1eac00f111d0efe00789a8876f003c59743a7801e2d8a1cbc00f15810e560078a0a86ef003c5894351801e2f9219fc00f16650cbe007892e8637003c56b4305801e2caa17bc00f139d0bd60078b0685d7003c51842e1801e2c9216dc00f11150a860078954853b003c4bb4281801e264a117c00f163907ee0078688819b033486641d583aa07ec7cf84591c8d07ee22d84571c99075644c8faa837b003c43e418587ca0f9c3c6404f847e013a0a5c4470a0e1f4207bc53d05f901e606192410b7e02140658fcb06e62e9c14080bd017e060c03c8077005207ec0c2919b01ed030e04292190b7e032c06181bd0712052c18f82f501ef060c1f0821b01ee08c409041bd85563f9a061c00f010a486437782c70311022e03e80c30c3e1b942f28545037a0ac49cc808b258605d438e41bd82f60e1c5d740c383aa0c0c18f829d11a20dfc15882a1175e0bfc15882a1175e17b418f81d506060a74468807d0dca180411e81bd0e82030c003817705b60c14428822f043a0e5c2ca42db8e8204dc169862713120b8486088be85430a7403e83030dca05d496182a085970b2ca0b42d78f6a446406542d185ae13720a2c6310c6a0512142c3fb233e20143fe86470509090e16882431ab608fc6a84243848a090c78c42d19e4a3d4c1208d6081ab003c29a404d81aa1562024c04d00921282166c13b027e3bda161c94d128a106c4a842058a76081214fc52102c20cfc3fe947f0c7a18fc8e084fc853305a416642318d460a620fac23103e9003e375800e81f303e47714105a05a14dc082815684af095c88c83a6838f14dc22584fb0406519c0e3402186ba00841f14293863e0b0435083672801041633582cb020a0c6a13ec033026a285a134c6c30d8a18f431f85c706ee0cda12dce030aa2381a0abc6a302ad081634d93af04090936412865081c7066416d40c99ebe031e6ec81991dc102862d58f0b019236c202dc6ed01c5013e13480c6801f0a7c00740258f822a52007c00f004a016c05086e9145a0a4c0278fdb12a102863748a87004b013c2d8800f00b6013c149894f0d1a42144098751004a0d6c7ed8a3903de475491789a0804b0284549820b23aa26b2007c00f0526013c8e28025049a16c457f811b0346027a126c025238a1ba40278293001e1a34543824d072a046a126c6e91605009601291c50e4e0c7c20282930d96025c2969025084a0dfc0c2400f8e424714126800f0dd22aca007c24d05261c84027868d00b6124437485d523be29544c182bb068e42b44ff8367001e0bda126c7210a660a4c3908683009e471412685b105a225e4529424d8b622aba04fc51f0cea1a34161843b0eaa0ae4126831305d61e7ca04404f87aa0edc02786e916521bac58886e1065e0a7c13e8097145e17e4304809f04b61d9c4d68a9710260a5c9ec432f9fde0d9c11e86e91652182402786b11512096c517832112c2082604b820881430d44050404f87aa0efc027832e87ab1b8459843bf8dc22cc40278b05004a0efc3758b110c761efca228ad4877f1ba4594876712a6046c8e28b1b1106221c544858b145d0ede0128952875f01f451742db9bc635ec16d8dbe875b10f43f2426d84da372c1338dd88747047c29a42378bde08e411b83a0872b10ec28f824d0f3e19d40d187550586118c10882bb057e494a16bc9011e460b747b941bba79e11f41ea41518376200207ec15127e503e63528eee803f007c1bd93990dd21bb415982b1070e0e0c1be86e50a8a03e408f86d904ee239207cc2b302a60edc15586ed003e0dec37286350a8a18c41be8383273211bc23e83a305620e1c00a80f904ee0c1c93483950e3903e610b93992632443407c85ef06360b3c08f90d705c603f47b586d904160b5c462401f87461bb40a9806f05660aac1c1837d0dca13b41e38721003e17ac1d6401f878e054c1db801f002a0eb61eb848c803f054c25484a30a86438c35a936302d2007c9f943a38dd21bb423b8177070e14d435a83d706fa035a1bdc4e709ca01ba028c0511df50d3e8c6834e86db08941a581612012094c19b87bf0c7e201c39b433182c2478418ed0090ffa41f4129411990b6203c7f5863b0f7e046218cc6710ef6204210dd39923b6060a102c6b50435005e102801680db01b49c9431186d210a2187c443077d0bf612c88a6833b1a5c204404b8096067216ac62718790b0e35685c88547060c201818c8543151438e429f875a013a13bc2cf1fde22d2105c35b06ba26b2100c95714660d1c54641f99356283c1a6891883d3217c44d40ad8c9e09da04fc0ad013d07461b48fca8373)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc00d818f07e203bc0c58385226a020435981b5293e1b6c90c81e70452069e0808bc2831f06dc276417d853a24e41a4892282a327bc50289db02fa279209fc20b040104ce1798fe2825b0d2c42e41298d56101c4504103a93a204c8eb407186d21acc18f8311049e01c2079c52b13c503ae513811b168a28b2073c11f0a5602c4222888524c60c8404b84f481b71ad4190820881a3148483186f5296a428a066c241019902e61c388ce8117022c3934065a7ea214c9e8405fa6be00fa020c7910e9a183405a9048807f00844a9403780ca00da010c05f007e2cc402082af004202e434393a1145e0a2c54b4041808202e61ae91b510261d448ea83a680830d7434380b9145e0d3402040b9812e0cac55591c504be2a7a020c2230c1a0a5c2fc8ff10cfa43ac402913b048e1d243a8879d0d26072c124827301d618b201fc05f141a02e43fe804100be283401f8394818b0c7c7fd872681730e547f88a2f238a036c4f391f91359017e2fc862706d21b9c588805f072a0314517834d038220143fe879320fa400c00889ad044a49ac031815d04a6067c0c989fb0df22774157860b0836008c20880b90a3a0fdc99389e6818b1a74079407185de074202fc69d06d21acc313805f00e20c7c9a9821d159a216403e8851028e040c9204071945e0d1c1a680d080bf088c306829706d21b9c2fc80710b1a031451780e7039a072c02f81c1100a1d243a8879d049218b42d993f70faa078485b934104e1017e1b486e700e20314517862700be0342075d341052a16ca073c3690dce01c40628a2f052e2c442fc82df0e921d2c40287e71fe20f341d340c5a4822c44359831f049e0abc8e2869d26a6048c92086b3063e093c49080c503921c9a062c437052e17e416f87470e9644cc3d487e707660f3432e849a80e301c406282970dce2c442fc8627145e03440e088050f3a0f340088a9681a300441cb40c58dce2c440388a2f076e0a5c2fc934d100a1e741e68ad480e31a741b48061959a2144393405f86ae49ac3b7875128de0e9a020cfd720fa27744d694610c8641dca45815d20be27ea01fc609026100e6372801080472ca42fb802280233fbc1b782c922c641dc19e81d1059e058c01c8011070623c4180803f268e522201cc36f05920bf2008d1cf047241dc0b1836f0dce0b3c01985ef067a0744a4586b3002205cc0bb817907120c9401c81a702064d1c1cc847f054500e61b782cf05921a7438a80d5025a11d40304011a0ee058c1b786e7067a0744164948b0516458c34e803900be0044180803f07124c3c942814902de4d1c2ca948d2466010400580b500e228a451b840f05aa28ea038c38d04d607a2020c2d1101a28bc1d28fc2802300e402f91cf047241dc0b1836f0dce0b3c01985ef067a0744164948b0516458c34e86b3064a0e1432c8011261e0bec08193470732010439093f3031a239c1f08263088e08d44fe8914808319641c282fb03fe4d1c0238455027a1ec421580c11e0201047868e211d9a3bc409f804f85ba2d62020c2fb070a013c00585cd0f4100461c28325239e41dc0b1836f0dce0b3c19e81d10592522c34e871508660104008807100c204a4899407184ce1c82030c69d05920dbc1678715047200cc19e81d1031e0182008c69d05920dbc37382cf0e2a473c11c907702c600cc19e81d12916458c1ee8281031e0044030405fa0ee058c1b786e7059e0cf40e882c929160a2c8e791630d3a0c9c359805f018a0c941c2865900e2368c6d38d9f03764c3c11f8d71046e03ac16e8133069d031619e81d106de0c0401f8389261e4a140b8816f1bce38146ea8de10c2235e41ee8455249d017e8e7907702c60dbc373833d03a20b24a45828b22c61a742628071060200fc1c49285029205c40b78155268e18442498595291a07f491983e70586039c7008ddf00be0854493407184720dbc1678033067a074414582c90d3a0e1432c8da91b46369c6d78d9f047e0f740c7804f0e2a01861e4853e809f0bec038800a807341dc0b1836f0dce0b3c19e81d105920a2c8b181ab07120c9432c804f00720104987812f05f64d1c9c680611baa37446e0854d0b1e2c32030c36f018a06640308f5a80730b24a45828b06de1b9c16791630cb20c9483b8163067a07448e780d1007206640ca80610362054439083dd04cf102414b843482a308e41b782cf006617bc164869d031e05420d8c129268e3a5a0a8c6b30732045c09e85951f0e3cbc72582dd02a10186373833d03a2522c0a1854d03621cc485d83e70c8a018201cc2c929160a2c1b786e7059e458c32c8325067a074483b8163239e00e46f28db7047e0f7414080111bda15344a785b1162100e61b782cf0d3a1b2c0cb8039046e4c3c17d862f001508de164836f0d3a1acc38a8d8f226a13dc0948117046d00e606882cf0cb208e401982c9064e13140a1854d16221c8443181b1031e1cb4398870721760d7c13383450e2a361c6c083c9007208fc1038971104613443804345825e0bec9a384931b8a0f6426d404f835620ec1a2846b261e0bec9a383630286013c6f78dbd1bf637241ed8480809f06647c48f31009e3d0a1a2cf5d0332375a19cc16b01a90bf621e9119068902ce53c82fd151a0ce45438a890d1a02cc54285a1150502ce350922f28b24d2405989ac887f02ac9f4436d8a86) (ReplayFast.packedGroup 6 0x15549e88123032a105c0d58197062602341d18fab0616024c2839034802b015c0228b2d00d2005418287bd060a293c02582ad1551012e182935f239e25f4119804a80af0b040228b2d00d21a5400a830505162ca48a28aa906b61b44408877d0f3652a4032401583162a1c0228b2d00d21a5458781b7008a2cb41ad8015060a0a9c368880f1426254451689cb06ce0c7c5d4401580ae01a40228b2d060a0d741f1880f1fd6470c1138ad3008a2cb41ae83e310261d4430b80b504ea078400a8a2d06060b0418f830d16322ca43508b8c80d300541574057961e07dc543405383d6276a00ac045002a025c5818b29060a515c5964015808a0c1400a85230876014c02b8a7080a710ec1828523008a01440298057a2b62ca2029c305157e4d7c7f7899514120a145b0405182c209bc1a482bb0b8e171419b8773278500560228b2d060a00540c5935f1fde293c4be804ba74227e200aca2d150e2c3c15d8b03038e4f4c4e5815d002901163738b0e80570c144a88b1910fe092a00fc78f06920d2c49540158e261a345944013a2460b5a006cef31bd206647c5400982f20ec2001c0ff020e144418380a924d100061be80090c6e0004376872100061b2c15882ab056a0e1c32f800d103a01b400f85430abd003600480010dda522c06a40098c6e0004376872100061b2c15882ab056a0df41c3800908424dfc00683fb0546109400f8165088e10c404b8542801b0aac001820b001218dc00086ed0e4200540a286350c620e0c15882ab06fa0e1c10b805101aa13b4284850b022208ec0e180ad0e6900261be838700f218dc00086ed0e420ac415a8387001203541f0861d103a00340c4801f0c6a004a004c0010dda0ac415582b506fa0e1c35a86310c6a04e40d482a3031214140dc80d680070004155837d070e002437286ed0e420fbc00180d52986040420040138a9606a2001c635056218c415a86b50352112c000837d05560e1c00180130305000e31a82b505561ad405e863100020df4372872107de0e1c01581110006142c200402b82d205ac31a82b10c620ad435a81a90c6e0e0c00087210dca0aac1c3828d03861bc410093e70296007c15184411189004e0dc80b8801b0ac41c392090019002637280010dda13b439082ab06fa0e1c212804501aa1ad431b86310c6a04e42a280511c0e0664787400185560acc1be800900260f1c0008383091900061c1837d0dda0e1c941801300020024372837b05620aac15a802b03124b0c04284b707ea40bc9948542805714ac1b64013800200241bd844305620acc15a837d070e01bc0098283028e250c318818327ca00ac1d58090802701bc15982b5002601a4000837d05560e1c49b8182802700241c3838a80030aac15a911f07060284376837d00121b941bd811f05620aac1c39283000205ac0b4852b0026052c09f816480270df4318838712864a0c15882ab162210a407c8013096a000c11d81c3038a0c22009c1c1033237a2000c37d0c620e1c4a180a10dda0024372811f056200042a18013059e058c0b38033078a0c3c03740138852072436c40018dda1b942a1837d0c620e1c4a19283014200241bd811f08aa0ac4159855f002a014c0bb8179028a29d404d81111222198c02b8073113e229407f838700260df43e882b1055602641a982cf05b2044c02588210e364a3c38687831e963d146ac80011e99028637286370dda0284004837b0dda110c08e806f07ea12141d484610532055a050c0a10a86141c15882b5070e1ec2050c00906f6110c35184b880e744c40bb90e4801b0d040c4400986fa047c00486e506e20ac41558387001a01cc050937f0a8a1b6409f846881430e1c004837d0dca0dc407980c280e70534065400d85660df41c18277260e41da004c6e5036214ac297811f08aa0ac41be800900de04740ad82cf271615040d38b1105560df41c38101070618dc050800d1f5a1a947bc400d801a388c0cc8d7a801b003486f8073015e3ba2006c0e30019069e155837d070e04041c1863700a61f441a9805105b202bc0d3807282b70024037811d036214ac297811f0a8218dc155837d070e040415883251286056c31881c1039204fc3e841c98852021467d8218838301442148f8a80130ac41c3807f0012032e09782610435002631b83830562047c1e981b10a5e115415582b306fa0e1c0e081010db2002413b8428801304040508009026e014c0e4835302ee032a0e4c2d904222d62061c53d018507060d8852b0a5e14f20d8c3870dca1bb400341a78332096a08fc2b105660e0c08f82c522f5063e36c8f6b05b200ba0c5c1ed02d62f5c19a417f8c4e2122067c2d908b202ba066c20701990006067800082fb189c1eb4101a23201e207bc76723ba2ca2077c279076d006e0d381b709da063c0db83d707da0fc41f98081031e0dfc00d81b7070e0e1426281ab09160bfc0d8932920e6150407b817f243203bc85293490202117207bc18b27d2147417381df04f603dc100832d085205f434a83ac83630fc41bf801b070a06c20c7c1a70dca063a0d3c1b72469063e0c7837f00360e141f881a7036305cc0aa8566834f063c0d384750a5606dc1bf913501021acc1c2869d03b2108a0d3c38506fe006c0c783f1226a020407781b10c4a069a0d8c1b7031e0dfc00d83f1036203bc29f86de8363)) (q (ReplayFast.packedGroup 6 0xec12c808f29560b2a01dc6a5007d00d62ba802d8a524ebc2be83cb00ee080c016802900c6152405f80f906fa01741bc825701463dac10682f90e3a18ac785807505a6063c0ba8153024211ec1918141219200ec01a8d6880ef14a403b8203005202ec06e857d051244342f1836703e901de031836701f1018e101802d025e4f1c03b852900fe15f43ae805c80c347143904041834614942aa402385ea1b9c00b8add03461c8456e8525168a201c37b828f0aa5005e2ce83b70022005c5558a970bee073a00bc3b70bee005c2908161208a03541a48a2f238a2ce408390fe802f2d2407788d511a603f434d8493076e17dc305841b00c61b140118757083e018440287fd035a06bc3c99171041e0f9c4fd86f306ae02d43c487050082005c20940638836235446983b706920d2c51791c515ba0f440688b45297a201c26984d70dee155c0d7809d176a0d5c11380b50b3e18a45dc40618836182c07e869b076e17dc36280230eae107c40287fd035606b40d7874920060f9c030897f007e08941b580c5145e49ac0c9806280c32354469823d013a09941ab822728ea02d436e8a2f0c52018207ec3b70dce2c445828521055e17dc008842f01fa1ff483e92a502c202ca083c67104a103f602586be81f303e423440c38d4601fc273811d02561224061917c81f3164c4eb40f785e2165a075c1bb0319038e7d78e0903423a9a06bc23d02e2075c13d40d5863a0952068c5f7079a1f8437a80d1168a2b72065c67b168a1e9439240c3871e22ba009c0651735004631380108003000400940bd8c4e0e02045c08b002502e65a980128047189c01140af887e004a056c627037902a631382c681434814009409f8c4e1f4a04dc48b0025026617f801281274fa400940919492004a046c62711e1021631382b68107212c009407b878e004a039c607002501be31383e480db1b94009406b8f9e004a034c61f00250196300801280bb1bb4009404b8ce219f451740218236252c15085230ec6255a00fc6ed002603f4189806900ca0634961881d239e17bc03d816302d60b9416780390512158409986a30cde01b4025806b00ba008400f895e80db4f2c17d84c304f901ae262804b0d1a464c035404b8192003431981f9009607c2035d34b002501a63d8806586721bb4163400ba0ee002c00989cd0b62271a005d1cf0016000437683890dca058c21385ef0676001c00086ed0712056416782e500d600cc87184f50d6e0194351811680cb056416782e500d600cc87184f5074209f41e084ad0e29001e167822d0cb201a4003817500c901a6167822d0cb205e4032c54304f6244a003c0070a860a42005c42705ca0b3c0db80650dca41dc0ae816302e605bc0b88033062a07741c291cf067601a44b58489071e002c1689349077e26ac4cf89a3037e0ffa034c5ef070a0b3c35b801b046211e405484af0741019600883d680bb008448b405989aa027a02bc5210661014e1ad811880a3176402e404ba8660cfa015c44d0791007e13283c2802700ac596804b003e13e400986e7029d004e00f816100260c1413487fd20fa400c1cf82530dce2d3a009c01301060c140258349238a28b2025c04b165a00ae1828051238a00ac9af8fef16521a3402c89a5122a0d34029805680b30c14015805126be471451693a112a100ae0598051238a00aa02bc3050bfe46cc93e401f803e2c0c0288097291614ac012805680570c141568a2c804b0da44ea401f9606004c182802b16521b9c032948b003e2e544f28a9d06b60a9c5238293171616845c2401fa91601941828b2900d24714012880f0dea016400f80b306924ad202cc68d060a19c436085c3060a28b402c8a86804b2ca48ee835b004901a63738b2c80a71854307805280cb014413286e7060a2ca42138787238a2cb434691e9101e3fac0598375145900ae5878051238a28b4157948b150e01941b48b29099e0c141a4802b0856272c2bb83571f0a3e1c2a7801b1dd500ae032867f060a4684930801300550196028842700af28b45968305055a2a1a028c013010500561a585ba802700540098b2c802b014418280150d320ab41ad80570ffa3f5c07b401f860a007c92c91b680af005418285250a92115492f91590b8641ec408877d01d60c1400a85250cf60c7c202810b0e4a2e7c04b8bb280a3005400983050a4a02cc9af828b00a229c44ca919f0ffa41f40c5907728a22efa028d35f060a0054292867b00a20d7402b8b21211e203c37a91a71fde245202bc05106ba0054182935f03d624542ff818b20ee1a3c4fc405180a21ff47eb91b5211e41e4029c0531641014600a830526be149433d925f234e170ca5b907702d625f2009cb290d66004c025836900ca015c12e8a2d060a0144581405780ca004c02583690d360c1400a852522e201c4034805722460402034c305284601444d240658026012c1b48305002a149429d809728d61be488c89cb00af0c142bb835720ea28f2009c455002a1524276801103461a741b4805722e249047d68065135a2a54009945280cb0c1400a85490346149433d84550d520d5c4f789db140a054421c82b906520674361405788aa00542a484ed00960abc34e8011060a0054292867b008a1e6437a872523c2042c1a4807d1459012e00880b2808b1a442a481a30f4e1f1c3f8906f0aa6) (ReplayFast.packedGroup 6 0x6943928125024e10641dc871e800b47140068031003a02cc30a8005054e124c365891d144a01942958445000227842a2910d275e17bc2f1809b011e02440579443001100460308a26801b006c17580030166007c1db800d06ce3f6c05c82a0801b004400f83b70d1a0bdc006807306350036010880f1fd6000c05982f706b2006c17580f1003e0edc00888150dee20443cd88130f261d4417080b3057619dc0068377081a03d40ae868d05d2089c1ac861709260f5416d83e902c2057c18d85ad016a1f740f181e50056046c99483f7082a0eec00c402ba3220c5c26a80e9009a40f2008c021101e3fac408801b05d6007c1db800d000602cc15d86cb055e004417b835901e205741f480f3023604a405082e080230edc917801080430edc3e0831a803f003400ec6cb02f9006e00686cb02fa471408d800d06ee0edc02c82f5012e0abc14580b306b6477440880a100230b842d0822e801b0174005c06f076d001e036800b000e14745b48369001a1a74036841b06361dd437a80110b4e2b44310924124f209fc022809e801b14ac08d400b80da2c442d88094800f01b4003811b238a0e74036841b063617dc00888b128ea28549178b690b4e2b42003c06d002222c422a800d0016112c102853b073a1454340815d000e106c18d85f7226d002e22a800a801b0d544ea800b8e4201b41c8841b013e046c18d8b450a4a19ec40180cb0efa042c0d2839b06d207541b4869d08360c6c5a286f50a4a0044458806706e601145b44007873a0aec56f8377015a1a041994003a0ee001c1b08003059e06dc0b182e50066473c164914b291600e400585610056151a005d15701f1000e0b1948b06c2000c01c817d000200340b781b302e6002c1c2801b0a823e2c8418e4f1ebe493c7bc400d8072001c1b091cf2916150c21e80f8800f03fc003814902aa002e145816f26be05c41c38361000606dca4582e5036a473c0b982cf0066002c00e8243129e003427283a909110036145836105924d7c001840b00aa08840f481f3145e1684494400b86c2000c01c821e800f03fc145836105924d7c35b8007001a452c167805d239e00ec2f782390d4604d4019800b003e40ec054818c803f066c07084b700ea0e62005d35f02ea05e43d88007239e0d849af82c9229600ec0ba9157059e04cc249828b006a00342a480030182037c1c482fb03f611540cd800b09c612dc1268051014e0614166801f01b2013c86e401f9db23d6401b8f5a801b001c145836105924d7c001914b059e017401a800d017a090c4a785b100bd00369af83ea800f4d7c00383eb06c20b3c07f91cf047200cc001935f000e05ac2f78fef007604d40e986a302660a2c01a846d059200e403182a904fa0e642a1803f07823e8477d8f331be2359c7d6840b008e021c0a183df01ca03340644007800e14747f7815d05160d849af80030072522c8e7817902ee0b3c01a807722ae00347998d671c9e091416e8925065e24c41a1890e800f3fbc01c948b0a860d84145935f059e00d48e78003042e1c848ab800b1e6637c405a8b4b146e07344ad400386aa00bc001803900b6001c00f80f8800f473c11c85ef20ee0d5416782c926be00bc7f780ff00761a8c03c827d000e0e0c01f400786aa3fbc017935f20ee00ec16780ff239e08e41c482fb0042016c0018039026a04cc019828b0bde0e641e081fb291609b4003403b80761b3c03f4079a39e000c01c807902fa000404c407f80020e2203cc355059e473c11c907701fe00cc1c985ef059200bc00186b703a6241403181910eca0e22031c6b70c9e018a03bc039003d018e03a818d08fe0ce202dd0771fde446201ac65927160e22017c003004241dc0b981b329160a2c9af8fef25020b241aa82cf070a0e1c01780350806038a01ac355070a0b2483b81b3044200e4001817d239e06d41c391db006a015403d948c806b02042168098805f05c406b827b204a034c1094021a916000c01a401fa916150a001c1b700ba000c0108fef06aa00e403c801f00b611b407c935f059e00ec164828b005e1a8c01f8383018e017c0fd85a700160d74434401f803e0d5401080f91fde040200fd35f06aa008403c80031fde4c1c16484b10516138c167801f007d000e1aa82cf000600847f7838500f2059c03180f90d9e03fc17d833d0bc1018e1aa8100800706dc1aa8003059250fa001c35500ba4d7c7f78389010a023405480210d6e07cc5b982c90d4241dc0bf800301ca0a2c075857c80433fbc1aa86b7036e0174054856126be0b2483b91cf05ca058c167833d0bde00cc03186a3026a00ac0959347073201d40c680210bc24f9417d83888043018c3518355059e0b240db8fef004200fe484838880430d547f7856105920b3c172907702c600cc031802b0072017488c815d015207b4145935f07060bec03b803f0042169c03f835d049a29ac1a6835080ff3fbc4e4407786aa3fbc02e828b0072002c1ae93c5166101d609e81b880571a8c015871480c7017405481ed0072151a01dc6cf23b602341c440358072150a017c361026500b629b8029836e00a435180970a52080c27d93af0bde178c016819b09c649dc91c80f705c500b6014852903f60412014c05d00c601dc1018029005a4dec07c871d0a5216a401a80a506fa0de412b86d91ed60834067802f02ea))) (q (q (ReplayFast.packedGroup 5 0x28cc058802722a201f404582c1022a003c3518135021a05b46424007800602cc0068161000e01b4008813b0a420a7c00480d502360d248e2891d0cfe2672008c161002e1c840088671238a010c15d812d138a19fc4a6400d800e02cc0368023002e471451280430b4e270c9178b00800f02cc0368007001a046c8e2933700360abc1c8801906d2007c2678fa506ae008400e899c8043006c15784cf00da0e4499b91c5000e19fc5318f90803f471402582af15aa28bc30582bb269a010c40287fd139a1e4c801867f245e254c591812d24d60ef40cf8412803b0d247c8401b8a56009200cc0b300da003408d91c5144e2c442d38043161a48bc4e2400d88aa1c8433d800700da14945a288070dee3ffc157869b089614ec8b89467001a52f499b80bf0346380c05a89cc801b001c0368b45100e1bdc7ff82af0d3614ec8b885f7016601c450f9475137900262fb9044800b000c0068019238a046c002805d0c1202cc1ad94b70bee19ec00486ab003a00b415780890d2a10e44098811101e1d443d48049003e27344418b1b15aa089c2bf82d5016a4644326801b0fb9007e00c91c50236001400681b7063e017430480b306b652dc00e802d055e10e434a8009011220443d480490f36204c3a880db0052158409b82d30b6216bc9e889c7159e21bc1da85bd0dfe089c14d9190803b0014176805c803302cc00682ad000a06dc00480b3001a28bc4ce8843107e1a3411383590ba6204c3a88019144a1ad402e85290bee169c50f8a2b016a464435087dd03c21cec00d818102ba061c28c82872076195433580fb0619006e32482bd057e040c90383f907fa1cfa00cc0b3001226742e9880f1fd6418c1b28a1e801302cc002800d055a0174304813106ce00140048293063e531c15289ae80132474517925903dd0016059835b000a003405982a7001228ac51785a11451001600282af0166003404b91c502361c841f08018801300248e286cb02fa003405982a7000a0abc51791dd101e284c48e8009010601ec00d851d018601540558083012601ac11581da8037003405982a723ba203c37a91591451002600282af02361c84004800d023614940598097003300640298b0480331a34533914501d9002600685250cf602cc1538843107e28bc50f868d007a453c26a87ef083210742b487810d4d001600286950166003436882a7102220543be87a90dee002408d867b08720124390810f0a4e14947ff91670e4a535418c810b075d002600680b3054e00148e28a1e800b02cc00682a70022003405982a727d6205437b880f0dea20443d4877d0d2a001408d867b0a4a1dac8378fff200a) (ReplayFast.packedGroup 2 0x60028001161202cc0028b31001228cc2bb89d100d20d9c007801312ad003e0028b150ce20d2436188070dee1ff480182bb112a45ac05b8193008200361258b1e8013001458a809701ce01f4157808b02360f3c0858957021210e400a40018002001458a80b309f2058409d852112ae019459880570692)) (q (ReplayFast.packedGroup 1 0x1c0be8005162a225405980010a4a05ec8e28a330012255c0068ff080130014032800913a201a41b38b9a801300140bd91c514660d5c9ce85fb163d) (ReplayFast.packedGroup 0 0x8005067e01b4005800180021b9c02e8005166216c458f40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28263 : (runProg 6 (evenMask 217) (s28263,get4 s28263 0) p28263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h38 h47 h52 h64 h78 h91 h94 h96 h102 h103 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z5296,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1893 u38 38),Z5994,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u117 Z2783 117),Z7023,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4500 u38 38) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R (R Z5525 u38 38) u102 102),Z1165,Z1165⟩,⟨Z2180,Z6274,Z2180,Z2180⟩,⟨(R u57 Z2956 57),Z7232,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),(R (R Z5682 u38 38) u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2320,Z6582,Z2320,Z2320⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z5170,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1649 96),Z5773,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6903,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3635,(R Z7727 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5353 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2047,(R Z6062 u94 94),Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z7078,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4540 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),Z5552,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2215 u47 47),Z6336,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7275 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z490,Z5078,Z490,Z490⟩,⟨(R u91 Z1423 91),(R (R Z5698 u38 38) u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2351,Z6660,Z2351,Z2351⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z722 15),(R Z5202 u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1734 u38 38),(R Z5805 u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2668 52),Z6933,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3708,(R Z7773 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4266 u38 38) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z5371 u103 103),Z1088,Z1088⟩,⟨Z2105,Z6126,Z2105,Z2105⟩,⟨(R u57 Z2920 57),(R Z7131 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,(R Z4600 u114 114),Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5584 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2240,(R Z6410 u94 94),Z2240,Z2240⟩,⟨(R Z3180 u64 64),(R Z7392 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5112 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),(R (R Z5722 u103 103) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2450 u79 79),Z6749,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3500,(R Z7588 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5249 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5835 u124 124),Z1788,Z1788⟩,⟨(R u52 Z2692 52),Z6959,(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3741,(R Z7827 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1127 u94 94),(R Z5406 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2158,Z6202,Z2158,Z2158⟩,⟨(R u121 Z2939 121),Z7183,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4653,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R (R Z5666 u38 38) u102 102) u114 114),Z1313,Z1313⟩,⟨Z2268,(R Z6494 u94 94),Z2268,Z2268⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7431 u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5146 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5749 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u128 Z2486 128),(R Z6839 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3563,(R Z7664 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z917,Z5269,Z917,Z917⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5864,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2743 117),Z6987,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),Z5309,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1978,Z6010,Z1978,Z1978⟩,⟨(R u53 Z2808 53),(R Z7031 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4504 u38 38) u102 102) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R (R Z5529 u38 38) u102 102) u124 124),Z1176,Z1176⟩,⟨Z2184,(R Z6284 u47 47),Z2184,Z2184⟩,⟨(R (R Z2998 u114 114) u124 124),Z7242,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R u91 Z1389 91),(R (R Z5686 u38 38) u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2328,Z6606,Z2328,Z2328⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5180 u114 114) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5777 u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u52 Z2576 52),Z6908,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3642,(R Z7737 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4174,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5357 u38 38) u102 102) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2056 u38 38),Z6078,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2875,Z7089,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z262 78),Z4556,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1213 96),Z5562,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2221,Z6354,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7295,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),Z5083,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1448,(R (R (R Z5702 u38 38) u102 102) u124 124),Z1448,Z1448⟩,⟨(R u78 Z2378 78),Z6676,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3462,(R Z7527 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5206,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1740,(R Z5817 u114 114),Z1740,Z1740⟩,⟨(R u52 Z2672 52),Z6937,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3719,(R Z7784 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4290 u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,Z5380,Z1100,Z1100⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z7139,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4612 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2244,Z6430,Z2244,Z2244⟩,⟨(R Z3209 u94 94),Z7403,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5129 u38 38) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,(R (R Z5729 u103 103) u124 124),Z1507,Z1507⟩,⟨Z2454,Z6781,Z2454,Z2454⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z5253 u38 38) u102 102),Z864,Z864⟩,⟨Z1805,Z5843,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6967,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3760,(R Z7843 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4483 u38 38) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z5410,Z1135,Z1135⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z7193,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,Z4665,Z387,Z387⟩,⟨(R Z1336 u94 94),(R (R Z5670 u38 38) u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2279,Z6514,Z2279,Z2279⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7441 u47 47),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u78 Z634 78),Z5153,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5755 u114 114),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u128 Z2490 128),(R Z6860 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3586,Z7678,Z3586,Z3586⟩⟩,⟨⟨Z940,Z5275,Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z5872 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R (R Z6998 u47 47) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5328 u38 38) u102 102),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R Z2001 u47 47),Z6030,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),Z7047,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4508 u38 38) u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5535 u103 103),Z1180,Z1180⟩,⟨Z2188,Z6306,Z2188,Z2188⟩,⟨(R u57 Z3002 57),(R (R Z7254 u47 47) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z464,Z5059,Z464,Z464⟩,⟨(R u91 Z1393 91),(R (R (R Z5690 u38 38) u102 102) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z6620 u47 47),Z2339,Z2339⟩,⟨Z3380,(R Z7483 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z707 15),Z5186,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R Z5783 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6913,Z2639,Z2639⟩,⟨Z3680,(R Z7754 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4179 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5361 u38 38) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6090 u47 47),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u128 Z2894 128),Z7107,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z289 15),Z4574,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1223 96),Z5567,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7304 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z5087,Z546,Z546⟩,⟨Z1469,(R (R (R Z5706 u38 38) u102 102) u124 124),Z1469,Z1469⟩,⟨(R u78 Z2390 78),(R Z6692 u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3471,Z7535,Z3471,Z3471⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5225,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5823 u114 114),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u52 Z2677 52),(R Z6943 u47 47),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3729,Z7797,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4374 u38 38) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5395,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6158 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z7155 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4634,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z6454 u94 94),Z2250,Z2250⟩,⟨(R (R Z3234 u47 47) u64 64),Z7411,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5134 u38 38) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5736 u103 103),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2472,Z6797,Z2472,Z2472⟩,⟨Z3540,Z7637,Z3540,Z3540⟩⟩,⟨⟨Z887,(R (R Z5257 u38 38) u102 102),Z887,Z887⟩,⟨(R Z1817 u103 103),(R (R Z5854 u114 114) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),Z6975,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4490 u38 38) u102 102) u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1152,Z5414,Z1152,Z1152⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4678 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1340 u94 94),(R (R (R Z5674 u38 38) u102 102) u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2291 u124 124),(R Z6542 u94 94),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,(R Z7449 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z680 78),Z5158,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1594,Z5760,Z1594,Z1594⟩,⟨Z2495,Z6886,Z2495,Z2495⟩,⟨Z3595,(R Z7691 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u91 Z948 91),(R Z5282 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z7006 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3934,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z5333,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2035,Z6046,Z2035,Z2035⟩,⟨(R u53 Z2822 53),Z7071,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4524 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,(R Z5540 u103 103),Z1189,Z1189⟩,⟨(R Z2210 u47 47),Z6322,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),Z7261,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z476,Z5072,Z476,Z476⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5694 u38 38) u102 102) u114 114),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2346,(R Z6642 u47 47),Z2346,Z2346⟩,⟨Z3415,Z7503,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z713 15),Z5192,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1706,(R Z5787 u124 124),Z1706,Z1706⟩,⟨(R Z2662 u116 116),Z6921,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3692,(R (R Z7760 u47 47) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4223,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5367 u103 103) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),Z6110,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2908 u116 116),Z7119,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z328 u79 79),Z4584,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,(R (R Z5574 u114 114) u124 124),Z1235,Z1235⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨Z3158,(R (R Z7359 u47 47) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z5106,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R (R Z5714 u103 103) u124 124),Z1473,Z1473⟩,⟨Z2433,(R Z6721 u94 94),Z2433,Z2433⟩,⟨Z3491,Z7567,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z5232 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1776,(R Z5829 u124 124),Z1776,Z1776⟩,⟨(R u52 Z2681 52),Z6952,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3735,(R Z7809 u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4393,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1123 u94 94),Z5402,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2149,Z6178,Z2149,Z2149⟩,⟨(R u121 Z2935 121),Z7173,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4644,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,(R (R (R Z5662 u38 38) u102 102) u103 103),Z1300,Z1300⟩,⟨Z2258,Z6474,Z2258,Z2258⟩,⟨(R u128 Z3244 128),Z7425,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5140 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1568,Z1568⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6815 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3546,Z7654,Z3546,Z3546⟩⟩,⟨⟨(R Z913 u114 114),(R Z5263 u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1827 4),(R Z5858 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6979 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4496 u38 38) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1158,Z1158⟩,⟨Z2176,Z6258,Z2176,Z2176⟩,⟨(R u57 Z2951 57),Z7209,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4683 u114 114) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R Z5678 u38 38) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2295,(R (R Z6558 u47 47) u94 94),Z2295,Z2295⟩,⟨Z3339,Z7457,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z687 78),Z5165,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5768 u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2499 128),Z6896,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3603,(R Z7702 u47 47),Z3603,Z3603⟩⟩,⟨⟨(R u91 Z961 91),Z5288,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1883 53),Z5978,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2757 53),Z7017,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z5299 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5998,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),(R Z7024 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4501 u38 38) u102 102) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R (R (R Z5526 u38 38) u102 102) u114 114),Z1167,Z1167⟩,⟨Z2181,Z6278,Z2181,Z2181⟩,⟨(R u121 Z2978 121),(R Z7235 u47 47),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R (R Z5683 u38 38) u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2321 u47 47),(R Z6590 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5174,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5774 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6905,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3637,(R Z7733 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R Z5354 u38 38) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2050,Z6066,Z2050,Z2050⟩,⟨(R u117 Z2845 117),(R Z7079 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4544 u103 103) u124 124),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),Z5555,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,(R Z6338 u47 47),Z2216,Z2216⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7280 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z493,Z5079,Z493,Z493⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z5699 u38 38) u102 102) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2354,(R Z6662 u47 47),Z2354,Z2354⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5203,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1735 u38 38),Z5807,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2669 52),Z6934,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3710,(R Z7779 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4267 u38 38) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,Z5375,Z1090,Z1090⟩,⟨(R u121 Z2112 121),(R Z6130 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),(R Z7133 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4604,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5585 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R Z3181 u64 64),Z7398,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z5114,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R Z5723 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6755,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5250 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5838 u114 114),Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6961 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4474 u38 38) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1128 u94 94),(R Z5407 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,⟨(R u121 Z2940 121),(R Z7185 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4655,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5667 u38 38) u102 102),Z1316,Z1316⟩,⟨Z2269,Z6502,Z2269,Z2269⟩,⟨(R u128 Z3298 128),(R Z7434 u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u78 Z631 78),Z5148,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1581 96),(R (R Z5750 u103 103) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2487,(R Z6842 u94 94),Z2487,Z2487⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩,⟨⟨Z924,Z5270,Z924,Z924⟩,⟨(R u4 Z1836 4),(R Z5866 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6989 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5310 u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1984,Z6014,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7038,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4505 u38 38) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R (R Z5530 u38 38) u102 102),Z1177,Z1177⟩,⟨Z2185,Z6294,Z2185,Z2185⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩,⟨⟨Z440,(R Z4724 u124 124),Z440,Z440⟩,⟨(R u91 Z1390 91),(R (R (R Z5687 u38 38) u102 102) u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z6610,Z2330,Z2330⟩,⟨Z3375,(R Z7476 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5183,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,⟨Z3649,(R (R Z7738 u47 47) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4175,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z5358 u38 38) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6082,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u52 Z2878 52),Z7091,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u78 Z268 78),Z4560,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1217 96),(R Z5563 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7296,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z5084,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1450,(R (R Z5703 u38 38) u102 102),Z1450,Z1450⟩,⟨(R u78 Z2381 78),(R Z6678 u47 47),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3465,(R (R Z7528 u47 47) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z758,Z5207,Z758,Z758⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5820 u124 124),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u52 Z2673 52),Z6940,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3722,Z7787,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,Z5383,Z1101,Z1101⟩,⟨(R u121 Z2121 121),Z6146,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7140,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4616,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,Z6434,Z2245,Z2245⟩,⟨Z3211,Z7405,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5130 u38 38) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R (R Z5732 u103 103) u114 114),Z1509,Z1509⟩,⟨Z2465,Z6785,Z2465,Z2465⟩,⟨Z3534,(R Z7620 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z875,(R (R Z5254 u38 38) u102 102),Z875,Z875⟩,⟨(R Z1813 u103 103),(R Z5851 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6968 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4484 u38 38) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5411,Z1137,Z1137⟩,⟨Z2163,(R Z6222 u47 47),Z2163,Z2163⟩,⟨(R u121 Z2944 121),Z7194,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4668,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R (R Z5671 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2281,Z6518,Z2281,Z2281⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7444 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5154 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1588 96),Z5756,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2491,(R Z6875 u47 47),Z2491,Z2491⟩,⟨Z3589,(R Z7679 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R Z941 u27 27),Z5276,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z5895,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z7003,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z5329 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2002 u47 47),Z6034,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2819 53),(R Z7050 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4510 u38 38) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R (R Z5536 u103 103) u114 114),Z1181,Z1181⟩,⟨Z2189,(R Z6310 u94 94),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7257,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z5061 u38 38) u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1394,(R (R Z5691 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2342,Z6630,Z2342,Z2342⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z708 15),Z5188,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),Z5784,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6914 u47 47),Z2658,Z2658⟩,⟨Z3684,(R Z7755 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4206 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z5362 u38 38) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2081 u103 103),(R Z6092 u47 47),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2899 128),(R Z7108 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z295 15),Z4575,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1226 96),Z5568,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,Z6374,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7337,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5103 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R (R Z5707 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u78 Z2393 78),Z6716,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3472,(R Z7536 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5228,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1765,(R Z5824 u114 114),Z1765,Z1765⟩,⟨(R u52 Z2678 52),Z6947,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3730,(R Z7800 u47 47),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4375 u38 38) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z5397 u114 114),Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z6160 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7160 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4637 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R (R Z5659 u38 38) u102 102) u103 103),Z1288,Z1288⟩,⟨Z2253,Z6462,Z2253,Z2253⟩,⟨(R (R Z3235 u47 47) u64 64),Z7414,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5135 u38 38) u102 102) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5737 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6798,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3542,(R Z7643 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z891,(R Z5258 u103 103),Z891,Z891⟩,⟨Z1818,(R Z5855 u114 114),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6976,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4491 u38 38) u102 102) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5415 u124 124),Z1153,Z1153⟩,⟨Z2173,Z6242,Z2173,Z2173⟩,⟨(R u57 Z2948 57),(R Z7199 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4679 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1369 91),(R (R Z5675 u38 38) u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2292 u124 124),(R Z6546 u94 94),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3327,(R (R Z7450 u47 47) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z682 78),(R Z5159 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1597 91),Z5761,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2496 128),Z6888,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3596,(R Z7693 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u91 Z952 91),Z5285,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),Z5966,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7009,Z2753,Z2753⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3942,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z5336,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z7074,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4528 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1192,Z5544,Z1192,Z1192⟩,⟨(R Z2211 u47 47),Z6326,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7262 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z478 78),Z5074,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R (R Z5695 u38 38) u102 102) u114 114) u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2347,(R Z6644 u47 47),Z2347,Z2347⟩,⟨Z3417,(R Z7509 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z716 15),Z5194,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,Z5789,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6923,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3696,(R (R Z7763 u47 47) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4228,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1070,(R Z5368 u103 103),Z1070,Z1070⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),Z7122,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4588,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5575 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R Z6390 u47 47),Z2237,Z2237⟩,⟨Z3177,Z7365,Z3177,Z3177⟩⟩,⟨⟨(R u4 Z557 4),Z5107,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1490,(R Z5715 u103 103),Z1490,Z1490⟩,⟨Z2439,Z6725,Z2439,Z2439⟩,⟨Z3493,(R Z7568 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z825 1),Z5233,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1777,Z5830,Z1777,Z1777⟩,⟨(R u52 Z2683 52),Z6953,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3737,(R Z7812 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4398 u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1124 u94 94),(R Z5403 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z7176,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4648,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z5663 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2264,Z6478,Z2264,Z2264⟩,⟨(R u128 Z3245 128),Z7428,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z595,(R Z5141 u103 103),Z595,Z595⟩,⟨(R u15 Z1569 15),(R (R Z5741 u103 103) u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2483 128),Z6820,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3547,Z7655,Z3547,Z3547⟩⟩,⟨⟨(R Z914 u114 114),(R Z5264 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5859 u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2740 117),Z6983,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4497 u38 38) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R (R Z5522 u38 38) u102 102),Z1160,Z1160⟩,⟨Z2177,Z6262,Z2177,Z2177⟩,⟨(R u57 Z2952 57),(R Z7212 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4696,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5679 u38 38) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2316 u47 47),(R (R Z6560 u47 47) u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3341,(R Z7458 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z689 78),(R Z5166 u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1640 96),Z5769,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2500 128),(R Z6898 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3606,Z7719,Z3606,Z3606⟩⟩,⟨⟨Z966,(R Z5289 u124 124),Z966,Z966⟩,⟨(R u53 Z1885 53),Z5982,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z7018,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5303,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u117 Z1917 117),Z6002,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2805 u102 102) u114 114),Z7027,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨Z175,(R (R (R Z4502 u38 38) u102 102) u124 124),Z175,Z175⟩,⟨Z1169,(R (R Z5527 u38 38) u102 102),Z1169,Z1169⟩,⟨Z2182,Z6280,Z2182,Z2182⟩,⟨(R u121 Z2979 121),(R Z7238 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4713,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z5684 u38 38) u102 102) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2322,(R Z6592 u47 47),Z2322,Z2322⟩,⟨Z3357,(R Z7471 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z700 78),Z5176,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5775 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6906,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,(R Z7735 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5355 u38 38) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2052 u38 38),Z6070,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2847 117),Z7083,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4547 u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 Z1210 96),Z5559,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,(R Z6340 u47 47),Z2219,Z2219⟩,⟨(R u52 Z3072 52),(R Z7284 u47 47),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u15 Z500 15),Z5080,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5700 u38 38) u102 102),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2360,(R Z6664 u47 47),Z2360,Z2360⟩,⟨Z3425,(R Z7522 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5204,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1736,Z5812,Z1736,Z1736⟩,⟨(R u52 Z2670 52),Z6935,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3713,Z7782,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z4276,Z88,Z88⟩,⟨Z1093,(R Z5376 u114 114),Z1093,Z1093⟩,⟨(R u121 Z2115 121),Z6134,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),(R (R Z7134 u47 47) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4607,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5586,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨(R Z3182 u64 64),Z7399,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R (R Z5726 u103 103) u114 114),Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6761 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3505,(R Z7609 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5251 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,(R Z5839 u114 114),Z1793,Z1793⟩,⟨(R u53 Z2724 53),Z6964,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3758,(R Z7834 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4476 u38 38) u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨Z2160,Z6210,Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z7190,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4656,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z5668 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2270,Z6506,Z2270,Z2270⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7438,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u78 Z632 78),Z5149,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1583 96),Z5753,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2488 128),(R (R Z6845 u47 47) u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3583,Z7674,Z3583,Z3583⟩⟩,⟨⟨Z930,Z5273,Z930,Z930⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5868,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2745 117),(R Z6992 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z5311 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1990,(R Z6018 u47 47),Z1990,Z1990⟩,⟨(R u53 Z2810 53),Z7042,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4506 u38 38) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z5531 u38 38) u102 102),Z1178,Z1178⟩,⟨Z2186,Z6298,Z2186,Z2186⟩,⟨(R u57 Z3000 57),(R Z7245 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4732,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1391 91),(R (R Z5688 u38 38) u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2334,Z6614,Z2334,Z2334⟩,⟨Z3376,Z7479,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5184 u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5780 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩,⟨Z3651,(R Z7742 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4177 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R (R Z5359 u38 38) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6086,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R Z2883 u64 64),Z7095,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),Z4572,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1219 96),Z5564,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2223,(R Z6362 u94 94),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7298,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z5085 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1452,(R (R Z5704 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u78 Z2384 78),(R Z6680 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3469,Z7533,Z3469,Z3469⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5223 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1762 u114 114),Z5821,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u52 Z2674 52),Z6941,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3726,(R Z7788 u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4299,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,Z5390,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7141,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4624,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5656 u38 38) u102 102) u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2246,(R Z6440 u47 47),Z2246,Z2246⟩,⟨(R (R Z3232 u47 47) u64 64),Z7407,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5131 u38 38) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R Z5733 u103 103),Z1518,Z1518⟩,⟨Z2467,Z6787,Z2467,Z2467⟩,⟨Z3536,(R Z7624 u47 47),Z3536,Z3536⟩⟩,⟨⟨Z882,(R (R (R Z5255 u38 38) u102 102) u124 124),Z882,Z882⟩,⟨(R Z1814 u103 103),Z5852,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),(R Z6972 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4488 u38 38) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z5412 u124 124),Z1146,Z1146⟩,⟨Z2164,(R Z6224 u47 47),Z2164,Z2164⟩,⟨(R u121 Z2945 121),Z7196,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4674 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z5672 u38 38) u102 102),Z1338,Z1338⟩,⟨(R Z2289 u124 124),(R Z6524 u47 47),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7447 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R Z651 u79 79),Z5155,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u91 Z1590 91),Z5757,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 Z2492 128),(R Z6878 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3591,(R Z7682 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R Z942 u27 27),Z5277,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z7004,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z5330,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),Z6038,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),Z7062,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4511 u38 38) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5538 u103 103),Z1182,Z1182⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z7259,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z472 78),Z5069,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1409,(R (R Z5692 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2344,Z6634,Z2344,Z2344⟩,⟨Z3412,Z7501,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z710 15),Z5189,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1698 65),Z5785,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6917,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3686,(R (R Z7756 u47 47) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4208 u38 38) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5365 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2082 u102 102),Z6102,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u128 Z2900 128),Z7109,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4578 u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),Z5570,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7340 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5104 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5708 u103 103),Z1471,Z1471⟩,⟨(R Z2395 u102 102),Z6717,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3488,Z7540,Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5229 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1770,(R (R Z5825 u114 114) u124 124),Z1770,Z1770⟩,⟨(R u52 Z2679 52),(R Z6949 u94 94),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3732,Z7803,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4376 u38 38) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z5399,Z1118,Z1118⟩,⟨Z2136,Z6170,Z2136,Z2136⟩,⟨(R u121 Z2933 121),(R Z7164 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4639 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1291,(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),Z1291,Z1291⟩,⟨Z2254,Z6466,Z2254,Z2254⟩,⟨(R Z3237 u47 47),Z7417,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5136 u38 38) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R (R Z5738 u103 103) u114 114),Z1553,Z1553⟩,⟨(R (R Z2477 u47 47) u64 64),Z6800,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3543,(R Z7646 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z895,(R Z5261 u103 103),Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z5856 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6977,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4492 u38 38) u102 102) u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5416 u124 124),Z1155,Z1155⟩,⟨Z2174,Z6250,Z2174,Z2174⟩,⟨(R u57 Z2949 57),Z7204,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4680 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1370 91),(R (R Z5676 u38 38) u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2293 u124 124),(R Z6550 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z683 78),(R Z5162 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1637 96),Z5764,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2497 128),Z6889,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3601,(R (R Z7694 u47 47) u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u91 Z954 91),(R Z5286 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1865 u116 116),Z5970,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2754 53),Z7010,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z5339,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2039,Z6054,Z2039,Z2039⟩,⟨(R u117 Z2834 117),Z7076,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z225,(R (R Z4532 u103 103) u114 114),Z225,Z225⟩,⟨(R Z1203 u32 32),Z5547,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),Z6330,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7269 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5076 u38 38) u102 102),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z5696 u38 38) u102 102) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,⟨Z3418,(R Z7512 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5196 u38 38) u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1720,Z5800,Z1720,Z1720⟩,⟨Z2665,(R Z6929 u47 47),Z2665,Z2665⟩,⟨Z3706,Z7771,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4247,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R Z5369 u103 103),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6118,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7124,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4592,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1253 57),Z5582,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2238,Z6402,Z2238,Z2238⟩,⟨Z3178,(R Z7367 u47 47),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z560 4),Z5108,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),(R (R Z5719 u103 103) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2448 u103 103),Z6733,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3495,Z7574,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5247 u38 38) u102 102) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5833,Z1782,Z1782⟩,⟨(R u52 Z2684 52),Z6955,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3738,Z7818,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4406,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R Z5404 u114 114),Z1125,Z1125⟩,⟨Z2154,Z6190,Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z7177,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4649 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z5664 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2266,(R Z6482 u47 47),Z2266,Z2266⟩,⟨(R u128 Z3247 128),Z7429,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z599,(R (R Z5142 u103 103) u114 114),Z599,Z599⟩,⟨(R u15 Z1573 15),(R Z5745 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2484,Z6823,Z2484,Z2484⟩,⟨Z3548,Z7656,Z3548,Z3548⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5265 u103 103) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5860 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6985,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4498 u38 38) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R (R Z5523 u38 38) u102 102),Z1161,Z1161⟩,⟨Z2178,Z6266,Z2178,Z2178⟩,⟨(R u57 Z2953 57),(R Z7224 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4698 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1377 91),(R (R Z5680 u38 38) u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2318 u47 47),Z6570,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z691 78),Z5168,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5770,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2502,Z6901,Z2502,Z2502⟩,⟨Z3613,(R Z7720 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z970,Z5290,Z970,Z970⟩,⟨(R u53 Z1887 53),Z5986,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),(R Z7019 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z5308,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6006,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2806,(R Z7028 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4503 u38 38) u102 102) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,(R (R Z5528 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2183,(R Z6282 u47 47),Z2183,Z2183⟩,⟨(R u121 Z2982 121),Z7239,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1388 91),(R (R Z5685 u38 38) u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6602,Z2325,Z2325⟩,⟨Z3359,Z7474,Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5177,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5776 u114 114) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6907 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R Z7736 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4171,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5356 u38 38) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2053 u38 38),Z6074,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2859,Z7086,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z256 78),(R Z4548 u103 103),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1212,(R Z5560 u114 114),Z1212,Z1212⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨(R Z3075 u64 64),(R Z7287 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z5081,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1447,(R (R Z5701 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2375,Z6674,Z2375,Z2375⟩,⟨Z3430,(R Z7525 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5205 u124 124),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R Z1738 u38 38),(R Z5815 u124 124),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u52 Z2671 52),(R Z6936 u94 94),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3718,Z7783,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4280,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z5378,Z1098,Z1098⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z7137,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4610 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨Z3183,Z7400,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5128 u38 38) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5727 u103 103),Z1505,Z1505⟩,⟨(R (R Z2453 u79 79) u103 103),Z6779,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3530,(R Z7615 u47 47),Z3530,Z3530⟩⟩,⟨⟨Z859,(R (R (R Z5252 u38 38) u102 102) u114 114),Z859,Z859⟩,⟨Z1799,(R Z5842 u114 114),Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6966,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3759,(R Z7837 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4480 u38 38) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5409 u124 124),Z1134,Z1134⟩,⟨Z2161,Z6214,Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z7191,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,Z4659,Z384,Z384⟩,⟨(R Z1335 u94 94),(R (R (R Z5669 u38 38) u102 102) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2272,Z6510,Z2272,Z2272⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7439,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 Z633 78),Z5150,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5754,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2489,(R Z6853 u47 47),Z2489,Z2489⟩,⟨Z3585,(R Z7675 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R Z938 u27 27),(R Z5274 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5869 u124 124),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2747 117),(R Z6996 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5312,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1998 u47 47),(R Z6020 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),Z7044,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4507 u38 38) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R Z5534 u103 103),Z1179,Z1179⟩,⟨Z2187,Z6302,Z2187,Z2187⟩,⟨(R u57 Z3001 57),(R Z7251 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z462 u14 14),Z5057,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1392 91),(R (R Z5689 u38 38) u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,(R Z6618 u47 47),Z2336,Z2336⟩,⟨Z3378,(R Z7480 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z706 15),Z5185,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2623 52),Z6912,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3661,(R (R Z7745 u47 47) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5360 u38 38) u102 102) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6089 u47 47),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u128 Z2893 128),Z7098,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z281,Z4573,Z281,Z281⟩,⟨(R u96 Z1222 96),(R Z5566 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7302,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z5086,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1453,(R (R (R Z5705 u38 38) u102 102) u124 124),Z1453,Z1453⟩,⟨(R u78 Z2387 78),(R Z6690 u47 47),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3470,Z7534,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z767 15),(R Z5224 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5822,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u52 Z2675 52),Z6942,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3727,(R Z7791 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z5393,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6154,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7142 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4632,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5657 u38 38) u102 102) u103 103) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6450,Z2248,Z2248⟩,⟨(R Z3233 u64 64),(R Z7408 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5132 u38 38) u102 102) u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5734 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2469,(R Z6790 u47 47),Z2469,Z2469⟩,⟨Z3538,(R Z7633 u94 94),Z3538,Z3538⟩⟩,⟨⟨Z885,(R (R Z5256 u38 38) u102 102),Z885,Z885⟩,⟨Z1815,(R Z5853 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6973,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4489 u38 38) u102 102) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5413,Z1151,Z1151⟩,⟨Z2166,Z6234,Z2166,Z2166⟩,⟨Z2946,Z7197,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z395 1),(R Z4676 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1339 u94 94),(R (R Z5673 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2290,(R Z6538 u94 94),Z2290,Z2290⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7448 u94 94),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u78 Z679 78),Z5156,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1592 91),Z5759,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2494 128),Z6884,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3594,(R Z7688 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u91 Z945 91),Z5281,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z7005,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z5332,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z6042,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z7070,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4512 u38 38) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,(R (R Z5539 u103 103) u124 124),Z1186,Z1186⟩,⟨Z2204,Z6318,Z2204,Z2204⟩,⟨(R u57 Z3013 57),Z7260,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z5070 u124 124),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1410,(R (R (R Z5693 u38 38) u102 102) u114 114),Z1410,Z1410⟩,⟨Z2345,Z6638,Z2345,Z2345⟩,⟨Z3413,(R Z7502 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z711 15),(R Z5190 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1700 65),(R Z5786 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,(R Z7759 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4212 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5366 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u128 Z2905 128),Z7112,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z304,(R Z4580 u124 124),Z304,Z304⟩,⟨Z1231,Z5571,Z1231,Z1231⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7347,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z5105,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z5713 u103 103),Z1472,Z1472⟩,⟨Z2428,Z6719,Z2428,Z2428⟩,⟨Z3489,(R Z7558 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5231,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨(R u52 Z2680 52),Z6950,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3733,(R Z7805 u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4380 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1121,Z5401,Z1121,Z1121⟩,⟨Z2147,Z6174,Z2147,Z2147⟩,⟨(R u121 Z2934 121),(R Z7167 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4640 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R (R (R Z5661 u38 38) u102 102) u103 103),Z1299,Z1299⟩,⟨Z2255,Z6470,Z2255,Z2255⟩,⟨(R u128 Z3243 128),Z7418,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5137 u38 38) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1567 15),(R (R Z5739 u103 103) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6803 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3545,(R (R Z7649 u47 47) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z911,(R (R Z5262 u103 103) u114 114),Z911,Z911⟩,⟨(R u4 Z1825 4),(R (R Z5857 u114 114) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6978,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4494 u38 38) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,Z5417,Z1156,Z1156⟩,⟨Z2175,(R Z6254 u94 94),Z2175,Z2175⟩,⟨(R u57 Z2950 57),(R Z7205 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4682 u114 114) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z5677 u38 38) u102 102) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2294 u124 124),(R Z6554 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z685 78),Z5163,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1638 96),(R Z5765 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z6892,Z2498,Z2498⟩,⟨Z3602,Z7700,Z3602,Z3602⟩⟩,⟨⟨(R u91 Z958 91),Z5287,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z7013 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1018 u116 116),(R (R (R Z5352 u38 38) u102 102) u103 103),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u117 Z2836 117),Z7077,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z228,(R Z4536 u103 103),Z228,Z228⟩,⟨Z1205,(R Z5548 u124 124),Z1205,Z1205⟩,⟨Z2213,Z6334,Z2213,Z2213⟩,⟨(R u121 Z3039 121),Z7272,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z5077 u103 103),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z5697 u38 38) u102 102) u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2349,Z6658,Z2349,Z2349⟩,⟨Z3420,Z7513,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z719 15),Z5200,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1726,(R Z5803 u114 114),Z1726,Z1726⟩,⟨(R u52 Z2667 52),Z6932,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3707,Z7772,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4265 u38 38) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z5370 u103 103) u124 124),Z1087,Z1087⟩,⟨(R u57 Z2102 57),Z6122,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),(R Z7128 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4596,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1254 57),Z5583,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨(R Z3179 u64 64),(R Z7385 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5111,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),(R Z5720 u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6734,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3498,(R Z7575 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5248 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5834,Z1787,Z1787⟩,⟨(R u52 Z2690 52),(R Z6956 u47 47),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3739,(R Z7824 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4410 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1126 u94 94),(R (R Z5405 u114 114) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,(R Z6194 u94 94),Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z7179,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4651 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5665 u38 38) u102 102),Z1310,Z1310⟩,⟨Z2267,(R Z6484 u47 47),Z2267,Z2267⟩,⟨Z3263,Z7430,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z5145 u103 103) u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5748 u103 103),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2485,(R Z6826 u47 47),Z2485,Z2485⟩,⟨Z3550,(R Z7657 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R Z916 u114 114),(R Z5266 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1833 4),(R Z5862 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6986,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4499 u38 38) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R (R Z5524 u38 38) u102 102),Z1163,Z1163⟩,⟨Z2179,Z6270,Z2179,Z2179⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4701,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z5681 u38 38) u102 102) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2319 u47 47),Z6578,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z693 78),(R Z5169 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5772,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6902,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,(R Z7724 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z973 4),Z5294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R Z5990 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),Z7022,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28263 ok28263)
